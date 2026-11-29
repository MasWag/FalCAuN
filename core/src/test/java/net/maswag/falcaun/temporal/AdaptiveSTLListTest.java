package net.maswag.falcaun.temporal;

import net.automatalib.word.Word;
import net.maswag.falcaun.signal.IODiscreteSignal;
import org.junit.jupiter.api.Test;

import net.maswag.falcaun.temporal.TemporalLogic.STLCost;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.function.Function;
import java.util.stream.Collectors;

import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.collection.IsIterableContainingInAnyOrder.containsInAnyOrder;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;
class AdaptiveSTLListTest {
    List<STLCost> stlList;
    AdaptiveSTLList<List<Double>> adaptiveSTLList;
    int timeWindow = 30;

    @Test
    void strengtheningConjunctionRetainsTrailingPredicate() {
        STLFactory factory = new STLFactory();
        var p = factory.parse("output(0) > 0");
        var q = factory.parse("output(1) > 0");
        var r = factory.parse("output(2) > 0");
        var s = factory.parse("output(3) > 0");
        var target = new TemporalAnd<>(List.of(new TemporalOr<>(p, q), r, s));
        var updater = new AdaptiveSTLList<>(target);
        var candidate = updater.getSTLProperties().get(0);

        assertEquals(new TemporalAnd<>(List.of(new TemporalAnd<>(p, q), r, s)), candidate);
        for (int assignment = 0; assignment < 16; assignment++) {
            List<Double> output = new ArrayList<>();
            for (int bit = 0; bit < 4; bit++) {
                output.add((assignment & (1 << bit)) == 0 ? -1.0 : 1.0);
            }
            var signal = new IODiscreteSignal<>(Word.fromLetter(List.of(0.0)), Word.fromLetter(output));
            double originalRobustness = target.getRoSI(signal).getRobustness();
            double candidateRobustness = candidate.getRoSI(signal).getRobustness();
            assertTrue(candidateRobustness <= originalRobustness, "Output assignment " + output);
        }
    }

    @Test
    void strengthensEveryOperandOfNaryBooleanFormulasInOrder() {
        STLFactory factory = new STLFactory();
        var p = factory.parse("output(0) > 0");
        var q = factory.parse("output(1) > 0");
        var r = factory.parse("output(2) > 0");
        var s = factory.parse("output(3) > 0");
        var t = factory.parse("output(4) > 0");
        var u = factory.parse("output(5) > 0");
        var first = new TemporalGlobally<>(new TemporalOr<>(p, q));
        var middle = new TemporalGlobally<>(new TemporalOr<>(r, s));
        var last = new TemporalGlobally<>(new TemporalOr<>(t, u));
        var strongerFirst = new TemporalGlobally<>(new TemporalAnd<>(p, q));
        var strongerMiddle = new TemporalGlobally<>(new TemporalAnd<>(r, s));
        var strongerLast = new TemporalGlobally<>(new TemporalAnd<>(t, u));
        var conjunction = new TemporalAnd<>(List.of(first, middle, last));

        assertSyntacticCandidates(conjunction, List.of(
                new TemporalAnd<>(List.of(strongerFirst, middle, last)),
                new TemporalAnd<>(List.of(first, strongerMiddle, last)),
                new TemporalAnd<>(List.of(first, middle, strongerLast))));
        assertSyntacticCandidates(new TemporalOr<>(List.of(first, middle, last)), List.of(
                conjunction,
                new TemporalOr<>(List.of(strongerFirst, middle, last)),
                new TemporalOr<>(List.of(first, strongerMiddle, last)),
                new TemporalOr<>(List.of(first, middle, strongerLast))));
    }

    private void assertSyntacticCandidates(TemporalLogic<List<Double>> target,
                                           List<TemporalLogic<List<Double>>> expected) {
        var updater = new AdaptiveSTLList<>(target);
        for (int i = 0; i < expected.size(); i++) {
            var candidate = expected.get(i);
            assertEquals(i == 0 ? List.of(candidate, target) : List.of(target, candidate),
                    updater.getSTLProperties());
            updater.notifyFalsifiedProperty(Collections.singletonList(i == 0 ? 0 : 1));
        }
        assertEquals(List.of(target), updater.getSTLProperties());
    }

    @Test
    void strengthensIntervalsInEveryOperandOfNaryBooleanFormulas() {
        assertIntervalCandidates(TemporalAnd::new);
        assertIntervalCandidates(TemporalOr::new);
    }

    private void assertIntervalCandidates(
            Function<List<TemporalLogic<List<Double>>>, TemporalLogic<List<Double>>> booleanNode) {
        STLFactory factory = new STLFactory();
        var p = new TemporalGlobally<>(factory.parse("output(0) > 0"));
        var q = new TemporalGlobally<>(factory.parse("output(1) > 0"));
        var r = new TemporalGlobally<>(factory.parse("output(2) > 0"));
        var first = new TemporalSub<>(p, 0, 4);
        var middle = new TemporalSub<>(q, 0, 4);
        var last = new TemporalSub<>(r, 0, 4);
        var target = new TemporalGlobally<>(booleanNode.apply(List.of(first, middle, last)));
        var updater = new AdaptiveSTLList<>(List.of(target), timeWindow);
        var properties = updater.getSTLProperties();

        assertEquals(List.of(
                new TemporalGlobally<>(booleanNode.apply(List.of(p, middle, last))),
                new TemporalGlobally<>(booleanNode.apply(List.of(first, q, last))),
                new TemporalGlobally<>(booleanNode.apply(List.of(first, middle, r)))),
                properties.subList(0, 3));

        var expected = new ArrayList<>(properties);
        expected.remove(2);
        expected.add(new TemporalGlobally<>(booleanNode.apply(List.of(first, middle, new TemporalSub<>(r, 0, 17)))));
        updater.notifyFalsifiedProperty(Collections.singletonList(2));
        assertEquals(expected, updater.getSTLProperties());
    }

    @Test
    void emptyDisjunctionHasNoStrengthenedCandidate() {
        var target = new TemporalOr<List<Double>>(List.of());

        assertSyntacticCandidates(target, List.of());
    }

    @Test
    void strengthenEventually() {
        STLFactory factory = new STLFactory();
        stlList = Collections.singletonList(factory.parse("[] (<> output(0) <= 1.5)"));
        adaptiveSTLList = new AdaptiveSTLList<>(stlList, timeWindow);

        List<STLCost> expected = new ArrayList<>(Arrays.asList(
                factory.parse("[] ([] (output(0) <= 1.5))"),
                factory.parse("[] (<> (output(0) <= 1.5))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("[] (<> (output(0) <= 1.5))"),
                factory.parse("[] (<> ([] (output(0) <= 1.5)))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("[] (<> (output(0) <= 1.5))"),
                factory.parse("[] ([] (<> (output(0) <= 1.5)))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Collections.singletonList(
                factory.parse("[] (<> (output(0) <= 1.5))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        assertEquals(stlList.toString(), adaptiveSTLList.getSTLProperties().toString());
    }

    @Test
    void strengthenOr() {
        STLFactory factory = new STLFactory();
        stlList = Collections.singletonList(factory.parse("(output(0) <= 1.5) && ((output(1) > 2.0) || (output(2) <= 2.5))"));
        adaptiveSTLList = new AdaptiveSTLList<>(stlList, timeWindow);

        List<STLCost> expected = new ArrayList<>(Arrays.asList(
                factory.parse("(output(0) <= 1.5) && ((output(1) > 2.0) && (output(2) <= 2.5))"),
                factory.parse("(output(0) <= 1.5) && ((output(1) > 2.0) || (output(2) <= 2.5))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        expected = new ArrayList<>(Collections.singletonList(
                factory.parse("(output(0) <= 1.5) && ((output(1) > 2.0) || (output(2) <= 2.5))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        assertEquals(stlList.toString(), adaptiveSTLList.getSTLProperties().toString());
    }

    @Test
    void strengthenUntil() {
        STLFactory factory = new STLFactory();
        stlList = Collections.singletonList(factory.parse("((output(0) <= 3.0) U (output(1) > 3.5)) && (output(2) <= 4.0)"));
        adaptiveSTLList = new AdaptiveSTLList<>(stlList, timeWindow);
        List<STLCost> expected = new ArrayList<>(Arrays.asList(
                factory.parse("(([] (output(0) <= 3.0)) && ([] (output(1) > 3.5))) && (output(2) <= 4.0)"),
                factory.parse("((output(0) <= 3.0) U (output(1) > 3.5)) && (output(2) <= 4.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("((output(0) <= 3.0) U (output(1) > 3.5)) && (output(2) <= 4.0)"),
                factory.parse("(([] (output(0) <= 3.0)) && (<> ([] (output(1) > 3.5)))) && (output(2) <= 4.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("((output(0) <= 3.0) U (output(1) > 3.5)) && (output(2) <= 4.0)"),
                factory.parse("(([] (output(0) <= 3.0)) && ([] (<> (output(1) > 3.5)))) && (output(2) <= 4.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Collections.singletonList(
                factory.parse("((output(0) <= 3.0) U (output(1) > 3.5)) && (output(2) <= 4.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        assertEquals(stlList.toString(), adaptiveSTLList.getSTLProperties().toString());
    }

    @Test
    void strengthenGlobalInterval() {
        STLFactory factory = new STLFactory();
        stlList = Collections.singletonList(factory.parse("([]_[0, 4] (output(0) <= 4.5)) && (output(1) > 5.0)"));
        adaptiveSTLList = new AdaptiveSTLList<>(stlList, timeWindow);

        List<STLCost> expected = new ArrayList<>(Arrays.asList(
                factory.parse("([] (output(0) <= 4.5)) && (output(1) > 5.0)"),
                factory.parse("([]_[0, 4] (output(0) <= 4.5)) && (output(1) > 5.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("([]_[0, 4] (output(0) <= 4.5)) && (output(1) > 5.0)"),
                factory.parse("([]_[0, 17] (output(0) <= 4.5)) && (output(1) > 5.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("([]_[0, 4] (output(0) <= 4.5)) && (output(1) > 5.0)"),
                factory.parse("([]_[0, 10] (output(0) <= 4.5)) && (output(1) > 5.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("([]_[0, 4] (output(0) <= 4.5)) && (output(1) > 5.0)"),
                factory.parse("([]_[0, 7] (output(0) <= 4.5)) && (output(1) > 5.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("([]_[0, 4] (output(0) <= 4.5)) && (output(1) > 5.0)"),
                factory.parse("([]_[0, 5] (output(0) <= 4.5)) && (output(1) > 5.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Collections.singletonList(
                factory.parse("([]_[0, 4] (output(0) <= 4.5)) && (output(1) > 5.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        assertEquals(stlList.toString(), adaptiveSTLList.getSTLProperties().toString());
    }

    @Test
    void strengthenEventuallyInterval() {
        STLFactory factory = new STLFactory();
        stlList = Collections.singletonList(factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))"));
        adaptiveSTLList = new AdaptiveSTLList<>(stlList, timeWindow);

        List<STLCost> expected = new ArrayList<>(Arrays.asList(
                factory.parse("(output(0) <= 5.5) && ([] (output(1) > 6.0))"),
                factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))"),
                factory.parse("(output(0) <= 5.5) && ([]_[1, 16] (output(1) > 6.0))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))"),
                factory.parse("(output(0) <= 5.5) && ([]_[1, 9] (output(1) > 6.0))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))"),
                factory.parse("(output(0) <= 5.5) && ([]_[1, 5] (output(1) > 6.0))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))"),
                factory.parse("(output(0) <= 5.5) && ([]_[1, 3] (output(1) > 6.0))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))"),
                factory.parse("(output(0) <= 5.5) && (<>_[2, 2] (output(1) > 6.0))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))"),
                factory.parse("(output(0) <= 5.5) && (<>_[2, 6] (output(1) > 6.0))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))"),
                factory.parse("(output(0) <= 5.5) && (<>_[2, 8] (output(1) > 6.0))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))"),
                factory.parse("(output(0) <= 5.5) && (<>_[2, 9] (output(1) > 6.0))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Collections.singletonList(
                factory.parse("(output(0) <= 5.5) && (<>_[2, 10] (output(1) > 6.0))")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        assertEquals(stlList.toString(), adaptiveSTLList.getSTLProperties().toString());
    }

    @Test
    void strengthenNext() {
        STLFactory factory = new STLFactory();
        stlList = Collections.singletonList(factory.parse("(X (output(0) <= 6.5)) && (output(1) > 7.0)"));
        adaptiveSTLList = new AdaptiveSTLList<>(stlList, timeWindow);

        ArrayList<STLCost> expected = new ArrayList<>(Arrays.asList(
                factory.parse("([] (output(0) <= 6.5)) && (output(1) > 7.0)"),
                factory.parse("(X (output(0) <= 6.5)) && (output(1) > 7.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(X (output(0) <= 6.5)) && (output(1) > 7.0)"),
                factory.parse("([]_[0, 15] (output(0) <= 6.5)) && (output(1) > 7.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(X (output(0) <= 6.5)) && (output(1) > 7.0)"),
                factory.parse("([]_[0, 8] (output(0) <= 6.5)) && (output(1) > 7.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(X (output(0) <= 6.5)) && (output(1) > 7.0)"),
                factory.parse("([]_[0, 4] (output(0) <= 6.5)) && (output(1) > 7.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("(X (output(0) <= 6.5)) && (output(1) > 7.0)"),
                factory.parse("([]_[0, 2] (output(0) <= 6.5)) && (output(1) > 7.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Collections.singletonList(
                factory.parse("(X (output(0) <= 6.5)) && (output(1) > 7.0)")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        assertThat(stlList.stream().map(Object::toString).collect(Collectors.toList()),
                containsInAnyOrder(adaptiveSTLList.getSTLProperties().stream().map(Object::toString).toArray()));
    }

    @Test
    void strengthenCompoundSTL() {
        STLFactory factory = new STLFactory();
        stlList = Collections.singletonList(factory.parse("([]_[3, 10] (output(1) > 2.2)) && ([] (<> output(2) <= 5.1))"));
        adaptiveSTLList = new AdaptiveSTLList<>(stlList, timeWindow);
        ArrayList<STLCost> expected = new ArrayList<>(Arrays.asList(
                factory.parse("([] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )"),
                factory.parse("([]_[3, 10] ( output(1) > 2.200000 )) && [] ( [] ( output(2) <= 5.100000 ) )"),
                factory.parse("([]_[3, 10] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(0));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("([]_[3, 10] ( output(1) > 2.200000 )) && [] ( [] ( output(2) <= 5.100000 ) )"),
                factory.parse("([]_[3, 10] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )"),
                factory.parse("([]_[2, 20] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Arrays.asList(0, 2));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("([]_[3, 10] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )"),
                factory.parse("([]_[2, 15] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )"),
                factory.parse("([]_[3, 10] ( output(1) > 2.200000 )) && [] ( <> ( [] ( output(2) <= 5.100000 ) ) )")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(2));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("([]_[3, 10] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )"),
                factory.parse("([]_[2, 15] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )"),
                factory.parse("([]_[3, 10] ( output(1) > 2.200000 )) && [] ( [] ( <> ( output(2) <= 5.100000 ) ) )")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Arrays.asList(1, 2));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("([]_[3, 10] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )"),
                factory.parse("([]_[2, 12] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = new ArrayList<>(Arrays.asList(
                factory.parse("([]_[3, 10] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )"),
                factory.parse("([]_[2, 11] ( output(1) > 2.200000 )) && [] ( <> ( output(2) <= 5.100000 ) )")
        ));
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Arrays.asList(0, 1));
        assertEquals(stlList.toString(), adaptiveSTLList.getSTLProperties().toString());
    }

    @Test
    void strengthenMultipleSTLs() {
        STLFactory factory = new STLFactory();
        stlList = Arrays.asList(
                factory.parse("(output(0) > 2.0) || (output(1) <= 2.5)"),
                factory.parse("(output(0) > 7.0) U (output(1) <= 6.6)"),
                factory.parse("(X (output(0) <= 3.5)) && (<> output(1) > 9.0)"));
        adaptiveSTLList = new AdaptiveSTLList<>(stlList, timeWindow);
        List<STLCost> expected = Arrays.asList(
                factory.parse("(output(0) > 2.0) && (output(1) <= 2.5)"),
                factory.parse("([] output(0) > 7.0) && ([] output(1) <= 6.6)"),
                factory.parse("([] (output(0) <= 3.5)) && (<> output(1) > 9.0)"),
                factory.parse("(X (output(0) <= 3.5)) && ([] output(1) > 9.0)"),
                factory.parse("(output(0) > 2.0) || (output(1) <= 2.5)"),
                factory.parse("(output(0) > 7.0) U (output(1) <= 6.6)"),
                factory.parse("(X (output(0) <= 3.5)) && (<> output(1) > 9.0)")
        );
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Arrays.asList(0, 2, 3));
        expected = Arrays.asList(
                factory.parse("([] output(0) > 7.0) && ([] output(1) <= 6.6)"),
                factory.parse("(output(0) > 2.0) || (output(1) <= 2.5)"),
                factory.parse("(output(0) > 7.0) U (output(1) <= 6.6)"),
                factory.parse("(X (output(0) <= 3.5)) && (<> output(1) > 9.0)"),
                factory.parse("([]_[0, 15] (output(0) <= 3.5)) && (<> output(1) > 9.0)"),
                factory.parse("(X (output(0) <= 3.5)) && (<> ([] output(1) > 9.0))")
        );
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Arrays.asList(0, 2, 5));
        expected = Arrays.asList(
                factory.parse("(output(0) > 2.0) || (output(1) <= 2.5)"),
                factory.parse("(output(0) > 7.0) U (output(1) <= 6.6)"),
                factory.parse("(X (output(0) <= 3.5)) && (<> output(1) > 9.0)"),
                factory.parse("([]_[0, 15] (output(0) <= 3.5)) && (<> output(1) > 9.0)"),
                factory.parse("(X (output(0) <= 3.5)) && ([] (<> output(1) > 9.0))")
        );
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Arrays.asList(3, 4));
        expected = Arrays.asList(
                factory.parse("(output(0) > 2.0) || (output(1) <= 2.5)"),
                factory.parse("(output(0) > 7.0) U (output(1) <= 6.6)"),
                factory.parse("(X (output(0) <= 3.5)) && (<> output(1) > 9.0)"),
                factory.parse("([]_[0, 8] (output(0) <= 3.5)) && (<> output(1) > 9.0)")
        );
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Collections.singletonList(1));
        expected = Arrays.asList(
                factory.parse("(output(0) > 2.0) || (output(1) <= 2.5)"),
                factory.parse("(output(0) > 7.0) U (output(1) <= 6.6)"),
                factory.parse("(X (output(0) <= 3.5)) && (<> output(1) > 9.0)"),
                factory.parse("([]_[0, 8] (output(0) <= 3.5)) && (<> output(1) > 9.0)")
        );
        assertEquals(expected.toString(), adaptiveSTLList.getSTLProperties().toString());

        adaptiveSTLList.notifyFalsifiedProperty(Arrays.asList(2, 3));
        assertEquals(stlList.toString(), adaptiveSTLList.getSTLProperties().toString());
    }
}
