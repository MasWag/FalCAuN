package net.maswag.falcaun.temporal;

import net.maswag.falcaun.temporal.TemporalLogic.STLCost;
import org.junit.jupiter.api.Test;

import java.util.*;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests that the property lists deduplicate structurally equal properties and keep structurally different ones.
 */
class PropertyDeduplicationTest {
    private final STLFactory factory = new STLFactory();

    private static <T> long count(List<T> list, T element) {
        return list.stream().filter(element::equals).count();
    }

    @Test
    void staticListDeduplicatesIdenticalProperties() {
        StaticSTLList<List<Double>> list = new StaticSTLList<>(Arrays.asList(
                factory.parse("[] (output(0) <= 1.5)"),
                factory.parse("alw (signal(0) <= 1.5)"),
                factory.parse("[] (output(0) <= 1.50)")));
        assertEquals(1, list.size());
    }

    @Test
    void staticListKeepsStructurallyDifferentProperties() {
        List<STLCost> properties = Arrays.asList(
                // These two had the same string representation with the former implementation
                factory.parse("[] (output(0) <= 1.0 && (output(1) <= 2.0 || output(2) <= 3.0))"),
                factory.parse("[] ((output(0) <= 1.0 && output(1) <= 2.0) || output(2) <= 3.0)"),
                // These two had the same string representation with the former implementation
                factory.parse("[] (output(0) <= 0.1234561)"),
                factory.parse("[] (output(0) <= 0.1234562)"),
                // Input and output predicates with otherwise identical parameters
                factory.parse("[] (input(0) <= 0.1234561)"),
                // Different intervals
                factory.parse("[]_[0, 10] (output(0) <= 1.0)"),
                factory.parse("[]_[0, 11] (output(0) <= 1.0)"));
        StaticSTLList<List<Double>> list = new StaticSTLList<>(properties);
        assertEquals(properties.size(), list.size());
        assertEquals(properties, list.getSTLProperties());
    }

    @Test
    void adaptiveListKeepsStructurallyDifferentTargets() {
        List<STLCost> properties = Arrays.asList(
                factory.parse("[] (output(0) <= 1.0 && (output(1) <= 2.0 || output(2) <= 3.0))"),
                factory.parse("[] ((output(0) <= 1.0 && output(1) <= 2.0) || output(2) <= 3.0)"));
        AdaptiveSTLList<List<Double>> list = new AdaptiveSTLList<>(properties, 30);
        List<TemporalLogic<List<Double>>> stlProperties = list.getSTLProperties();
        for (STLCost property : properties) {
            assertEquals(1, count(stlProperties, property), property::toString);
        }
        assertEquals(new HashSet<>(stlProperties).size(), stlProperties.size());
    }

    @Test
    void adaptiveListDeduplicatesStrengthenedPropertyEqualToInitialProperty() {
        // The first strengthened candidate of "[] (<> p)" is "[] ([] p)", constructed with the generic classes.
        // It is structurally equal to the second initial property, which is constructed by the parser.
        STLCost eventually = factory.parse("[] (<> (output(0) <= 1.5))");
        STLCost globally = factory.parse("[] ([] (output(0) <= 1.5))");
        AdaptiveSTLList<List<Double>> list = new AdaptiveSTLList<>(Arrays.asList(eventually, globally), 30);
        List<TemporalLogic<List<Double>>> stlProperties = list.getSTLProperties();

        assertEquals(1, count(stlProperties, eventually));
        assertEquals(1, count(stlProperties, globally));
        assertEquals(new HashSet<>(stlProperties).size(), stlProperties.size());
        assertEquals(Arrays.asList(globally, eventually), stlProperties);
    }

    @Test
    void strengthenedPropertiesAreEqualToParsedOnes() {
        // The strengthened properties are constructed with the generic classes, while the expected ones are parsed.
        AdaptiveSTLList<List<Double>> list = new AdaptiveSTLList<>(
                Collections.singletonList(factory.parse("[] (<> output(0) <= 1.5)")), 30);
        assertEquals(Arrays.asList(
                        factory.parse("[] ([] (output(0) <= 1.5))"),
                        factory.parse("[] (<> (output(0) <= 1.5))")),
                list.getSTLProperties());

        list.notifyFalsifiedProperty(new ArrayList<>(Collections.singletonList(0)));
        assertEquals(Arrays.asList(
                        factory.parse("[] (<> (output(0) <= 1.5))"),
                        factory.parse("[] (<> ([] (output(0) <= 1.5)))")),
                list.getSTLProperties());
    }

    @Test
    void falsifiedPropertyThatIsBothTargetAndStrengthenedProperty() {
        // The first strengthened candidate of G(F p) is structurally equal to the target G(G p).
        STLCost eventually = factory.parse("[] (<> (output(0) <= 1.5))");
        STLCost globally = factory.parse("[] ([] (output(0) <= 1.5))");
        AdaptiveSTLList<List<Double>> list = new AdaptiveSTLList<>(Arrays.asList(eventually, globally), 30);
        assertEquals(Arrays.asList(globally, eventually), list.getSTLProperties());
        // The original target instance is kept rather than the generic one constructed by strengthening
        assertSame(globally, list.getSTLProperties().get(0));

        // Falsifying G(G p) removes it from the targets and advances the strengthened property of G(F p).
        list.notifyFalsifiedProperty(new ArrayList<>(Collections.singletonList(0)));
        assertEquals(Arrays.asList(globally, eventually, factory.parse("[] (<> ([] (output(0) <= 1.5)))")),
                list.getSTLProperties());
        assertFalse(list.allDisproved());

        // Subsequent adaptive updates of G(F p)
        list.notifyFalsifiedProperty(new ArrayList<>(Collections.singletonList(2)));
        assertEquals(Arrays.asList(globally, eventually, factory.parse("[] ([] (<> (output(0) <= 1.5)))")),
                list.getSTLProperties());
        list.notifyFalsifiedProperty(new ArrayList<>(Collections.singletonList(2)));
        assertEquals(Arrays.asList(globally, eventually), list.getSTLProperties());

        list.reset();
        assertEquals(2, list.size());
        assertSame(globally, list.getSTLProperties().get(0));
        assertSame(eventually, list.getSTLProperties().get(1));

        list.notifyFalsifiedProperty(new ArrayList<>(Collections.singletonList(1)));
        assertTrue(list.allDisproved());
    }

    @Test
    void falsifiedStrengthenedPropertySharedByTargetsThatIsAlsoTarget() {
        // The first strengthened candidates of both "l U r" and "(F l) && (G r)" are "(G l) && (G r)", which is also
        // the third target.
        STLCost until = factory.parse("(output(0) <= 1.0) U (output(1) > 2.0)");
        STLCost and = factory.parse("(<> (output(0) <= 1.0)) && ([] (output(1) > 2.0))");
        STLCost shared = factory.parse("([] (output(0) <= 1.0)) && ([] (output(1) > 2.0))");
        AdaptiveSTLList<List<Double>> list = new AdaptiveSTLList<>(Arrays.asList(until, and, shared), 30);
        assertEquals(Arrays.asList(shared, until, and), list.getSTLProperties());
        assertSame(shared, list.getSTLProperties().get(0));

        // Falsifying the shared property removes it from the targets and advances both of the other targets.
        list.notifyFalsifiedProperty(new ArrayList<>(Collections.singletonList(0)));
        STLCost untilNext = factory.parse("([] (output(0) <= 1.0)) && (<> ([] (output(1) > 2.0)))");
        STLCost andNext = factory.parse("(<> ([] (output(0) <= 1.0))) && ([] (output(1) > 2.0))");
        assertEquals(Arrays.asList(shared, until, and, untilNext, andNext), list.getSTLProperties());

        // A subsequent update advances only the target whose strengthened property is falsified.
        list.notifyFalsifiedProperty(new ArrayList<>(Collections.singletonList(3)));
        STLCost untilNextNext = factory.parse("([] (output(0) <= 1.0)) && ([] (<> (output(1) > 2.0)))");
        assertEquals(Arrays.asList(shared, until, and, andNext, untilNextNext), list.getSTLProperties());

        list.reset();
        assertEquals(3, list.size());
        assertSame(shared, list.getSTLProperties().get(0));
        assertSame(until, list.getSTLProperties().get(1));
        assertSame(and, list.getSTLProperties().get(2));
    }
}
