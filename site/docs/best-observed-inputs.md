Best observed inputs
====================

Black-box checking does not necessarily find a counterexample. Even then, the equivalence oracles guided by the robustness (hill climbing, mutate-select, simulated annealing, and genetic algorithms) have tried many input words. `getBestObservedInputs()` of `NumericSULVerifier` reports the lowest robustness they observed for each property, with the input word giving it. For example, this can be used to select challenging inputs for a property whose robustness is always positive.

Example
-------

The following system outputs the running sum of its inputs, and the sum never reaches 100 within four steps.

```kotlin
val inputMapper = listOf(mapOf('a' to 0.0, 'b' to 1.0, 'c' to 2.0))
val outputMapper = listOf(mapOf('a' to 3.0, 'b' to 100.0))
val largest = listOf('c')
val mapper = NumericSULMapper(inputMapper, largest, outputMapper, SimpleSignalMapper())
val property = STLFactory().parse("[] (output(0) <= 100.0)", inputMapper, outputMapper, largest)

NumericSULVerifier(sul, 1.0, StaticSTLList(listOf(property)), mapper).use { verifier ->
    verifier.addHillClimbingEQOracleAll(4, Random(0), 100, 5, 5, false)
    val result = verifier.run()
    for (target in verifier.bestObservedInputs.targets) {
        val best = target.observation
        println("${target.id} ${best.status} ${best.robustness} ${best.executedInput} (${best.scoreCount} scores)")
    }
}
```

The search tries `c c c c`, for which the sum reaches 8. Thus, the lowest robustness of `property-0` is 92, and the property is still unresolved.

An observation is **not a confirmed counterexample**, even if the robustness is negative. Use `confirmedCounterexamples()` of the result of `run()` for that. It is also **not a global optimum**: it is the minimum only among the words tried by the search.

Contents of the report
----------------------

`targets` has one entry for each original property, in their order. Each entry has the following.

- `id`: `property-0`, `property-1`, and so on. It is not changed during the lifetime of the verifier. Structurally equal properties are one property.
- `formulaText`: the string representation of the property, for display. It is empty if the property is given only as an LTL formula. Use `id` to distinguish the properties.
- `observation`: the lowest score.
    - `scoreCount`: the number of the observed scores.
    - `status`: see below.
    - `robustness`: the lowest score.
    - `executedInput`: the abstract input word giving it. If several words have the same score, this is the first one.
    - `requestedInput`: the word requested by the search, only if it is different from `executedInput`.

If the system [terminates early](admissible-inputs.md#early-termination), `executedInput` has only the executed inputs. For example, if `a c a` terminates by `c`, `executedInput` is `a c`, and `requestedInput` is `a c a`.

| `status` | Meaning |
|---|---|
| `NO_VALID_SCORE` | No score is observed. `robustness` and `executedInput` are empty. |
| `FINITE` | The lowest score is finite. |
| `POSITIVE_INFINITY` | All the scores are positive infinity, e.g., because the words are too short for the formula. |
| `NEGATIVE_INFINITY` | The lowest score is negative infinity. |

Use `status` to export the report to a format without infinite numbers, e.g., JSON.

What is counted
---------------

A score is counted each time a search receives it, even if it is answered from a cache. Thus, `scoreCount` is neither the number of the executions of the system nor the number of the distinct words. The candidates rejected by simulated annealing and the candidates refuting the learned model are counted, too.

The following are not counted.

- The words executed speculatively by the [parallel execution](parallel.md) but not used by the search. The report is the same as that of the sequential execution for a deterministic system.
- The robustness of the prefixes computed together with that of the requested word.
- The words executed only for the membership queries or by the other equivalence oracles, e.g., the corner-case one.
- The failed executions, the inadmissible words, and NaN.

A property can have no score even if it is falsified: if model checking finds a counterexample before the search for the property starts, the search is skipped.

Properties and cost functions
-----------------------------

A score belongs to a property only if the cost function given to the search is equal to the formula of the property. The scores of all the searches with the same cost function are combined. The other cost functions are reported in `otherCosts`, with the identifiers `cost-0`, `cost-1`, and so on.

- The strengthened formulas of `AdaptiveSTLList` are in `otherCosts` because their robustness can be lower than that of the original property. A custom `AdaptiveSTLUpdater` adding formulas must override `getInitialSTLProperties()`.
- A custom function is in `otherCosts` even if it returns the robustness of a property. To report the scores for the property, give the formula itself to the search.

Lifetime
--------

The report is reset at the beginning of each `run()`, and the scores are accumulated over the learning rounds. It is available after a timeout, an interruption, or a failure of the verification. The returned object is an immutable snapshot.
