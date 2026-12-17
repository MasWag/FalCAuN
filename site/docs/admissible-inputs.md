Admissible inputs
=================

By default, FalCAuN assumes that the system under learning (SUL) can execute any sequence of the abstract inputs. Some systems have state-dependent inputs: for example, a robot can place an object only after grasping it. For such systems, you can give the language of the *admissible* input words. FalCAuN then never executes an inadmissible input, and verifies the properties only for the admissible words.

Example
-------

The admissible language can be given by a DFA of [AutomataLib](https://github.com/LearnLib/automatalib) over the abstract inputs. In the following example, `p` (place) is available only after `g` (grasp).

```kotlin
val alphabet = Alphabets.fromArray("g", "p")
val dfa = AutomatonBuilders.newDFA(alphabet)
    .withInitial("empty")
    .from("empty").on("g").to("holding")
    .from("holding").on("p").to("empty")
    .withAccepting("empty", "holding")
    .create()

NumericSULVerifier(sul, signalStep, properties, mapper, DFAAdmissibleLanguage(dfa)).use { verifier ->
    verifier.addCornerCaseEQOracle(signalLength, 1)
    val result = verifier.run()
}
```

The DFA can be partial, as above, or complete with a rejecting sink state. `DFAAdmissibleLanguage` throws an `IllegalArgumentException` if the language does not contain the empty word or is not prefix-closed. For a DFA that does not hold its alphabet, use `DFAAdmissibleLanguage(dfa, alphabet)`.

The language can also be given by a function returning the inputs enabled after an admissible word. It must be deterministic and must not execute the SUL.

```kotlin
val language = AdmissibleLanguage<String> { prefix ->
    if (!prefix.isEmpty && prefix.lastSymbol() == "g") listOf("p") else listOf("g")
}
```

Without an admissible language, all the input words are admissible, as before.

Semantics
---------

Let Σ be the abstract input alphabet. The admissible language L ⊆ Σ\* is prefix-closed and contains the empty word. It is represented by the enabled inputs E(u) = { a ∈ Σ | ua ∈ L } for each u ∈ L.

- **Membership queries** are defined for all the words. For an input word w = uv, where u is the longest admissible prefix of w, the answer is the abstract output of u followed by the reserved output ⊥ for each letter of v. Only u is executed. If u is empty or its output is cached, nothing is executed. The learned Mealy machine is thus total and has transitions with ⊥.
- **Robustness** is defined only for the nonempty admissible words. A robustness query of another word throws an `IllegalArgumentException` without executing the SUL.
- **Properties** are checked only on the executable behavior: the transitions with ⊥ are removed from the learned Mealy machine before model checking. An input word that cannot be executed is never reported as a confirmed counterexample.

The output ⊥ is `SignalDiscretizer.UNDEFINED_OUTPUT`. It exists only at the level of the abstract outputs and has no numerical value. The output mapper must not use it.

Early termination
-----------------

An admissible input may terminate the system during its execution, for example, because a robot fails to complete an instruction. This is different from an inadmissible input: it is known only by executing the SUL. A SUL that can terminate early implements the following methods of `NumericSUL`.

- `canTerminateEarly()` returns `true`.
- `isTerminated()` returns whether the system has terminated in the current session. It is called after each `step`.

The output of the terminating input is kept, and the following inputs are not executed. Their abstract outputs are ⊥, and the robustness is of the executed inputs. The [best observed inputs](best-observed-inputs.md) also have only the executed inputs. An error of the simulator is not a termination. It must be reported by an exception.

A SUL overriding `execute` for batch execution can override `executePrefix`, which returns the trace of the executed inputs and whether the system terminated. `execute` itself does not check the termination. A `ContinuousNumericSUL` that can terminate early must override `executePrefix` to keep the timestamps of the observations.

For a SUL in Python, add a method `is_terminated` to the class `SUL`:

```python
class SUL:
    def is_terminated(self) -> bool:
        """Return whether the system has terminated since the last call of pre()."""
        return self.failed
```

A Python SUL with `is_terminated` is executed by `step` even if it has `exec`, because `exec` does not tell how many inputs were executed. In `PythonContinuousNumericSUL`, each step must have at least one new observation. It does not have to be at the end of the step, for example, because the system terminates during the step. `step` can return all the observations from the beginning or only the new ones.

Supported equivalence oracles
-----------------------------

| Equivalence oracle | Restricted admissible language | SUL that can terminate early |
|---|---|---|
| Corner case, random words, Wp-method, breadth-first, complete exploration | supported | supported |
| Hill climbing, simulated annealing, mutate-select, genetic algorithms | not yet | supported |
| Random walk | not yet | not yet |

The supported oracles may generate inadmissible words. They are answered with ⊥ and can refine the learned Mealy machine. Adding an oracle that is not supported throws an `UnsupportedOperationException`.
