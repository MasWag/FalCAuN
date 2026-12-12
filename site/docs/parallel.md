Parallel execution
==================

When the system under learning (SUL) is slow, e.g., a simulator taking seconds per execution, the SUL executions dominate the cost of black-box checking. FalCAuN can run independent SUL executions in parallel on *forks* of the SUL. Parallel execution is opt-in: without the following setting, the SUL is executed sequentially as before.

Enabling the parallel execution
-------------------------------

Call `setParallelism(k)` of `NumericSULVerifier` with the number `k` of the SUL executions in parallel, and close the verifier after the verification so that the forks are closed.

```kotlin
NumericSULVerifier(sul, signalStep, properties, mapper).use { verifier ->
    verifier.setParallelism(4)
    verifier.addCornerCaseEQOracle(signalLength, signalLength / 2)
    verifier.addGAEQOracleAll(signalLength, maxTest, GASelectionKind.Tournament, populationSize,
                              crossoverProb, mutationProb, GAKind.GENERATIONAL)
    val result = verifier.run()
}
```

The parallel execution is used only if the SUL can be forked, i.e., `sul.canFork()` returns `true`. Otherwise, the SUL is executed sequentially, as with `k = 1`. Currently, the Simulink SULs cannot be forked.

What is executed in parallel
----------------------------

- **Membership queries.** The learning algorithm (e.g., TTT) asks membership queries in batches. The queries of a batch whose answers are not cached are executed in parallel.
- **Equivalence testing.** The equivalence oracles execute their test words in parallel:
    - the corner-case oracle and the hill-climbing, mutate-select, and simulated-annealing oracles execute `k` test words at a time;
    - the genetic algorithm with `GAKind.GENERATIONAL` (jMetal's generational GA) executes each generation in parallel;
    - the genetic algorithm with the default `GAKind.STEADY_STATE` (jMetal's steady-state GA) evaluates one offspring at a time, so only its initial population is executed in parallel.

The results of the parallel executions are processed by the calling thread in the original order. For a deterministic SUL, the verification result is the same as the sequential one, including a failure of the SUL execution. Only some speculative executions may be added, e.g., the test words executed together with a counterexample. This does not hold in the following cases.

- The verification is stopped by a wall-clock timeout, which can be reached at a different point.
- The SUL is not deterministic, e.g., it fails only sometimes.
- The execution of a word can fail while the execution of its extension succeeds, e.g., a simulator requiring a minimum simulation horizon. When a word and its extension are executed in the same parallel batch, only the extension is executed, and the word is answered from its prefix.

The execution count and the simulation time reported by the verifier include the executions of all the forks. Thus, the simulation time can exceed the elapsed time.

Forkable SULs in Python
-----------------------

A Python SUL used by `PythonNumericSUL` or `PythonContinuousNumericSUL` can be forked if its class `SUL` defines `can_fork()` returning `True`. By defining it, the SUL declares that its instances are independent of each other.

```python
class SUL:
    def can_fork(self):
        return True
    # pre, post, step, close, and optionally exec, as usual
```

Each fork creates its own instance of `SUL` in the thread executing it, and closes it on the same thread. The original SUL and its forks share one Python interpreter in each thread, which runs the script once. Note that the Python interpreters of [Jep](https://github.com/ninia/jep) share the imported modules and the global interpreter lock (GIL) of Python. Thus, the parallel execution is effective only if the SUL releases the GIL during the simulation, e.g., by running the simulation in another process, in native code, or in an external tool. A SUL implemented in pure Python is not accelerated.

Forkable SULs in Java and Kotlin
--------------------------------

A `NumericSUL` can be forked if `canFork()` returns `true` and `fork()` returns an independent `NumericSUL` that behaves exactly as the original one (see `SUL.fork()` of LearnLib). Each fork is used by a single thread at a time and closed on that thread. Count the executions of the forks in the original SUL, so that the verifier reports the totals.

Resources
---------

Each fork has its own instance of the SUL, e.g., its own simulator process. Choose `k` according to the available CPU cores, memory, and other resources such as GPU memory. The forks are created when they are first used and closed by `close()` of the verifier, which waits until all the forks are closed.
