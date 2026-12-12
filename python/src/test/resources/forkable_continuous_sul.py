"""A forkable continuous SUL for the tests of the parallel execution.

Each instance is independent of the others, so it declares can_fork(). The executions sleep, which releases the
global interpreter lock of Python, to emulate a simulation outside the interpreter, e.g., in another process.
"""
import threading
import time
from typing import List

DELAY = 0.2


class SUL:
    def __init__(self):
        self.outputs = []
        self.time = 0.0
        self.total = 0.0
        self.thread = threading.get_ident()

    def can_fork(self):
        return True

    def step(self, inputSignal: List[float]) -> List[List[float]]:
        # Each instance is used only by the thread that created it.
        assert threading.get_ident() == self.thread
        [value] = inputSignal
        for _ in range(4):
            self.time += 0.25
            self.total += value / 4
            self.outputs.append([self.time - 1.0, self.total])
        return self.outputs

    def exec(self, inputSignals: List[List[float]]) -> List[List[float]]:
        time.sleep(DELAY)
        for e in inputSignals:
            self.step(e)
        return self.outputs

    def pre(self):
        self.outputs = []
        self.time = 0.0
        self.total = 0.0

    def post(self):
        pass

    def close(self):
        pass
