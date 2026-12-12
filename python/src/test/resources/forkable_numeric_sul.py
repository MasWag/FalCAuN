"""A forkable discrete SUL for the tests of the parallel execution. The output is the running sum."""
import threading
import time
from typing import List

DELAY = 0.2


class SUL:
    def __init__(self):
        self.total = 0.0
        self.thread = threading.get_ident()

    def can_fork(self):
        return True

    def step(self, inputSignal: List[float]) -> List[float]:
        assert threading.get_ident() == self.thread
        self.total += sum(inputSignal)
        return [self.total]

    def exec(self, inputSignals: List[List[float]]) -> List[List[float]]:
        time.sleep(DELAY)
        return [self.step(e) for e in inputSignals]

    def pre(self):
        self.total = 0.0

    def post(self):
        pass

    def close(self):
        pass
