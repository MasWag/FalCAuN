"""A SUL whose can_fork() raises an exception, for the tests of the construction failure."""
from typing import List


class SUL:
    def can_fork(self):
        raise RuntimeError("can_fork failed")

    def step(self, inputSignal: List[float]) -> List[float]:
        return inputSignal

    def pre(self):
        pass

    def post(self):
        pass

    def close(self):
        pass
