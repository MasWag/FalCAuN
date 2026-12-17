"""A SUL with an attribute is_terminated, which is not a method. It cannot terminate early."""
from typing import List


class SUL:
    def __init__(self):
        self.is_terminated = False

    def step(self, inputSignal: List[float]) -> List[float]:
        return list(inputSignal)

    def pre(self):
        pass

    def post(self):
        pass

    def close(self):
        pass
