"""A continuous SUL sampled at times different from the ends of the steps of 1.0. It terminates by the fourth input."""
from typing import List

TIMESTAMPS = [0.0, 0.4, 1.3, 2.2]


class SUL:
    def __init__(self):
        self.outputs = []

    def is_terminated(self):
        return len(self.outputs) == len(TIMESTAMPS)

    def step(self, inputSignal: List[float]) -> List[List[float]]:
        self.outputs.append([TIMESTAMPS[len(self.outputs)], 2.0 * inputSignal[0]])
        return self.outputs

    def pre(self):
        self.outputs = []

    def post(self):
        pass

    def close(self):
        pass
