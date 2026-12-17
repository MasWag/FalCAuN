"""A continuous SUL that terminates in the middle of a step when the integral of the inputs reaches 2.5.

Each step takes 1.0 and is sampled every 0.25. The first step has only the observation at time 0.
"""
from typing import List


class SUL:
    def __init__(self):
        self.pre()

    def can_fork(self):
        return True

    def is_terminated(self):
        return self.terminated

    def step(self, inputSignal: List[float]) -> List[List[float]]:
        assert not self.terminated, "step() is called after the termination"
        [value] = inputSignal
        if value < 0:
            # Terminate without any new observation, which is not allowed
            self.terminated = True
            return self.outputs
        if not self.outputs:
            self.outputs.append([0.0, 0.0])
            return self.outputs
        for _ in range(4):
            [time, total] = self.outputs[-1]
            self.outputs.append([time + 0.25, total + value / 4])
            if total + value / 4 >= 2.5:
                self.terminated = True
                break
        return self.outputs

    def exec(self, inputSignals: List[List[float]]) -> List[List[float]]:
        raise AssertionError("exec() must not be used because it does not tell the number of the executed inputs")

    def pre(self):
        self.outputs = []
        self.terminated = False

    def post(self):
        pass

    def close(self):
        pass
