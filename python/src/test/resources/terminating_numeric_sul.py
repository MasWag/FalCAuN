"""A discrete SUL that terminates when the running sum of the inputs reaches 3. A negative input is an error."""
from typing import List

import numpy as np


class SUL:
    def __init__(self):
        self.total = 0.0

    def can_fork(self):
        return True

    def is_terminated(self):
        # This is numpy.bool_ instead of bool
        return np.float64(self.total) >= 3.0

    def step(self, inputSignal: List[float]) -> List[float]:
        assert not self.is_terminated(), "step() is called after the termination"
        if inputSignal[0] < 0:
            raise ValueError("negative input")
        self.total += inputSignal[0]
        return [self.total]

    def pre(self):
        self.total = 0.0

    def post(self):
        pass

    def close(self):
        pass
