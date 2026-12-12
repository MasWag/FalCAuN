"""A forkable discrete SUL counting the constructions and the closures of its instances.

The counters are stored in the builtins module, which is shared by all the Jep interpreters, so that a test can read
the totals over all the threads.
"""
import builtins
import threading
import time
from typing import List

DELAY = 0.2

COUNTS = builtins.__dict__.setdefault("falcaun_instance_counts", {"created": 0, "closed": 0})
LOCK = builtins.__dict__.setdefault("falcaun_instance_counts_lock", threading.Lock())


class SUL:
    def __init__(self):
        self.total = 0.0
        with LOCK:
            COUNTS["created"] += 1

    def can_fork(self):
        return True

    def step(self, inputSignal: List[float]) -> List[float]:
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
        with LOCK:
            COUNTS["closed"] += 1
