"""A continuous SUL that wrongly returns no observations."""


class SUL:
    def is_terminated(self):
        return False

    def step(self, inputSignal):
        return None

    def pre(self):
        pass

    def post(self):
        pass

    def close(self):
        pass
