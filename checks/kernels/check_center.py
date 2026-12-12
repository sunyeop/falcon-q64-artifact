"""Affine norm bounds for the sampling traversal."""

from dataclasses import dataclass
from flint import arb, ctx

def norm(x, y):
    return (x*x + y*y).sqrt()

@dataclass
class Weights:
    """The absolute and residual entries of p_F in the manuscript."""
    absolute: arb
    residual: arb

    def total(self):
        return self.absolute + self.residual

    def __add__(self, other):
        return Weights(self.absolute + other.absolute, self.residual + other.residual)

    def scaled(self, k):
        return Weights(k*self.absolute, k*self.residual)

    def hypot(self, other):
        x, y = self.total(), other.total()
        length = norm(x, y)
        if length.is_zero():
            return self
        assert length > 0
        return (self.scaled(x) + other.scaled(y)).scaled(1/length)

def absolute(value):
    return Weights(arb(value), arb(0))

def residual(value):
    return Weights(arb(0), arb(value))

@dataclass
class Affine:
    """A bound a*T+b with b represented by its two weights."""
    slope: arb
    base: Weights

    def __add__(self, other):
        return Affine(self.slope + other.slope, self.base + other.base)

    def scaled(self, k):
        return Affine(k*self.slope, self.base.scaled(k))

    def bracket(self, other):
        return Affine(norm(self.slope, other.slope), self.base.hypot(other.base))

    def compose(self, input_bound):
        return input_bound.scaled(self.slope) + fixed(self.base)

def fixed(base):
    return Affine(arb(0), base)
