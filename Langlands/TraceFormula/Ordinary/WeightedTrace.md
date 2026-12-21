# Weighted traces on a regular axis

In *A stable trace formula I. General expansions*, §3, pp. 38–39, Arthur
integrates the trace of the product of a weight and an induced test
operator. The extra height variable comes from *Intertwining operators and
residues I. Weighted characters*, §7, p. 50. This module isolates the
operator calculation at a regular point and the estimates for its Fourier
coefficient. It uses the Hilbert space trace in `Langlands.Analysis.OperatorIdeals`.

## One frequency

`WeightedOperators V` consists of a Hilbert space, a complex-linear action
$A$ of a space of tests $V$ by trace-class operators, and a bounded operator
$W$ on that space. The intended $A(f)$ is the induced action of a linear
extension of $f$ and $W$ the normalized weight. The module applies to any
such operators. Their construction and normalization, and the trace-class
hypothesis for a specific induced action, require separate arguments.

`trace` sends $f$ to $\operatorname{tr}(W A(f))$. The trace-class ideal
property puts the product in the domain of trace linearity. A simultaneous
unitary conjugation of both operators conjugates the product and preserves
its trace. When $W$ is the identity this reduces to the ordinary trace.

## The frequency integral

Hilbert spaces may vary with the frequency $\xi$. A common countable index
set for orthonormal bases and almost everywhere strong measurability of the
diagonal entries suffice for `measurable_trace`, by the basis formula and
measurability of the countable sum.

Suppose $c(\xi)$ bounds the trace pairing against $A_\xi(f)$ in the sense
of `HasTracePairingBound`. The absolute value of the trace with Fourier
phase is then at most $\|W_\xi\| c(\xi)$, independently of the height. An
integrable majorant of this form bounds the norm of `coefficient` by its
integral. Together with measurability of the trace and measurability of open
sets on the dual, it gives absolute integrability (`integrable_trace`).
The linear form `regular` takes integrability on each test as its input.
`regular_one` recovers the integral of the weighted trace at additive height
zero.

For an arbitrary integrable scalar frequency function the same unit-modulus
phase preserves integrability. The coefficient varies continuously with
height when the height image is first countable and open sets on the dual
are measurable. This uses continuity of character evaluation at fixed
height, continuity of each character, and dominated convergence with the
absolute value of the scalar function as majorant.
