# Detecting a prescribed rational elliptic class by the trace

This is an internal positivity argument for `EllipticMeasures.ellipticTrace`. It uses the trivial character and requires summability of the terms for the given test and representatives. In the application this summability comes from the simultaneous stabilization statement.

## A positive orbital integral

`orbital_detects` follows the positivity argument of `PairExpansion.orbital_detects` with its convergence input supplied directly by `orbitalConvergence`. Thus the full rational expansion is unnecessary. Let $f$ have nonnegative real part. The real part of the integral defining `fixedAverage` is nonnegative by integrability. At $y$ with $\operatorname{Re} f(y)>0$, the set of fixed positive central elements $z$ satisfying $\operatorname{Re} f(zy)>0$ is open and contains the identity. It has positive Haar measure, so the real part of the average is positive there.

The trivial character contributes to every orbit. On the orbit quotient the integrand pulls back to the average at the twisted conjugate. If the test has positive real part at the diagonal adelic point of the representative, there is a nonempty open set of conjugators where the test still has positive real part. Its image under the open quotient map has positive orbit measure. The real part of the orbital integral is therefore positive. The proof uses the integrable real part and the measure of its support at both steps.

## Representatives, tests and the sum

`gamma_mem` modifies the section of the rational conjugacy quotient at a single class so that the given point itself appears in its range. `test_near` takes a nonnegative smooth test kernel at the identity in the left translate of the prescribed neighbourhood, then translates the kernel back. The resulting test is positive at the prescribed point and vanishes outside the neighbourhood.

`trace_pos` multiplies the real part of each orbital integral by the positive ratio of its centralizer covolume to the rational index `iota`. Summability allows taking the real part inside the sum. One strictly positive summand, nonnegativity of the others and positivity of the split Jacobian give the conclusion.
