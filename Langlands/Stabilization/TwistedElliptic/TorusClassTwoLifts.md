# Lifting locally constant adelic cochains

This module adapts the finite-level cochain method of
`ClassCochainBounds` to the degree-two comparison for a torus \(T/F\).
In `lift_one` and `lift_two`, a finite Galois field controls the
arguments of a locally constant cochain by right invariance. Its
finite range is represented over another finite extension by
`exists_levelClass_finset`. Choose one field containing the required
levels, then choose lifts of the arguments and of the values through
the finite tensor evaluation.

For a two-cocycle, injectivity and equivariance of evaluation transport
the cocycle identity to the tensor representation. `point_surjective`
applies `point_of_tensor` to this lift, so every adelic cohomology
class has a finite splitting level and an invariant parameter.

For a class represented over \(E\) that vanishes, take a locally
constant primitive and lift it over some \(L\supset E\). Subtract the
primitive in `correction` from this lift. The resulting coboundary
represents the parameter \([L:E]x_L\) over \(L\). By
`norm_of_primitive` this parameter is a norm. Its character value
vanishes and equals the original value over \(E\). Conversely, a
zero character value implies the norm condition at \(E\), so
`point_of_norm` applies. The equivalence is `point_zero_iff`.
