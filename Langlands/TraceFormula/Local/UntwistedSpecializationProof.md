# The ordinary formulas for the identity twist

`untwistedSpecialization` proves `UntwistedSpecializationStatement`.
The group automorphism on rational points induced by the identity gives
the ordinary twisted space by definition. In the adjoint action the identity
map followed by the inner automorphism is the inner automorphism itself.
Taking its differential and applying `sqrtMovingDet` gives
`ordinarySqrtDiscriminant` pointwise, including the normalized absolute
value and the real square root.

`weightedOrbit_refl_one` treats any subgroup of the twisted stabilizer.
The trivial character kills that subgroup, so `weightedOrbit` takes its
descent branch. On the class of \(x\) the character factor is one and the
orbit term is \(f(x^{-1}yx)\). Quotient induction therefore identifies the
function with `conjugationOrbit`, using `rationalTwist_refl_centralizer_le`
to supply the commutation hypothesis.

Substitution first gives the ordinary formula for `equisingularJ`. For
`arthurWeightedJ`, the proof compares the two functions of the perturbation
parameter before applying `limUnder`. At every parameter the same two
substitutions apply inside every Levi summand, with the perturbation of
the semisimple part in the discriminant and the perturbation of the full
point in the orbit. The weights, measures and correction factors are
unchanged. This equality requires no existence assertion for the limit.
