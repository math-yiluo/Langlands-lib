# Finiteness from strict orbit bounds

`StrictExpansion` describes one adelic function. At every standard
parabolic its constant term has a polynomial orbit expansion of a given
length and degree bound. At each proper parabolic all labels must satisfy
`StrictStepLabel` for the chosen local finiteness datum.

`strictExpansion_of_proper` derives such an expansion of length $b+1$
from `StrictOrbitBound` of length $b$ at every proper parabolic for a
square-integrable induced form on the full group. The degree bound stays
the same. At a proper parabolic prepend a zero summand with label supplied
by `exists_strictStepLabel`. This also works for $b=0$. At the full group
the constant term is the form itself. Split equivariance and the vanishing
of the full-group half-modulus parameter give a degree-zero orbit of label
zero. Append $b$ zero functions.

`StrictOrbitFamily.varying` applies this construction to representatives
of a countable family and uses `exists_separatingRay` on their lists.
The representatives and expansions then witness `VaryingConstantTerms`
on that ray.

`finite_of_strictOrbitFamily` concerns orthonormal families in the
canonical quotient $L^2$ space. Its geometric hypotheses include the
reflection data, the maximal compact with Iwasawa decompositions,
positive torus compatibility, bijectivity of restriction, a norm-one Lie
atlas, a faithful closed matrix realization of positive size, the
commutator identity, a compact open finite level and a local finiteness
datum. It assumes `StrictOrbitFamily`, including a common growth exponent,
reproduction by a fixed finite list of adelic test functions with uniformly
bounded coefficients, square-integrable induced representatives and the
proper orbit bounds. The individual orbit labels may vary.

If the index set is infinite, choose an injection of the natural numbers
into it and restrict all witnesses to this sequence. The preceding ray
construction and `StrictOrbitFamily.translationSystem` give the two
inputs of `finite_of_boundedTranslationSystem` on that sequence, implying
finiteness of the natural numbers. This proves the criterion without a
countability hypothesis on the original family.
