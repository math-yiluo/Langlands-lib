# Translation equations from decaying polynomial orbits

Fix a standard parabolic family over a number field and a choice of
`LocalFinitenessGroupDatum` for its maximal split torus and generic
cocharacter. Write $t_\alpha$ for its step at the simple root $\alpha$.
For a standard parabolic $P_J$, `StrictOrbitBound` requires a sum of $b$
polynomial orbits of degree at most $p$ giving the constant term. For every
$\alpha$ omitted from $J$ and every lift $a$ of the image of $t_\alpha$
to the positive split component of $P_J$, each label $\lambda$ must satisfy

$$
|a^\lambda| < |\delta_{P_J}^{1/2}(a)|.
$$

These are unnormalized labels. The inequality is required even on a slot
with zero summand. The theorem `exists_orbitStep` obtains such lifts from
`positiveTorusSplitComponent` because each root in $J$ is trivial on this
step.

`StrictOrbitFamily` imposes `StrictOrbitBound` at every proper standard
parabolic with common $b,p$. Its representatives belong to a single
uniform-growth space at a fixed finite level and growth exponent, with a
closed matrix embedding of positive size and the differential commutator
identity. They are square-integrable induced forms for the full group with
respect to the given compact subgroup. Their restrictions agree almost
everywhere with the canonical pullbacks. They satisfy the same bounded
convolution hypothesis as in `BoundedTranslationSystem`. The labels and
summands may depend on the representative and the parabolic.

## Proof of the translation equations

`StrictOrbitBound.translation` applies
`isTranslationPolynomialSolution_pow_of_polynomialOrbit` to each summand
and multiplies the annihilators. Repeating each value $a^\lambda$ exactly
$p+1$ times gives a list of length $b(p+1)$, including multiplicities.
`StrictOrbitFamily.translationSystem` uses this at the maximal standard
parabolics. The equality of the radical images identifies their constant
terms with those of the translation system. One lift per simple root
suffices. The finite set of absolute half moduli at these lifts is bounded
above, so the translation roots and the convolution coefficients have a
common bound. This also works when there are no simple roots.

Finally `centralStep_invariant` lifts the central steps to the positive
split component at the full group. Split equivariance and the vanishing
half-modulus parameter there give invariance. Together these facts prove
`BoundedTranslationSystem` for the given family.
