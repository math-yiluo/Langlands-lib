# Invariant lifting for twisted conjugation

`OrbitSeparation.invariant_separator` takes a smooth affine geometrically
reductive group `G` over an algebraically closed field `k`, an automorphism
`θ`, and points `p,r ∈ G(k)`. Suppose a regular function on `G` is zero on
the whole twisted orbit of `p` and one on that of `r`. The conclusion gives
a regular function `t` with values zero and one at `p` and `r` and with

\[
  t(g^{-1}x\theta(g))=t(x)
\]

as an equality of global sections over every relative scheme test.
`Sections` is the algebra of global sections over the base field, `pull`
is its contravariant map, and `value` is `GroupScheme.rationalEval` as an
algebra homomorphism.

## From a twisted action to right translations

Let `J = G × G` and let `i` be the graph homomorphism `g ↦ (g, θ(g))`.
The morphism `difference` sends `(x,y)` to `x⁻¹ y`. On points over every
scheme, it satisfies

\[
  D((x,y)i(g))=g^{-1} D(x,y)\theta(g),\qquad D(1,x)=x.
\]

The proof considers the vector space `orbitSpace` of functions vanishing
on the first orbit and constant on the second. Composition of successive
twisted conjugations is twisted conjugation by the product, so this space
is stable under pullback by rational twisted conjugations. The first
identity makes its image under `π = D*` stable under right translations
by `i(G(k))`. Evaluation `ψ` at `(1,p)` is zero there. Evaluation `φ` at
`(1,r)` is unchanged by those translations and takes the value one on the
pullback of the given separator.

## Keeping the result in the image of pullback

`lift_separator` adapts the argument of `InvariantIdealLift` to a stable
space in the image of an algebra map. `exists_covariantFamily_in_submodule`
produces a finite family `f` in the image space whose span contains the
pullback of the given function. Each `fⱼ` has a lift `aⱼ` in the original
space. The vector `cⱼ = φ(fⱼ)` is nonzero because the pullback has value
one. By `dual_fixed_of_scalar_images` the vector is fixed in the dual
representation. Geometric reductivity, in the form
`exists_normalized_transpose_invariant`, gives a homogeneous polynomial `F`
of positive degree invariant for the transpose substitution, with `F(c)=1`.

Take `t = F(a)`. Then `π(t) = F(f)` is invariant by
`isRightInvariant_eval₂`. The power evaluation formula `map_aeval_eq_pow`
at the multiples `0c` and `1c` gives `ψ(π(t))=0` and `φ(π(t))=1`.
Evaluating the right invariance at `(1,x)` and applying the two identities
for `D` proves the asserted invariance of `t`. Only the stability of the
initial vector space was tested on rational translations. The final
identity uses the covariance and polynomial invariance on arbitrary tests.
