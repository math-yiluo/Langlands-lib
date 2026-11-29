# Geometric terms of cuspidal smoothing moments with one rational orbit

The module `Langlands.TraceFormula.SingleOrbitCuspidalSmoothingTrace`
states and proves two propositions,
`GeneralLinearSingleOrbitSmoothingTraceStatement` for `GL_n` over a number
field `K` and `GeneralLinearSingleOrbitTwistedSmoothingTraceStatement` for
`W = Res_{L/K} GL_n` with the automorphism given by a generator of a cyclic
extension `L/K`. Each identifies the trace of a product of smoothing
operators on the cuspidal space with one geometric term.

## Common setting

Let `H` be `GL_n` over `K`, or `W`. The statements quantify over:

* the proposition `ParabolicDynamicStatement` and connected reductivity of
  `H` (the data of the cuspidal space
  `S = fullAEL2CuspidalSubmodule`), a commutative group scheme `T` with a
  central homomorphism `i : T → H` whose restriction of rational characters
  is injective with image of finite index, an isomorphism of `T` with a
  split torus on a finite index type, and right invariance of the Haar
  measure of the norm-one subgroup;
* Haar measures `mInf` and `mFin` on the infinite and finite adelic groups
  whose product corresponds to the Haar measure `m = Measure.haar` of the
  adelic group under `AdelicGroupPoints.split`;
* a continuous compactly supported function `a` on the infinite adelic
  group, a compact open subgroup `V` of the finite adelic group, and an
  element `g` of the Hecke algebra of the finite adelic group that is left
  and right invariant under `V`.

For a finite test `h` and `k ≥ 0`, `adelicSmoothingWeight … a h k` is the
function on the adelic group equal to the convolution of `k + 1` copies of
`a` at the infinite part times `h` at the finite part, and `B h k`
(`adelicSmoothingAction`) is its integrated action on `S`. With `q` the
normalized indicator of `V`, the level operator is `Tlevel = B q 0`.

Hypotheses common to both statements:

* `Tlevel` is trace class;
* for the given `k`, the weight of `(g, k)` has vanishing integrals over
  the unipotent radicals of all proper rational parabolic subgroups, in
  the two-sided form
  `∫ weight(x b y) db = 0` for all adelic `x`, `y`;
* `f`, the weight of `(g, k + 1)`, has an ellipticity condition on its
  support (below);
* `r` is a rational norm-one point, `d` a package of geometric measures at
  `r` (`TwistedGeometricMeasures`), and `fOne`, the positive average
  `normOnePositiveAverage` of `f` for the normalized Haar measure of the
  positive points of `T`, isolates the class of `r`: a rational norm-one
  point `q` with `fOne(x⁻¹ q θ(x)) ≠ 0` for some norm-one `x` is
  `θ`-twisted conjugate to `r` by a rational norm-one point.

## Ordinary statement

Here `H = GL_n`, `θ` is the identity, and the ellipticity condition is that
every point of the support of `f` is regular elliptic at a given finite
place `v` of `K`. The conclusions are:

1. if the orbital integral `d.orbitalValue fOne` is nonzero, then the
   covolume `d.rational Set.univ` of the rational centralizer is finite;
2. `operatorTrace (B g 0 * Tlevel ^ (k + 1)) = d.term fOne`, the covolume
   times the orbital integral of `fOne` at `r`.

## Twisted statement

Here `L/K` is a finite extension of number fields, `σ` a `K`-algebra
automorphism of `L` with `IsCyclicAlgebra σ l`, `H = W`,
`τ = unitGaloisAut K L GLₙ σ` with adelic automorphism `Θ` and norm-one
automorphism `θ`, and `i` is fixed by `τ`. Additional hypotheses:

* `Θ` preserves the positive rational subgroup `Γ`, the inverse of the
  induced quotient automorphism preserves the quotient Haar measure, and
  `Θ` preserves `m`; these define the twist operator `J`
  (`twistOperator`) on the `L²` space of the quotient;
* the level weight, that of `(q, 0)`, is invariant under `Θ`;
* the ellipticity condition: for every `x` in the support of `f`, the norm
  `N(x) = ∏_{j<l} τ^j(x)`, read in `GL_n(𝔸_L)`, is regular elliptic at a
  given finite place `w` of `L`.

With `Q h k` the integrated action on the full quotient `L²` space
(`quotientL2SmoothingAction`), the conclusions are the finiteness of the
covolume as in item 1 and

```
operatorTrace ((P_S ∘ (Q g 0 ∘ J) ∘ ι_S) * Tlevel ^ (k + 1)) = d.term fOne,
```

where `ι_S` is the inclusion of `S` and `P_S` the orthogonal projection
onto it.

## Proofs

`generalLinearSingleOrbitSmoothingTrace` and
`generalLinearSingleOrbitTwistedSmoothingTrace` prove the statements.
`adelicConvolutionSmoothingMoments` writes the operator on the left as the
integrated action of the convolution of two continuous compactly supported
tests, the weights of `(q, 0)` and `(g, k)`, and shows that the actions of
these two tests on the cuspidal space are Hilbert–Schmidt. In the twisted
case it gives the corresponding identity for the compression of the
quotient action composed with any operator commuting with the level
action.
`adelicSmoothingConvolution` identifies that convolution with `f`, the
weight of `(g, k + 1)`. The statements
`generalLinearSingleOrbitCuspidalTrace` and
`generalLinearSingleOrbitCuspidalTwistedTrace` of the module
`SingleOrbitCuspidalConvolutionTrace` then give the single geometric term
for a convolution of two such tests with vanishing radical integrals,
elliptic support and an isolated class; their hypotheses are transported
along the identity of weights. In the twisted case
`commute_twistOperator_quotientL2SmoothingAction` shows that `J` commutes
with the level action, which is needed to bring the compressed operator
into the form to which the twisted formula applies.

## Sources

These are instances of the simple trace formula for a test function with
a cuspidal component and elliptic support, in its ordinary and
`σ`-twisted forms: Arthur–Clozel (1989), Ch. 1, §§2 and 4, and
Henniart–Lemaire (2011), II.6. The factorization through fixed-level
smoothing operators is internal to the Library.
