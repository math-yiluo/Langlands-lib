# The remaining finite factors for a rational norm pair

## Setting

Let `L/K` be a finite extension of number fields (in one universe) and
`n = r + 1` a positive matrix rank. Write `G = GL_n` over `K`
(`cyclicBaseGroup K n`) and `W = Res_{L/K} GL_n` (`cyclicWeilGroup K L n`).
For a finite place `v` of `K` let

* `K_v = FiniteCompletion K v` be the completion and `O_v` its ring of
  integers;
* `E_v = K_v ⊗_K L` (`LocalBaseChangeAlgebra K L (.inr v)`) be the local
  algebra, which is a finite product of fields, and `O_{E_v}`
  (`localIntegers K L v`) its integral subring;
* `sigma_v = id ⊗ sigma` (`localGalois K L sigma (.inr v)`) be the
  automorphism of `E_v` over `K_v` induced by a `K`-automorphism `sigma` of
  `L`;
* `glIntegralFamily K n (.inr v) = GL_n(O_v) ⊆ G(K_v)` and
  `localIntegralFamily K L n (.inr v) = GL_n(O_{E_v}) ⊆ W(K_v)` be the local
  integral subgroups.

The groups `GL_n(K_v)` and `GL_n(E_v)` carry their Borel measurable
structures. For Haar measures `μ` on `GL_n(K_v)` and `μ'` on `GL_n(E_v)`
and functions `φ` on `GL_n(E_v)` and `f` on `GL_n(K_v)`,
`AreConcordant sigma_v degree μ μ' φ f` is the concordance of
Henniart–Lemaire (2011), I.2.5: the orbital integrals of `f` vanish at the
regular semisimple elements that are not norms, and at every pair
`(δ, γ)` associated through the norm with `γ` regular semisimple, the
`sigma_v`-twisted orbital integral of `φ` at `δ` equals the orbital
integral of `f` at `γ`, for all associated Haar measures on the two
centralizers and all compatible quotient measures.

## Statement

`RationalFinitePlaceTestsStatement K L` asserts the following for every
`K`-algebra automorphism `sigma` of `L`, all natural numbers `degree` and
`r`, every `delta ∈ GL_{r+1}(L)`, every `gamma ∈ GL_{r+1}(K)` and every
finite set `s₀` of finite places of `K`. Assume that

* `IsCyclicAlgebra sigma degree` holds; for the field `L` this says that
  `L` has dimension `degree` over `K`, that `sigma` has order `degree`, and
  that every element of `L` fixed by `sigma` lies in `K`;
* `IsNormAssociated sigma degree delta gamma` holds: the norm
  `delta · sigma(delta) ⋯ sigma^{degree-1}(delta)` is conjugate in
  `GL_{r+1}(L)` to the image of `gamma`;
* `gamma` is regular semisimple: its characteristic polynomial is
  separable.

Let `qG ∈ G(𝔸_K)` and `qW ∈ W(𝔸_K)` be the diagonal images of the rational
points with matrix coordinates `gamma` and `delta`. Then there is a finite
set `s ⊇ s₀` of finite places of `K` with the following two properties.

1. For every finite place `v ∉ s`:
   * the component of `qG` at `v` lies in `GL_{r+1}(O_v)`;
   * the component of `qW` at `v` lies in `GL_{r+1}(O_{E_v})`;
   * for all Haar measures `μ` on `GL_{r+1}(K_v)` and `μ'` on
     `GL_{r+1}(E_v)` with `μ(GL_{r+1}(O_v)) = 1` and
     `μ'(GL_{r+1}(O_{E_v})) = 1`, the indicator of `GL_{r+1}(O_{E_v})` and
     the indicator of `GL_{r+1}(O_v)` are concordant:
     `AreConcordant sigma_v degree μ μ' 1_{GL(O_{E_v})} 1_{GL(O_v)}`.
2. For every `v ∈ s` with `v ∉ s₀` and all Haar measures `μ` on
   `GL_{r+1}(K_v)` and `μ'` on `GL_{r+1}(E_v)`, there are Schwartz–Bruhat
   functions `φ` on `GL_{r+1}(E_v)` and `f` on `GL_{r+1}(K_v)` such that
   * `AreConcordant sigma_v degree μ μ' φ f`;
   * `f(x)` is a nonnegative real number for every `x`;
   * `f` takes the value `1` at the image of `gamma` in `GL_{r+1}(K_v)`.

The statement makes no assertion at the places of `s₀`.

The module also proves `positiveConcordance_atRationalNorm`: under the same
three hypotheses, the functions `φ` and `f` of item 2 exist at every finite
place `v` of `K` and for all Haar measures `μ`, `μ'`.

## Proof

`positiveConcordance_atRationalNorm` is proved first. The image
`gamma_v` of `gamma` in `GL_{r+1}(K_v)` is regular semisimple, because its
characteristic polynomial is the image of that of `gamma` and separability
is preserved by the field extension `K → K_v`. It is a norm for `sigma_v`:
`localize_normAssociated` shows that the image of `delta` in
`GL_{r+1}(E_v)` and `gamma_v` are associated. The local algebra carries the
module topology over `K_v` (`LocalBaseChangeAlgebra.isModuleTopology`) and
`sigma_v` makes it a cyclic algebra of the same degree
(`isCyclicAlgebra_localGalois`). `positiveRegularConcordance`, applied to
`gamma_v` and the whole group as neighbourhood, then gives concordant
Schwartz–Bruhat functions `φ`, `f` with `f ≥ 0` and `f(gamma_v) = 1`.

`rationalFinitePlaceTests` proves the statement. The components of the
adelic points `qG` and `qW` are integral at all but finitely many finite
places (`eventually_glIntegralFamily` and `eventually_weilIntegralFamily`),
and `cofiniteUnitConcordance` gives the concordance of the two integral
indicators, for all Haar measures of mass one on the integral subgroups,
at all but finitely many finite places. Let `s` be the union of `s₀` with
the finite set of places at which one of these three properties fails.
Item 1 holds by the choice of `s`, and item 2 is
`positiveConcordance_atRationalNorm` at the place `v`.

## Sources

The statement is an internal auxiliary result. Concordance is
Henniart–Lemaire (2011), *Changement de base et induction automorphe pour
`GL_n` en caractéristique non nulle*, I.2.5. The concordance of the unit
elements at the unramified places is the fundamental lemma for the unit
element, Arthur–Clozel (1989), *Simple algebras, base change, and the
advanced theory of the trace formula*, Ch. 1, §4, and Henniart–Lemaire,
I.6.6. The choice of test functions at the finite places after a global
pair has been fixed follows Henniart–Lemaire, I.6.8.
