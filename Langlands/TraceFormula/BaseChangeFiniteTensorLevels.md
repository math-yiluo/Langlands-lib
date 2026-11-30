# Common finite levels for base-change tensor families

The module gives, for the general linear group over a number field `K` and
for its Weil restriction from a finite extension `L`, one compact open
subgroup of the finite adelic group that fixes a whole family of finite
tensor tests over a finite set `s` of finite places. The tensor factors at
the places of `s` are prescribed local tests, the factors at the places
outside `s` are the indicators of the integral subgroups, and the factor at
a distinguished place `v₀` of `s` ranges over the functions bi-invariant
under a prescribed compact open subgroup of a model of the local group. On
the ordinary side `v₀` is an element of `s`. On the Weil side `v₀` is any
finite place, and when `v₀ ∉ s` the varying function does not enter the
tensor.

## Ordinary side

Let `K` be a number field, `r` a natural number, `s` a finite set of finite
places of `K`, `v₀ ∈ s`, `F` a `p`-adic field and `eF : K_{v₀} ≃ F` a ring
isomorphism continuous in both directions. Let `G = cyclicBaseGroup K (r + 1)`
and `κ = localFieldGL K r s v₀ F eF` the induced identification of
`GL_{r+1}(K_{v₀})` with `GL_{r+1}(F)`.

`OrdinaryFiniteTensorLevelsStatement K r s v₀ F eF hF hF'`: for every family
`fixed v` of Schwartz–Bruhat functions on the groups `GL_{r+1}(K_v)`, `v ∈ s`,
and every compact open subgroup `J` of `GL_{r+1}(F)`, there are open
subgroups `U v` of `GL_{r+1}(K_v)`, `v ∈ s`, such that

* `U v₀` is the preimage of `J` under `κ`;
* every `U v` is compact, and `fixed v` is bi-invariant under `U v` for
  `v ≠ v₀`;
* `placeTensorLevel K r s U` is a compact subgroup of the finite adelic
  group of `G`, and for every Schwartz–Bruhat function `h` on `GL_{r+1}(F)`
  bi-invariant under `J`, the finite tensor
  `placeTensorTest K r s v₀ F eF hF hF' fixed h` is bi-invariant under it.

`ordinaryFiniteTensorLevels` proves this: `commonCompactOpenBiInvariance`
gives a compact open subgroup fixing each `fixed v`, the subgroup at `v₀` is
replaced by the preimage of `J`, and `ordinaryPlaceTensorLevel` gives
compactness of the tensor level and the bi-invariance of the tensors.

`placeTensorTest_finite_eq_product` evaluates the ordinary tensor at the
finite component of an adelic point `x`: it is the indicator of the points
integral at all places outside `s` times the product over `v ∈ s` of the
local tests at the components of `x`, where the test at `v₀` is the pullback
of `h` under `κ`. It follows from `generalLinearFiniteTensorFormula`.

## Weil side

Let `L` be a field that is a finite-dimensional `K`-algebra,
`W = cyclicWeilGroup K L n`, `B v = K_v ⊗_K L`
(`LocalBaseChangeAlgebra K L (Sum.inr v)`), and `U v = localIntegralFamily K L n (Sum.inr v)`
the integral subgroup of the local points of `W` at a finite place `v`. Fix
a finite set `s` of finite places and a finite place `v₀`. Let `E` be a
commutative topological ring with a ring isomorphism `eE : B v₀ ≃ E`
continuous in both directions. Assume that `finiteTensorTail K W s U` is
clopen in the finite adelic group and that the set of finite adelic points
integral at every place is compact.

Let `fixed v` be a Schwartz–Bruhat function on `GL_n(B v)` for every finite
place `v`, and `h` a Schwartz–Bruhat function on `GL_n(E)`. Form the family
of local functions on the local points of `W` whose member at `v ≠ v₀` is
the pullback of `fixed v` under `localPointsHomeomorph K L n (Sum.inr v)`
and whose member at `v₀` is the pullback of `h` under
`twistedLocalModelCoordinates K L n v₀ eE`.
`weilPlaceTensorTest K L n s v₀ eE hE hE' hTail hInt fixed h` is the finite
Schwartz tensor `finiteSchwartzTensor K W s U` of this family. That tensor
reads the family only at the places of `s`:

* its factor at a place `v ∈ s`, `v ≠ v₀`, is the pullback of `fixed v`;
* if `v₀ ∈ s`, its factor at `v₀` is the pullback of `h`;
* its factor at every place outside `s` is the indicator of the integral
  subgroup `U v`.

In particular, if `v₀ ∉ s` the tensor does not depend on `h`, and its factor
at `v₀` is the indicator of `U v₀`. The evaluation lemma
`weilPlaceTensorTest_finite_eq_product` below states this description.

`WeilFiniteTensorLevelsStatement K L n s v₀`: under the two topological
hypotheses, for every family `fixed` and every compact open subgroup `J` of
`GL_n(E)`, there is a compact open subgroup `level` of the finite adelic
group of `W` such that `weilPlaceTensorTest … fixed h` is bi-invariant under
`level` for every `h` bi-invariant under `J`.

`weilFiniteTensorLevels` proves this: `finiteBaseChangeLocalGroups` gives the
Hausdorff, locally compact and totally disconnected topology of the local
groups, so each pulled-back `fixed v` is fixed by a compact open subgroup;
the subgroup at `v₀` is replaced by the preimage of `J`, and
`adelicFiniteSchwartzTensor` gives the level. The construction uses the
local point groups of `W` themselves, including at places where `B v` is a
product of fields.

Two evaluation lemmas are proved. `weilPlaceTensorTest_finite_eq_product`
writes the value at the finite component of an adelic point as the indicator
of the points integral outside `s` times the product over `v ∈ s` of the
tests in the coordinates `localPointsHomeomorph`, with the test at `v₀` the
pullback of `h` under `generalLinearRingEquiv eE`.
`weilPlaceTensorTest_finite_eq_local_mul_exterior` writes it, when `v₀ ∈ s`,
as the value of `h` at the component at `v₀` times
`finiteSchwartzTensorExterior`, which does not depend on `h`.

## Sources

The existence of a common compact open level for finitely many locally
constant compactly supported functions is standard; the tensor tests with
one varying factor are those of the global comparison in Arthur–Clozel
(1989), Ch. 1, §4, and Henniart–Lemaire (2011), I.6.8. The fixed-level
formulation is internal.
