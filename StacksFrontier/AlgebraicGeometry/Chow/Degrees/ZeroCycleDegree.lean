module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.FieldTheory.RatFunc.Degree
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.Codimension
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
public import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.LocalRing
public import StacksFrontier.AlgebraicGeometry.Properties.CohenMacaulayCharacterization
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.Basic
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The degree of a zero cycle

Let `(S, δ)` be a base situation for Chow homology whose dimension function vanishes
identically — the case of interest being `S = Spec(k)` for a field `k`, where `δ = 0` is the
only possibility. Then `S` carries no integral closed subscheme of delta-dimension one, so no
zero cycle on `S` is rationally equivalent to zero and `A_0(S) = Z_0(S)`. If moreover `S` has a
single point, a zero cycle on `S` is just an integer, and `A_0(S) ≅ ℤ`.

For `p : X ⟶ S` proper, the *degree* of a zero cycle on `X` is its proper pushforward to `S`
read through that identification. At the level of cycles this is `Stacks.Chow.cycleDegree`: the
coefficient at the point of `S` of the pushforward cycle.

## Main definitions

* `Stacks.Chow.cycleDegree` — the degree of a zero cycle, at the level of cycles.
* `Stacks.Chow.chowGroupBaseEquivInt` — the identification `A_0(S) ≅ ℤ` for a one-point base
  with vanishing dimension function, normalised so that the fundamental cycle goes to one.

## Main results

* `Stacks.Chow.relativeDimension_of_isClosedImmersion` — a closed subscheme of the base has the
  relative dimension its image has in the base.
* `Stacks.Chow.rationalEquivalences_id_eq_bot` — over a base with vanishing dimension function
  no nonzero zero cycle on the base is rationally equivalent to zero.
* `Stacks.Chow.chowGroupBaseEquivInt_mk` — the identification `A_0(S) ≅ ℤ` reads off the
  coefficient at the point of `S`.
* `Stacks.Chow.cycleDegree_eq_zero_of_mem_rationalEquivalences` — granted Stacks 02S2 for `p`, a
  zero cycle rationally equivalent to zero has degree zero.
* `Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_schemeDeltaDimension_le` —
  Stacks 02S2 holds for every proper morphism out of a scheme of delta-dimension at most `k`.

## Implementation notes

The base is a `Stacks.Chow.ChowSituation` whose dimension function vanishes, with a chosen point,
rather than literally `Spec(k)`; for a field `k` it is `Stacks.Chow.fieldChowSituation k`, whose
base scheme is `Spec(k)` definitionally.

## References

* [Stacks Project, Tag 0AZ0](https://stacks.math.columbia.edu/tag/0AZ0)
* [Stacks Project, Tag 0AZ1](https://stacks.math.columbia.edu/tag/0AZ1)
* [Stacks Project, Tag 02QM](https://stacks.math.columbia.edu/tag/02QM)
* [Stacks Project, Tag 02R4](https://stacks.math.columbia.edu/tag/02R4)
* [Stacks Project, Tag 02RW](https://stacks.math.columbia.edu/tag/02RW)
* [Stacks Project, Tag 02S2](https://stacks.math.columbia.edu/tag/02S2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Stacks.Chow

/-! ### The base situation of a field -/

/-- The base scheme of the base situation of a field is the spectrum of that field. -/
@[simp]
theorem fieldChowSituation_S (k : Type u) [Field k] :
    (fieldChowSituation k).S = AlgebraicGeometry.Spec (.of k) :=
  rfl

/-- The base scheme of the base situation of a field has at most one point. -/
instance (k : Type u) [Field k] : Subsingleton (fieldChowSituation k).S :=
  inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))

/-! ### Relative dimension over a base with vanishing dimension function -/

variable (C : ChowSituation.{u})

/-! ### The degree of a zero cycle -/

section Cycles

variable {X : Scheme.{u}} (p : X ⟶ C.S) [IsProper p]

end Cycles

/-! ### Zero cycles on a base with vanishing dimension function -/

section VanishingDimensionFunction

variable (hδ : ∀ s : C.S, C.dimensionFunction s = 0)

include hδ

end VanishingDimensionFunction

/-! ### The identification of the Chow group of the base with the integers -/

section OnePointBase

variable (hδ : ∀ s : C.S, C.dimensionFunction s = 0) [Subsingleton C.S]

include hδ

/-! ### The descent of the degree to rational equivalence -/

variable {X : Scheme.{u}} (p : X ⟶ C.S) [IsProper p]

end OnePointBase

/-! ### Stacks 02S2 for a source of small delta-dimension -/

end Stacks.Chow

end
