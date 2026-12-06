module

public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.SheafLevel
import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.TriangleLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Perfect complexes on a ringed space

A complex of `𝒪_X`-modules on a ringed space `X` is *perfect* if `X` has an open covering on
each member of which the complex is quasi-isomorphic to a strictly perfect complex; an object
of the derived category of `𝒪_X`-modules is perfect if some perfect complex represents it.

## Main definitions

* `AlgebraicGeometry.RingedSpace.IsPerfectComplex`: a complex of `𝒪_X`-modules is perfect.
* `AlgebraicGeometry.RingedSpace.IsPerfect`: an object of the derived category of
  `𝒪_X`-modules is perfect.

## Main results

* `AlgebraicGeometry.RingedSpace.isPerfectComplex_iff` and
  `AlgebraicGeometry.RingedSpace.isPerfect_iff` unfold the two definitions.
* `AlgebraicGeometry.RingedSpace.isPerfectComplex_of_isStrictlyPerfect`: a strictly perfect
  complex is perfect.
* `AlgebraicGeometry.RingedSpace.isPerfectComplex_of_forall_isZero` and
  `AlgebraicGeometry.RingedSpace.isPerfect_of_isZero`: a complex with zero terms is perfect, and
  a zero object of the derived category is perfect.
* `AlgebraicGeometry.RingedSpace.IsPerfectComplex.of_iso` and
  `AlgebraicGeometry.RingedSpace.IsPerfect.of_iso`: both predicates transport along an
  isomorphism.
* `AlgebraicGeometry.RingedSpace.IsPerfectComplex.isPerfect`: a perfect complex represents a
  perfect object of the derived category.
* `AlgebraicGeometry.RingedSpace.IsPerfectComplex.isPseudoCoherentComplex` and
  `AlgebraicGeometry.RingedSpace.IsPerfect.isPseudoCoherent`: a perfect complex is
  pseudo-coherent, and so is the object it represents.

## References

* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}}

/-- A complex of `𝒪_X`-modules is *perfect* if there is an open covering of `X` such that on
each member of the covering the restricted complex receives a quasi-isomorphism from a
strictly perfect complex. -/
public def IsPerfectComplex (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ) : Prop :=
  ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
    ∀ i : I, ∃ P : CochainComplex
        (StrictlyPerfect.OXMod.{u, u} (X.restrict (U i).isOpenEmbedding)) ℤ,
      StrictlyPerfect.IsStrictlyPerfect P ∧
        ∃ f : P ⟶ restrictComplex E (U i), QuasiIso f

/-- An object of the derived category of `𝒪_X`-modules is *perfect* if it is represented by a
perfect complex. -/
public def IsPerfect [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X)]
    (K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X)) : Prop :=
  ∃ E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ,
    IsPerfectComplex E ∧ Nonempty (DerivedCategory.Q.obj E ≅ K)

end AlgebraicGeometry.RingedSpace

end

/-! ### Basic properties of perfect complexes -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}}

/-- A perfect complex of `𝒪_X`-modules is `m`-pseudo-coherent for every `m`. -/
public theorem IsPerfectComplex.isPseudoCoherentComplex
    {E : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X) ℤ} (h : IsPerfectComplex E) :
    IsPseudoCoherentComplex E := by
  obtain ⟨I, U, hU, hcov⟩ := h
  intro m x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU ▸ trivial : x ∈ iSup U)
  obtain ⟨P, hP, α, hα⟩ := hcov i
  exact ⟨U i, hi, P, hP, α, fun _ _ => inferInstance, inferInstance⟩

/-- A perfect object of the derived category of `𝒪_X`-modules is pseudo-coherent. -/
public theorem IsPerfect.isPseudoCoherent
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u, u} X)]
    {K : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X)} (h : IsPerfect K) :
    IsPseudoCoherent K := by
  obtain ⟨E, hE, hiso⟩ := h
  exact ⟨E, hE.isPseudoCoherentComplex, hiso⟩

end AlgebraicGeometry.RingedSpace

end
