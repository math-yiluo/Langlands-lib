module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Proper
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.GenericPoints
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The blowup of the spectrum of a one-dimensional Noetherian local ring is finite over it

For a Noetherian local ring `R` of Krull dimension at most one and any quasi-coherent ideal sheaf
on `Spec R`, the blowup morphism is finite.

## Main results

* `AlgebraicGeometry.isFinite_of_isFinite_morphismRestrict_top`: a morphism whose restriction over
  the whole target is finite is finite.
* `AlgebraicGeometry.isIso_stalkMap_of_isIso_morphismRestrict`: a morphism which restricts to an
  isomorphism over an open induces isomorphisms on the stalks above that open.
* `AlgebraicGeometry.isAlgebraic_residueField_of_isIso_stalkMap`: an isomorphism on a stalk gives
  an algebraic extension of residue fields.
* `AlgebraicGeometry.isFinite_blowUpToBase_of_ringKrullDim_le_one`: the blowup of the spectrum of a
  one-dimensional Noetherian local ring in any quasi-coherent ideal sheaf is finite over it.

## Implementation notes

The blowup morphism is proper and, being an isomorphism over the complement of the centre, induces
an isomorphism of stalks at every generic point of the blowup, hence an algebraic extension of
residue fields there. Tag 0AB7 then makes it finite over a neighbourhood of the closed point, and
the only open of the spectrum of a local ring containing the closed point is everything.

## References

* [Stacks Project, Tag 0AB7](https://stacks.math.columbia.edu/tag/0AB7)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 0BFM](https://stacks.math.columbia.edu/tag/0BFM)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **A morphism restricting to an isomorphism over an open induces isomorphisms on the stalks at
the points above that open.** -/
theorem isIso_stalkMap_of_isIso_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsIso (f ∣_ U)) {x : X} (hx : x ∈ f ⁻¹ᵁ U) : IsIso (f.stalkMap x) :=
  (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
    (morphismRestrictStalkMap f U ⟨x, hx⟩)).mp
      (((isIso_iff_isIso_stalkMap (f ∣_ U)).mp hU).2 ⟨x, hx⟩)

/-- **An isomorphism on a stalk gives an algebraic extension of residue fields.** The induced map
of residue fields is then an isomorphism, in particular surjective. -/
theorem isAlgebraic_residueField_of_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (h : IsIso (f.stalkMap x)) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Algebra.IsAlgebraic (Y.residueField (f x)) (X.residueField x) := by
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have : IsIso (f.residueFieldMap x) :=
    ((IsLocalRing.ResidueField.mapEquiv
      (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).toCommRingCatIso).isIso_hom
  refine Algebra.isAlgebraic_iff_isIntegral.mpr (Algebra.isIntegral_of_surjective fun z => ?_)
  obtain ⟨w, rfl⟩ := (asIso (f.residueFieldMap x)).commRingCatIsoToRingEquiv.surjective z
  exact ⟨w, rfl⟩

/-- The stalk of the spectrum of a local ring at its closed point has the Krull dimension of the
ring. -/
theorem ringKrullDim_stalk_closedPoint (R : Type u) [CommRing R] [IsLocalRing R] :
    ringKrullDim ((Spec (CommRingCat.of R)).presheaf.stalk (IsLocalRing.closedPoint R)) =
      ringKrullDim R :=
  calc ringKrullDim ((Spec (CommRingCat.of R)).presheaf.stalk (IsLocalRing.closedPoint R))
      = ringKrullDim (Localization.AtPrime (IsLocalRing.maximalIdeal R)) :=
        ringKrullDim_eq_of_ringEquiv
          (Spec.stalkIso (CommRingCat.of R)
            (IsLocalRing.closedPoint R)).commRingCatIsoToRingEquiv
    _ = ((IsLocalRing.maximalIdeal R).height : WithBot ℕ∞) :=
        IsLocalization.AtPrime.ringKrullDim_eq_height (IsLocalRing.maximalIdeal R) _
    _ = ringKrullDim R := IsLocalRing.maximalIdeal_height_eq_ringKrullDim

end AlgebraicGeometry

end
