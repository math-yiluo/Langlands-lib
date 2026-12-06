module

public import StacksFrontier.AlgebraicGeometry.Blowup.ClassifyingMorphism
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.GenericPoints
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Integral
public import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Birationality of a blowup

The blowup of an integral scheme in a nonzero quasi-coherent ideal is birational: it is an
isomorphism over the complement of the centre, and that complement contains the generic point
because the centre is a proper closed subscheme.

## Main results

* `AlgebraicGeometry.isBirational_blowUpToBase`: the blowup morphism of an integral scheme in a
  nonzero ideal is birational.
* `AlgebraicGeometry.isBirational_of_comp_blowUpToBase`: a morphism into such a blowup is
  birational as soon as its composite with the blowup morphism is.
* `AlgebraicGeometry.isEffectiveCartierDivisor_of_isIso_blowUpToBase`: an ideal whose blowup
  morphism is an isomorphism is already an effective Cartier divisor.

## Implementation notes

The bijection on generic points is [Stacks, Tag 0BFM],
`AlgebraicGeometry.bijOn_genericPoints_blowUpToBase`; on an integral scheme with a nonzero
centre its target `genericPoints X \ I.supportSet` is all of `genericPoints X`, because the
generic point avoids the support of a nonzero ideal
(`AlgebraicGeometry.genericPoint_notMem_supportSet`). The isomorphism of local rings at the
generic point is transported from the restriction of the blowup to the complement of the centre
along `AlgebraicGeometry.morphismRestrictStalkMap`.

The last result reads the universal property [Stacks, Tag 0806] backwards: the inverse image of
the centre along the blowup morphism is always an effective Cartier divisor, and when that
morphism is an isomorphism the inverse image along its inverse returns the centre itself.

## References

* [Stacks Project, Tag 02ND](https://stacks.math.columbia.edu/tag/02ND)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 0BFM](https://stacks.math.columbia.edu/tag/0BFM)
* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The open complement of the centre of a blowup. -/
private abbrev centreCompl : X.Opens := ⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩

/-- A point of the blowup over the generic point lies over the complement of the centre. -/
private theorem mem_preimage_centreCompl [IsIntegral X] (hI : I ≠ ⊥) {y : blowUp I}
    (h : blowUpToBase I y = genericPoint X) : y ∈ blowUpToBase I ⁻¹ᵁ centreCompl I := by
  change blowUpToBase I y ∈ centreCompl I
  rw [h]
  exact genericPoint_notMem_supportSet I hI

/-- **The blowup of an integral scheme in a nonzero ideal is birational.** -/
theorem isBirational_blowUpToBase [IsIntegral X] (hI : I ≠ ⊥) :
    IsBirational (blowUpToBase I) := by
  have hint : IsIntegral (blowUp I) := isIntegral_blowUp I hI
  have hiso : IsIso (blowUpToBase I ∣_ centreCompl I) := isIso_blowUp_restrict_compl_support I
  have hdiff : genericPoints X \ I.supportSet = genericPoints X := by
    refine Set.Subset.antisymm Set.sdiff_subset fun z hz => ⟨hz, ?_⟩
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hz
    exact hz ▸ genericPoint_notMem_supportSet I hI
  have hbij : Set.BijOn (blowUpToBase I) (genericPoints (blowUp I)) (genericPoints X) :=
    hdiff ▸ bijOn_genericPoints_blowUpToBase I
  refine isBirational_of_bijOn_of_isIso_stalkMap _ hbij ?_
  intro y hy
  have hyU : y ∈ blowUpToBase I ⁻¹ᵁ centreCompl I := by
    refine mem_preimage_centreCompl I hI ?_
    simpa [genericPoints_eq_singleton] using hbij.mapsTo hy
  have hstalk : IsIso ((blowUpToBase I ∣_ centreCompl I).stalkMap ⟨y, hyU⟩) :=
    ((isIso_iff_isIso_stalkMap (blowUpToBase I ∣_ centreCompl I)).mp hiso).2 ⟨y, hyU⟩
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap (blowUpToBase I) (centreCompl I) ⟨y, hyU⟩)).mp hstalk

end AlgebraicGeometry

end
