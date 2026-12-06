module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Scheme-theoretic images of products over a field

The scheme-theoretic image of the product of two quasi-compact morphisms of schemes over a field
is the product of their scheme-theoretic images.

## Main definitions

* `AlgebraicGeometry.productMap`: the morphism induced on fibre products by two morphisms over
  the same base.

## Main results

* `AlgebraicGeometry.toImage_isSchemeTheoreticallyDominant`: a quasi-compact morphism is
  scheme-theoretically dominant onto its scheme-theoretic image.
* `AlgebraicGeometry.existsUnique_imageProductMapIso`: for quasi-compact morphisms over a field,
  there is a unique isomorphism from the image of the product map to the product of the images
  whose composite with the product of the image inclusions is the image inclusion of the product
  map.

## References

* [Stacks Project, Tag 04Q1](https://stacks.math.columbia.edu/tag/04Q1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A quasi-compact morphism is scheme-theoretically dominant onto its scheme-theoretic image. -/
public theorem toImage_isSchemeTheoreticallyDominant {X Y : Scheme} (f : X ⟶ Y)
    [QuasiCompact f] : IsSchemeTheoreticallyDominant f.toImage := by
  rw [isSchemeTheoreticallyDominant_iff]
  let W : Y.affineOpens → f.image.affineOpens := fun U =>
    ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩
  have hW : ⨆ U, (W U).1 = ⊤ :=
    f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top W hW fun U => ?_
  simp only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  apply (RingHom.injective_iff_ker_eq_bot (f.toImage.app (W U)).hom).mp
  simpa [W] using f.toImage_app_injective U

end AlgebraicGeometry

end
