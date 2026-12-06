module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Changing the adjunction in a mate, and mates under the hom-set bijection

Let `L₁ ⊣ R` and `L₂ ⊣ R` be two adjunctions with the same right adjoint.  The two left
adjoints are canonically isomorphic, by `CategoryTheory.Adjunction.leftAdjointUniq`, and this
file records what that does to the mates correspondence: a 2-cell between right adjoints has
mates with respect to either adjunction, and the two mates differ by whiskering with the
canonical isomorphism.

The file also records how conjugates and mates act on individual morphisms through the
hom-set bijections of the adjunctions involved.  For a square of adjunctions, transposing a
morphism `L_a X ⟶ Y` along the bottom-right route and transposing it along the top-left route
differ exactly by the mate of the given 2-cell; this is the element-level form of the mates
correspondence, and it is what identifies a base-change comparison map on a square with the
transpose of a morphism.

## Main results

* `Stacks.CategoryTheory.conjugateEquiv_leftAdjointUniq_hom`: the conjugate of the canonical
  comparison of two left adjoints of the same functor is the identity.
* `Stacks.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom`: for two adjunctions
  whose right adjoints are merely isomorphic, the conjugate of the canonical comparison of the
  left adjoints is the inverse of the given isomorphism of the right adjoints.
* `Stacks.CategoryTheory.mateEquiv_symm_eqToHom_comp_counit`: when the square of right adjoints
  commutes on the nose and the two further functors of the square themselves have left adjoints,
  the mate of that identity is pinned by one equation: its adjunct is the canonical comparison of
  the two left adjoints of the common right-adjoint composite, followed by the counit.
* `CategoryTheory.Adjunction.homEquiv_leftAdjointUniq_hom_app_comp`: precomposition with the
  canonical comparison of two left adjoints of the same functor identifies the two hom-set
  bijections.
* `CategoryTheory.Adjunction.homEquiv_symm_comp_rightAdjointUniq_hom_app`: appending the canonical
  comparison of two right adjoints of isomorphic left adjoints changes an adjunct only by that
  isomorphism of left adjoints.
* `Stacks.CategoryTheory.mateEquiv_symm_congr_left` and
  `Stacks.CategoryTheory.mateEquiv_symm_congr_right`: replacing the left-hand (respectively
  right-hand) adjunction of a mate by another adjunction with the same right adjoint whiskers
  the mate by the canonical comparison of the two left adjoints.
* `Stacks.CategoryTheory.homEquiv_conjugate`: precomposing with the conjugate of a 2-cell
  between right adjoints transposes to postcomposing with that 2-cell.
* `Stacks.CategoryTheory.homEquiv_conjugate'`: the same identity with the 2-cell given on the
  left adjoints instead, which is the form in which a comparison of two left adjoints arrives.
* `Stacks.CategoryTheory.homEquiv_mate`: the same statement for a square of adjunctions, with
  the mate of the 2-cell in place of the 2-cell.
* `Stacks.CategoryTheory.mateEquiv_eq_of_counit`: the converse of
  `CategoryTheory.mateEquiv_counit` — a 2-cell between the right adjoints whose counit square
  commutes *is* the mate. Together the two make the counit square a characterization of the
  mate, which is what lets a comparison morphism built by other means be recognized as one.
* `Stacks.CategoryTheory.isIso_map_counit_of_isIso_mateEquiv_app` and
  `Stacks.CategoryTheory.isIso_map_mateEquiv_app_of_isIso_map_counit`: the counit square read
  as a factorization through three morphisms, so that invertibility transfers along it in
  either direction.

## Implementation notes

The first two statements are immediate from Mathlib's
`CategoryTheory.conjugateEquiv_mateEquiv_vcomp` and
`CategoryTheory.mateEquiv_conjugateEquiv_vcomp`, which compute the mate of a 2-cell
whiskered by a natural transformation on one side in terms of the conjugate of that
transformation.  The content is therefore entirely in
`conjugateEquiv_leftAdjointUniq_hom`, which says that the relevant conjugate is the identity;
that in turn is the triangle identity, via
`CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app`.

`homEquiv_mate` is deduced from `homEquiv_conjugate` applied to the composite adjunctions
`a.comp b` and `c.comp d`, after which `CategoryTheory.Adjunction.comp_homEquiv` splits both
sides into the two one-step transposes and `CategoryTheory.unit_mateEquiv_symm` identifies the
remaining comparison.
-/

@[expose] public section

open CategoryTheory TwoSquare

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

end CategoryTheory.Adjunction

namespace Stacks.CategoryTheory

variable {A : Type u₁} {B : Type u₂} {E : Type u₃} {F : Type u₄}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} E] [Category.{v₄} F]

/-- The conjugate, with respect to two adjunctions with the same right adjoint `R`, of the
canonical comparison of their left adjoints is the identity of `R`. -/
theorem conjugateEquiv_leftAdjointUniq_hom {L₁ L₂ : A ⥤ B} {R : B ⥤ A}
    (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R) :
    conjugateEquiv adj₂ adj₁ (Adjunction.leftAdjointUniq adj₁ adj₂).hom = 𝟙 R := by
  ext d
  simp only [conjugateEquiv_apply_app, NatTrans.id_app]
  rw [← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app,
    adj₂.right_triangle_components]

variable {G : A ⥤ E} {H : B ⥤ F}

/-- Replacing the adjunction on the left-hand side of a mate by another adjunction with the
same right adjoint whiskers the mate by the canonical comparison of the two left adjoints. -/
theorem mateEquiv_symm_congr_left {L₁ L₂ : A ⥤ B} {R : B ⥤ A} {L₃ : E ⥤ F} {R₃ : F ⥤ E}
    (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R) (adj₃ : L₃ ⊣ R₃) (β : TwoSquare R H G R₃) :
    (mateEquiv adj₁ adj₃).symm β =
      ((mateEquiv adj₂ adj₃).symm β).whiskerLeft
        (Adjunction.leftAdjointUniq adj₂ adj₁).hom := by
  apply (mateEquiv adj₁ adj₃).injective
  rw [Equiv.apply_symm_apply, CategoryTheory.conjugateEquiv_mateEquiv_vcomp adj₁ adj₂ adj₃,
    Equiv.apply_symm_apply, conjugateEquiv_leftAdjointUniq_hom]
  ext d
  simp [TwoSquare.whiskerTop]

/-- Replacing the adjunction on the right-hand side of a mate by another adjunction with the
same right adjoint whiskers the mate by the canonical comparison of the two left adjoints. -/
theorem mateEquiv_symm_congr_right {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ L₃ : E ⥤ F} {R : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R) (adj₃ : L₃ ⊣ R) (β : TwoSquare R₁ H G R) :
    (mateEquiv adj₁ adj₃).symm β =
      ((mateEquiv adj₁ adj₂).symm β).whiskerRight
        (Adjunction.leftAdjointUniq adj₃ adj₂).hom := by
  apply (mateEquiv adj₁ adj₃).injective
  rw [Equiv.apply_symm_apply, CategoryTheory.mateEquiv_conjugateEquiv_vcomp adj₁ adj₂ adj₃,
    Equiv.apply_symm_apply, conjugateEquiv_leftAdjointUniq_hom]
  ext d
  simp [TwoSquare.whiskerBottom]

/-! ### The counit square of a mate -/

section Counit

variable {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : E ⥤ F} {R₂ : F ⥤ E}

end Counit

section Lift

variable {C₁ C₂ C₃ C₄ D₁ D₂ D₃ D₄ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Category C₄] [Category D₁] [Category D₂] [Category D₃] [Category D₄]
  {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} {L₂ : C₃ ⥤ C₄} {R₂ : C₄ ⥤ C₃} {G : C₁ ⥤ C₃} {H : C₂ ⥤ C₄}
  {L₁' : D₁ ⥤ D₂} {R₁' : D₂ ⥤ D₁} {L₂' : D₃ ⥤ D₄} {R₂' : D₄ ⥤ D₃} {G' : D₁ ⥤ D₃}
  {H' : D₂ ⥤ D₄} {U₁ : C₁ ⥤ D₁} {U₂ : C₂ ⥤ D₂} {U₃ : C₃ ⥤ D₃} {U₄ : C₄ ⥤ D₄}

end Lift

end Stacks.CategoryTheory

end
