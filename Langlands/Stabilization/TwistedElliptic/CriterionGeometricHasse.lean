import Langlands.Stabilization.TwistedElliptic.CriterionDerivedHasse
import Langlands.Stabilization.TwistedElliptic.CriterionCrossedRealization
import Langlands.Stabilization.TwistedElliptic.StableIndex
import Langlands.GroupScheme.Rational.CentralMuCocycleLift

/-! # Projected geometric coboundaries over the adeles -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme GroupScheme.GaloisCocycle Global GaloisH1
open Elliptic (levelMap)

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
    {C D G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

private theorem common_level_of_crossed [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (c : Gal F → Geom C) (hc : IsLocallyConstant c)
    (h1 : c 1 = 1) (X : WidePoints G) :
    ∃ (E : FiniteGaloisIntermediateField F K) (x : Lie.AffinePoints G (E ⊗[F] Adeles F)),
      Lie.affineMap G (levelMap E.1) x = X ∧ ∀ σ ∈ E.1.fixingSubgroup, c σ = 1 := by
  obtain ⟨L, _, _, x, hx⟩ := Elliptic.exists_levelMap_eq (A := Adeles F) G X
  obtain ⟨M, hM⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F K hc
  let L' : FiniteGaloisIntermediateField F K := ⟨L⟩
  let E := L' ⊔ M
  have hL : L ≤ E.1 := (FiniteGaloisIntermediateField.le_iff L' E).mp le_sup_left
  have hME : M.1 ≤ E.1 := (FiniteGaloisIntermediateField.le_iff M E).mp le_sup_right
  let r := Algebra.TensorProduct.map (IntermediateField.inclusion hL) (AlgHom.id F (Adeles F))
  have he : (levelMap E.1).comp r = levelMap L := by
    ext <;> simp [r, levelMap]
  refine ⟨E, Lie.affineMap (B := E ⊗[F] Adeles F) G r x, ?_, fun σ hσ => ?_⟩
  · rw [← Lie.affineMap_comp, he, hx]
  · simpa only [one_mul, h1] using hM 1 σ (IntermediateField.fixingSubgroup_le hME hσ)

private theorem finite_local (E : Type u) [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (ξ : Cocycle G (GaloisCocycle.cover F E))
    (x : Lie.AffinePoints G (E ⊗[F] Adeles F))
    (hx : ∀ σ, Lie.affineMap G
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] Adeles F) (value ξ σ) =
      x * (TensorGaloisPoint.conjugate F E (Adeles F) G σ x)⁻¹) : ξ.LocallyTrivial := by
  have he : ξ = ofValues (value ξ) (value_mul ξ) := by
    have h {Z} (a b : Z ⟶ GaloisCocycle.cover F E) :=
      toFun_eq_of_value_eq ξ (ofValues (value ξ) (value_mul ξ))
        (fun σ => (value_ofValues _ _ σ).symm) a b
    generalize ofValues (value ξ) (value_mul ξ) = ξ₂ at h ⊢
    cases ξ
    cases ξ₂
    congr
    funext Z a b
    exact h a b
  rw [he]
  rintro (v | v)
  · let : CharZero v.Completion :=
      charZero_of_injective_algebraMap (algebraMap F v.Completion).injective
    exact Elliptic.isTrivial_baseChange_ofValues G (value ξ) (value_mul ξ) x hx
      (Kv := v.Completion) (adeleProjection F (.inl v))
  · let : CharZero (FiniteCompletion F v) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
    exact Elliptic.isTrivial_baseChange_ofValues G (value ξ) (value_mul ξ) x hx
      (Kv := FiniteCompletion F v) (adeleProjection F (.inr v))

private theorem local_of_diagonal [IsAffine G.X.left]
    (E : IntermediateField F K) [FiniteDimensional F E]
    [IsGalois F E] (ξ : Cocycle G (GaloisCocycle.cover F E))
    (x : Lie.AffinePoints G (E ⊗[F] Adeles F))
    (h : ∀ σ : Gal F, diagonal G (value (ξ.refine (coverMap F E K)) σ) =
      Lie.affineMap G (levelMap E) x * (action G σ (Lie.affineMap G (levelMap E) x))⁻¹) :
    ξ.LocallyTrivial := by
  apply finite_local E ξ x
  intro s
  obtain ⟨σ, rfl⟩ : ∃ σ : Gal F, σ.restrictNormal E = s :=
    ⟨s.liftNormal K, s.restrict_liftNormal K⟩
  apply CocharacterDatum.affineMap_injective (levelMap (A := Adeles F) E)
    (Elliptic.levelMap_injective E)
  rw [Elliptic.affineMap_levelMap_includeLeft, map_mul, map_inv, Elliptic.affineMap_levelMap_conjugate]
  have he := h σ
  rw [value_refine, Elliptic.relativeExtend_eq_affineMap] at he
  exact he

/-- If a cocycle in the simply connected derived cover projects to an
adelic coboundary, the projected cocycle is a geometric coboundary. -/
theorem geometric_hasse {d : D ⟶ G} {π : C ⟶ D} (h : IsSimplyConnectedDerivedCover d π)
    (c : Gal F → Geom C) (hc : IsLocallyConstant c)
    (hcross : ∀ σ τ : Gal F, c (σ * τ) = c σ * σ • c τ)
    (X : WidePoints G) (hX : ∀ σ : Gal F, diagonal G (onPoints (π ≫ d) (c σ)) =
      X * (action G σ X)⁻¹) :
    ∃ g : Geom G, ∀ σ : Gal F, onPoints (π ≫ d) (c σ) = g * (σ • g)⁻¹ := by
  have : IsAffineHom G.X.hom := h.isConnectedReductive.isAffineHom
  have : Smooth G.X.hom := h.isConnectedReductive.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom C.X.hom :=
    h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have h1 : c 1 = 1 := by
    have e := hcross 1 1
    rw [one_mul, one_smul] at e
    exact (mul_left_cancel ((mul_one (c 1)).trans e)).symm
  obtain ⟨E, x, hx, hE⟩ := common_level_of_crossed c hc h1 X
  let b := GaloisCocycleFiniteRecovery.value C c hcross E.1 hE
  have hb := GaloisCocycleFiniteRecovery.value_mul C c hcross E.1 hE
  let ξ := ofValues b hb
  let r := coverMap F E K
  have he (σ : Gal F) : value ((ξ.refine r).map (π ≫ d)) σ = onPoints (π ≫ d) (c σ) := by
    change onPoints (π ≫ d) (value (ξ.refine (coverMap F E K)) σ) = _
    rw [value_refine, show ξ = ofValues b hb from rfl, value_ofValues]
    exact congrArg (onPoints (π ≫ d))
      (GaloisCocycleFiniteRecovery.extend_value C c hcross E.1 hE σ)
  have hl : (ξ.map (π ≫ d)).LocallyTrivial := by
    apply local_of_diagonal E.1 _ x
    intro σ
    rw [hx]
    exact (congrArg (diagonal G) (he σ)).trans (hX σ)
  obtain ⟨g, hg⟩ := isTrivial_map_cover h (ξ.refine r) (hl.refine r)
  refine ⟨g, fun σ => ?_⟩
  rw [← he σ]
  have e := hg (𝟙 _) (arrow F K σ)
  rw [Category.id_comp] at e
  exact e

end Langlands.Stabilization.TwistedElliptic.Adelic
