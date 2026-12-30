import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSL
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealGeometry

/-! # Real forms from symmetric and alternating matrices -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization

open GroupScheme GroupScheme.GaloisPointComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local notation "K" => AlgebraicClosure ℝ
local notation "M" => Matrix (Fin 4) (Fin 4) K
local notation "V" => model K
local notation "b" => galoisBaseMap ℝ K
local notation "S" => Spec (CommRingCat.of K)

private theorem map_product (σ : Gal ℝ) (X Y : M) :
    (X * Y).map σ = X.map σ * Y.map σ :=
  σ.toRingHom.mapMatrix.map_mul X Y

private theorem dual_unique {X Y Z A : M} (ha : A.det ≠ 0) (hx : X.det = 1)
    (h : Y * A * Xᵀ = A) (h' : Z * A * Xᵀ = A) : Y = Z := by
  have hu : IsUnit (A * Xᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_mul, det_transpose, hx, mul_one]
    exact isUnit_iff_ne_zero.mpr ha
  exact hu.mul_right_cancel (by rw [← mul_assoc, ← mul_assoc, h, h'])

private theorem dual_reverse {A X Y : M} (ht : Aᵀ = A ∨ Aᵀ = -A)
    (h : Y * A * Xᵀ = A) : X * A * Yᵀ = A := by
  have h' := congrArg Matrix.transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, ← mul_assoc] at h'
  rcases ht with ht | ht
  · rwa [ht] at h'
  · rwa [ht, mul_neg, neg_mul, neg_inj] at h'

private theorem dual_map (σ : Gal ℝ) {A X Y : M} (ha : A.map σ = A)
    (h : Y * A * Xᵀ = A) : (Y.map σ) * A * (X.map σ)ᵀ = A := by
  have he := congrArg (fun Z : M => Z.map σ) h
  rw [map_product, map_product, ha] at he
  exact he

private theorem map_det_one (σ : Gal ℝ) (x : rationalPoints V) :
    ((coord x).map σ).det = 1 := by
  exact (σ.map_det (coord x)).symm.trans (by rw [coord_det, map_one])

open Classical in
private def twist (φ : V ≅ V) (τ : Gal ℝ) : (GroupScheme.baseChange (b τ)).obj V ≅ V :=
  SpecialLinear.baseChangeModelIso (Fin 4) (b τ) ≪≫
    if τ = 1 then Iso.refl V else φ

private theorem twist_one (φ : V ≅ V) (x : rationalPoints V) :
    act 1 (twist φ 1) x = x := by
  apply coord_injective
  unfold twist act
  rw [map_composite, ite_eq_left (rfl : (1 : Gal ℝ) = 1)]
  change coord (rationalPoints.map (Iso.refl V).hom
    (act (1 : Gal ℝ) (SpecialLinear.baseChangeModelIso (Fin 4) (b 1)) x)) = _
  have hid (y : rationalPoints V) : rationalPoints.map (Iso.refl V).hom y = y := by
    simp only [rationalPoints.map_apply, Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]
  rw [hid, coord_baseChange]
  rfl

variable (σ : Gal ℝ) (hσ : σ * σ = 1) (hne : σ ≠ 1)
  (hall : ∀ τ : Gal ℝ, τ = 1 ∨ τ = σ)
  (A : M) (ha : A.det ≠ 0) (ht : Aᵀ = A ∨ Aᵀ = -A) (hs : A.map σ = A)
  (φ : V ≅ V) (hφ : ∀ x, coord (rationalPoints.map φ.hom x) * A * (coord x)ᵀ = A)

include hne hφ in
private theorem twist_formula (x : rationalPoints V) :
    coord (act σ (twist φ σ) x) * A * ((coord x).map σ)ᵀ = A := by
  unfold act twist
  rw [map_composite, ite_eq_right hne, ← coord_baseChange]
  exact hφ _

include hσ hne hall ha ht hs hφ in
private theorem action_law (τ υ : Gal ℝ) (x : rationalPoints V) :
    act (τ * υ) (twist φ (τ * υ)) x = act τ (twist φ τ) (act υ (twist φ υ) x) := by
  rcases hall τ with rfl | rfl
  · rw [one_mul, twist_one]
  rcases hall υ with h | h
  · rw [h, mul_one, twist_one]
  rw [h, hσ, twist_one]
  apply coord_injective
  refine dual_unique ha (map_det_one τ _) ?_ (twist_formula τ hne A φ hφ _)
  have hh := dual_map τ hs (twist_formula τ hne A φ hφ x)
  have h2 : ((coord x).map τ).map τ = coord x := by
    ext i j
    change (τ * τ) (coord x i j) = _
    rw [hσ]
    rfl
  rw [h2] at hh
  exact dual_reverse ht hh

include hσ hne hall ha ht hs hφ in
theorem unitary_form :
    ∃ (G : GroupScheme (Spec (CommRingCat.of ℝ))) (_ : IsConnectedReductive G)
      (e : overClosure G ≅ V), ∀ x : rationalPoints (overClosure G),
      coord (rationalPoints.map e.hom (rationalConjugate ℝ K G σ x)) * A *
        ((coord (rationalPoints.map e.hom x)).map σ)ᵀ = A := by
  have : FiniteDimensional ℝ K := finiteDimensional_closure
  obtain ⟨G, hG, e, he⟩ := real_form (model_reductive K) (twist φ)
    (action_law σ hσ hne hall A ha ht hs φ hφ)
  refine ⟨G, hG, e, fun x => ?_⟩
  exact (congrArg (fun y => coord y * A * ((coord (rationalPoints.map e.hom x)).map σ)ᵀ)
    (he σ x)).trans (twist_formula σ hne A φ hφ _)

include ht hφ ha in
theorem duality_twice (x : rationalPoints V) :
    rationalPoints.map φ.hom (rationalPoints.map φ.hom x) = x := by
  apply coord_injective
  exact dual_unique ha (coord_det _) (hφ _) (dual_reverse ht (hφ x))

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))}

include hall ha hs hφ in
theorem rational_duality (hG : IsConnectedReductive G) (e : overClosure G ≅ V)
    (he : ∀ x, coord (rationalPoints.map e.hom (rationalConjugate ℝ K G σ x)) * A *
      ((coord (rationalPoints.map e.hom x)).map σ)ᵀ = A) :
    ∃ θ : G ≅ G, (GroupScheme.baseChange (toAlgebraicClosure ℝ)).mapIso θ ≪≫ e =
      e ≪≫ φ := by
  let d := (e ≪≫ φ) ≪≫ e.symm
  have hd (x : rationalPoints (overClosure G)) :
      rationalPoints.map e.hom (rationalPoints.mapEquiv d x) =
        rationalPoints.map φ.hom (rationalPoints.map e.hom x) := by
    change rationalPoints.map e.hom (rationalPoints.map d.hom x) = _
    rw [← map_composite, show d ≪≫ e = e ≪≫ φ by simp [d], map_composite]
  have hc (x : rationalPoints (overClosure G)) :
      coord (rationalPoints.map e.hom (rationalConjugate ℝ K G σ x)) =
        (coord (rationalPoints.map φ.hom (rationalPoints.map e.hom x))).map σ :=
    dual_unique ha (map_det_one σ _) (he x) (dual_map σ hs (hφ _))
  obtain ⟨θ, hθ⟩ := descend_twist hG d (by
    intro τ x
    rcases hall τ with h | h
    · rw [h, rationalConjugate_one, rationalConjugate_one]
    rw [h]
    apply (rationalPoints.mapEquiv e).injective
    apply coord_injective
    change coord (rationalPoints.map e.hom _) = coord (rationalPoints.map e.hom _)
    rw [hd, hc, hd]
    refine dual_unique ha (coord_det _) ?_ (hφ _)
    rw [hc]
    exact dual_map σ hs (hφ _))
  exact ⟨θ, by rw [← hθ]; simp [d]⟩

end Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization
