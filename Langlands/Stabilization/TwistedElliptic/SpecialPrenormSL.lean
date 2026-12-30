import Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealDescent
import Langlands.GroupScheme.SpecialLinearContragredient
import Langlands.GroupScheme.Reductive.SpecialLinear
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Matrix coordinates and automorphisms of the geometric group -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization

open GroupScheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev model (K : Type) [Field K] := SpecialLinear.groupScheme (Fin 4) (CommRingCat.of K)

theorem model_reductive (K : Type) [Field K] : IsConnectedReductive (model K) :=
  SpecialLinear.isConnectedReductive K (Fin 4) 0

local notation "C" => CommRingCat.of K
local notation "M" => Matrix (Fin 4) (Fin 4) K
local notation "T₀" => Over.mk (𝟙 (Spec C))

/-- Matrix entries in the ground field obtained by evaluating global sections. -/
def coord : rationalPoints (model K) →* M where
  toFun x := (SpecialLinear.pointsEquiv (Fin 4) C T₀ x).val.map (Scheme.ΓSpecIso C).hom
  map_one' := by
    rw [map_one]
    exact (Scheme.ΓSpecIso C).hom.hom.mapMatrix.map_one
  map_mul' x y := by
    rw [map_mul]
    exact (Scheme.ΓSpecIso C).hom.hom.mapMatrix.map_mul _ _

theorem coord_det (x : rationalPoints (model K)) : (coord x).det = 1 :=
  (Matrix.SpecialLinearGroup.map (Scheme.ΓSpecIso C).hom.hom
    (SpecialLinear.pointsEquiv (Fin 4) C T₀ x)).property

theorem coord_injective : Function.Injective (coord (K := K)) := by
  intro x y h
  apply (SpecialLinear.pointsEquiv (Fin 4) C T₀).injective
  ext i j
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso C).hom).1
  exact congrFun (congrFun h i) j

theorem coord_surjective (X : M) (hx : X.det = 1) :
    ∃ x : rationalPoints (model K), coord x = X := by
  let g := Matrix.SpecialLinearGroup.map (Scheme.ΓSpecIso C).inv.hom
    (⟨X, hx⟩ : Matrix.SpecialLinearGroup (Fin 4) K)
  obtain ⟨x, he⟩ := (SpecialLinear.pointsEquiv (Fin 4) C T₀).surjective g
  refine ⟨x, ?_⟩
  ext i j
  change (Scheme.ΓSpecIso C).hom (SpecialLinear.pointsEquiv (Fin 4) C T₀ x i j) = _
  rw [he]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso C).inv_hom_id (X i j)

theorem coord_baseChange (σ : K ≃ₐ[k] K) (x : rationalPoints (model K)) :
    coord (act σ (SpecialLinear.baseChangeModelIso (Fin 4) (galoisBaseMap k K σ)) x) =
      (coord x).map σ := by
  ext i j
  let a := galoisBaseMap k K σ
  let y := baseChangeSectionHom a (model K) x
  have hy : (baseChangePointsEquiv a (model K) T₀ y).left = a ≫ x.left := by
    rw [baseChangePointsEquiv_left, baseChangeSectionHom_fst]
  change (Scheme.ΓSpecIso C).hom (SpecialLinear.pointsEquiv (Fin 4) C T₀
    (y ≫ (SpecialLinear.baseChangeModelIso (Fin 4) a).hom.hom.hom) i j) = _
  rw [SpecialLinear.pointsEquiv_baseChangeModelIso_hom,
    SpecialLinear.pointsEquiv_apply_apply, hy, Scheme.Hom.comp_appTop]
  change ((a.appTop ≫ (Scheme.ΓSpecIso C).hom).hom) _ = _
  unfold a galoisBaseMap
  rw [Scheme.ΓSpecIso_naturality]
  change σ ((Scheme.ΓSpecIso C).hom (x.left.appTop _)) =
    σ ((Scheme.ΓSpecIso C).hom (SpecialLinear.pointsEquiv (Fin 4) C T₀ x i j))
  rw [SpecialLinear.pointsEquiv_apply_apply]

theorem coord_dual (x : rationalPoints (model K)) :
    coord (rationalPoints.map (SpecialLinear.contragredientIso (Fin 4) C).hom x) =
      (coord x⁻¹)ᵀ := by
  change (SpecialLinear.pointsEquiv (Fin 4) C T₀
    (x ≫ (SpecialLinear.contragredientIso (Fin 4) C).hom.hom.hom)).val.map (Scheme.ΓSpecIso C).hom =
      ((SpecialLinear.pointsEquiv (Fin 4) C T₀ x⁻¹).val.map (Scheme.ΓSpecIso C).hom)ᵀ
  rw [map_inv]
  exact congrArg (fun X => Matrix.map X (Scheme.ΓSpecIso C).hom)
    (SpecialLinear.pointsEquiv_contragredientIso (Fin 4) C T₀ x)

theorem map_composite {U V W : GroupScheme (Spec C)} (e : U ≅ V) (f : V ≅ W)
    (x : rationalPoints U) :
    rationalPoints.map (e ≪≫ f).hom x = rationalPoints.map f.hom (rationalPoints.map e.hom x) := by
  simp only [Iso.trans_hom, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

theorem exists_conj [IsAlgClosed K] (A : M) (hA : A.det ≠ 0) :
    ∃ e : model K ≅ model K, ∀ x, coord (rationalPoints.map e.hom x) * A = A * coord x := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq A.det⁻¹ (show 0 < 4 by decide)
  have ha' : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at ha
    exact inv_ne_zero hA ha.symm
  obtain ⟨g, hg⟩ := coord_surjective (a • A) (by
    rw [det_smul, Fintype.card_fin, ha, inv_mul_cancel₀ hA])
  refine ⟨(model K).innerIso g, fun x => ?_⟩
  apply smul_right_injective _ ha'
  dsimp only
  rw [← mul_smul_comm, ← smul_mul_assoc, ← hg, ← map_mul, ← map_mul,
    rationalPoints_map_innerIso]
  change coord (g * x * g⁻¹ * g) = coord (g * x)
  rw [inv_mul_cancel_right]

/-- A duality associated with a nonsingular bilinear form on four coordinates. -/
theorem exists_duality [IsAlgClosed K] (A : M) (hA : A.det ≠ 0) :
    ∃ e : model K ≅ model K, ∀ x, coord (rationalPoints.map e.hom x) * A * (coord x)ᵀ = A := by
  obtain ⟨f, hf⟩ := exists_conj A hA
  refine ⟨SpecialLinear.contragredientIso (Fin 4) C ≪≫ f, fun x => ?_⟩
  rw [map_composite, hf, coord_dual, mul_assoc, ← transpose_mul, ← map_mul,
    mul_inv_cancel, map_one, transpose_one, mul_one]

end Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization
