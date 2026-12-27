import Langlands.Stabilization.StandardModel.MatrixTangent
import Langlands.Stabilization.Elliptic.DualModel.Tangent
import Langlands.Stabilization.Elliptic.DualModel.Zariski

/-! # Matrix tangent equations over the dual numbers -/
noncomputable section
open scoped Matrix
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GeneralLinear MvPolynomial

namespace Langlands.Stabilization.StandardModel.MatrixDual
open Elliptic.DualModelConstruction Endoscopy.Parameter

variable {n : ℕ} {H : Subgroup (ComplexGL n)}

abbrev entries {A : Type} [CommRing A] (y : GL (Fin n) A) (ij : Fin n × Fin n) :=
  y.val ij.1 ij.2

theorem map_generic {A : Type} [CommRing A] [Algebra ℂ A] (y : GL (Fin n) A) :
    (aeval (R := ℂ) (entries y)).mapMatrix genericEntries = y.val := by
  ext i j
  simp [genericEntries,entries]

theorem map_det {A : Type} [CommRing A] [Algebra ℂ A] (y : GL (Fin n) A) :
    aeval (entries y) genericDet = y.val.det := by
  rw [genericDet,AlgHom.map_det,map_generic]

theorem clear_coordinate (c : Coordinate (Fin n)) :
    ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ {A : Type} [CommRing A] [Algebra ℂ A] (y : GL (Fin n) A),
        aeval (entries y) p = y.val.det * values y c := by
  cases c with
  | entry i j =>
    refine ⟨genericDet * X (i,j),fun y => ?_⟩
    rw [map_mul,map_det,aeval_X]
    rfl
  | inverseEntry i j =>
    refine ⟨genericEntries.adjugate i j,fun y => ?_⟩
    have h : y.val.adjugate = y.val.det • y⁻¹.val := by
      calc
        _ = y.val.adjugate * y.val * y⁻¹.val := by rw [mul_assoc,show y.val * y⁻¹.val = 1 from
          y.val_inv,mul_one]
        _ = _ := by rw [Matrix.adjugate_mul,smul_mul_assoc,one_mul]
    have he := AlgHom.map_adjugate (aeval (R := ℂ) (entries y)) genericEntries
    rw [map_generic,h] at he
    exact congrFun (congrFun he i) j

/-- A single entry polynomial works over every complex algebra after clearing determinants. -/
theorem clear (q : MvPolynomial (Coordinate (Fin n)) ℂ) :
    ∃ (p : MvPolynomial (Fin n × Fin n) ℂ) (k : ℕ),
      ∀ {A : Type} [CommRing A] [Algebra ℂ A] (y : GL (Fin n) A),
        aeval (entries y) p = y.val.det ^ k * aeval (values y) q := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨C a,0,fun _ => by rw [pow_zero,one_mul,aeval_C,aeval_C]⟩
  | add p q hp hq =>
    obtain ⟨p',k,h⟩ := hp
    obtain ⟨q',l,h'⟩ := hq
    refine ⟨genericDet^l * p' + genericDet^k * q',k+l,fun y => ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,map_det,h,h',map_add,pow_add]
    ring
  | mul_X p c hp =>
    obtain ⟨p',k,h⟩ := hp
    obtain ⟨q,hq⟩ := clear_coordinate c
    refine ⟨p'*q,k+1,fun y => ?_⟩
    rw [map_mul,h,hq,map_mul,aeval_X,pow_succ]
    ring

abbrev unit (Y : Matrix (Fin n) (Fin n) ℂ) :=
  Langlands.GroupScheme.GeneralLinear.DualNumber.matrixUnit Y

theorem eval_unit (Y : Matrix (Fin n) (Fin n) ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    aeval (entries (unit Y)) p =
      Polynomial.aeval (DualNumber.eps : DualNumber ℂ) (aeval (Tangent.line Y) p) := by
  rw [← AlgHom.comp_apply,MvPolynomial.comp_aeval]
  congr 2
  funext ij
  simp [entries,unit,Langlands.GroupScheme.GeneralLinear.DualNumber.matrixUnit,
    Tangent.line, Matrix.one_apply, apply_ite,TrivSqZeroExt.algebraMap_eq_inl]
  exact (TrivSqZeroExt.inl_mul_eq_smul _ _).symm

theorem eval_unit_zero {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Tangent H Y)
    (p : MvPolynomial (Fin n × Fin n) ℂ) (hp : ∀ x ∈ H, eval (entries x) p = 0) :
    aeval (entries (unit Y)) p = 0 := by
  rw [eval_unit]
  apply TrivSqZeroExt.ext
  · change (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (Polynomial.aeval (DualNumber.eps : DualNumber ℂ))
      (aeval (Tangent.line Y) p) = 0
    rw [fstHom_comp_aeval_eps, Polynomial.coe_aeval_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero,
      Tangent.constant]
    exact hp 1 H.one_mem
  · rw [snd_aeval_eps]
    exact hY p hp

open Langlands.GroupScheme

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} (ρ : MatrixRepresentation G (Fin n))

theorem lift [IsClosedImmersion ρ.hom.hom.left] (hρ : ρ.rationalMatrix.range = H)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Tangent H Y) :
    unit Y ∈ (ρ.affineMatrix (CommAlgCat.of ℂ (DualNumber ℂ))).range := by
  rw [MatrixRepresentation.mem_affineMatrix_range_iff_zeroLocus]
  intro q hq
  obtain ⟨p,k,h⟩ := clear q
  have hp (x) (hx : x ∈ H) : eval (entries x) p = 0 := by
    rw [← hρ] at hx
    obtain ⟨y,rfl⟩ := hx
    have hy : ρ.rationalMatrix y ∈ (ρ.affineMatrix (CommAlgCat.of ℂ ℂ)).range :=
      ⟨_,(Langlands.Plancherel.rationalMatrix_eq_affineMatrix ρ y).symm⟩
    have hz := (MatrixRepresentation.mem_affineMatrix_range_iff_zeroLocus ρ ℂ _).mp hy q hq
    exact (h _).trans (by rw [hz,mul_zero])
  have hz := eval_unit_zero hY p hp
  rw [h] at hz
  apply ((Matrix.isUnit_det_of_invertible (unit Y).val).pow k).mul_left_cancel
  exact hz.trans (mul_zero _).symm

theorem lift_kernel [IsClosedImmersion ρ.hom.hom.left] [Mono ρ.hom.hom]
    [IsAffineHom G.X.hom] (hρ : ρ.rationalMatrix.range = H)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Tangent H Y) :
    Y ∈ Set.range (ρ.kernelDifferential ℂ) := by
  obtain ⟨x,hx⟩ := lift ρ hρ hY
  have he : x ≫ ρ.hom.hom = GeneralLinear.DualNumber.pointUnit Y := by
    apply (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of ℂ)
      (CommAlgCat.of ℂ (DualNumber ℂ))).injective
    rw [GeneralLinear.DualNumber.pointUnit_matrix]
    exact hx
  have hk : x ∈ lieKernel G ℂ := by
    apply mem_lieKernel_of_comp ρ
    rw [he]
    exact GeneralLinear.DualNumber.pointReduction_pointUnit Y
  refine ⟨Additive.ofMul ⟨x,hk⟩,?_⟩
  change ρ.tangentMatrix ℂ ⟨x,hk⟩ = Y
  apply (GeneralLinear.DualNumber.pointKernelEquiv (R := CommRingCat.of ℂ)).injective
  rw [MatrixRepresentation.pointKernelEquiv_tangentMatrix]
  exact Subtype.ext he

end Langlands.Stabilization.StandardModel.MatrixDual
