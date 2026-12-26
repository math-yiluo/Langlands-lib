import Langlands.Stabilization.StandardModel.TorusComparison
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Fixed points of an integral torus endomorphism -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TorusLattice

variable {d : ℕ}

def evaluate (z : Fin d → ℂˣ) : (Fin d → ℤ) →+ Additive ℂˣ where
  toFun a := Additive.ofMul (∏ i, z i ^ a i)
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
    rfl

theorem evaluate_val (z : Fin d → ℂˣ) (a : Fin d → ℤ) :
    ((evaluate z a).toMul : ℂ) = torusCharacter a z := by
  simp [evaluate, torusCharacter]

theorem evaluate_single (z : Fin d → ℂˣ) (i : Fin d) :
    evaluate z (Pi.single i 1) = Additive.ofMul (z i) := by
  simp [evaluate, Pi.single_apply]

theorem evaluate_injective : Function.Injective (evaluate (d := d)) := by
  intro z z' h
  funext i
  apply Additive.ofMul.injective
  rw [← evaluate_single, ← evaluate_single, h]

theorem evaluate_surjective : Function.Surjective (evaluate (d := d)) := by
  intro f
  refine ⟨fun i => (f (Pi.single i 1)).toMul, ?_⟩
  apply AddMonoidHom.ext
  intro a
  have ha : ∑ i, a i • (Pi.single i 1 : Fin d → ℤ) = a := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [← ha, map_sum]
  conv_rhs => rw [← ha, map_sum]
  simp only [map_zsmul, evaluate_single]
  rfl

theorem evaluate_mul (z y : Fin d → ℂˣ) (a : Fin d → ℤ) :
    evaluate (z * y) a = evaluate z a + evaluate y a := by
  simp only [evaluate, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.mul_apply, mul_zpow,
    Finset.prod_mul_distrib]
  rfl

def Kernel (M : Matrix (Fin d) (Fin d) ℤ) :=
  {z : Fin d → ℂˣ // ∀ a, evaluate z (M.mulVec a) = 0}

private def factor (M : Matrix (Fin d) (Fin d) ℤ) :
    Kernel M ≃ (((Fin d → ℤ) ⧸ (LinearMap.range (Matrix.toLin' M)).toAddSubgroup) →+
      Additive ℂˣ) := by
  let N := LinearMap.range (Matrix.toLin' M)
  let f (z : Kernel M) := QuotientAddGroup.lift N.toAddSubgroup (evaluate z.val)
    (by
      rintro _ ⟨a, rfl⟩
      exact z.property a)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro z y he
    apply Subtype.ext
    apply evaluate_injective
    apply AddMonoidHom.ext
    intro a
    exact DFunLike.congr_fun he (QuotientAddGroup.mk a)
  · intro h
    obtain ⟨z, hz⟩ := evaluate_surjective (h.comp (QuotientAddGroup.mk' N.toAddSubgroup))
    have hz' (a) : evaluate z (M.mulVec a) = 0 := by
      rw [hz, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        (QuotientAddGroup.eq_zero_iff _).mpr (show M.mulVec a ∈ N.toAddSubgroup from ⟨a,rfl⟩),
        map_zero]
    refine ⟨⟨z,hz'⟩, ?_⟩
    apply AddMonoidHom.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ a => exact DFunLike.congr_fun hz a

theorem kernel_card {M : Matrix (Fin d) (Fin d) ℤ} (h : M.det ≠ 0) :
    Nat.card (Kernel M) = M.det.natAbs := by
  let N := LinearMap.range (Matrix.toLin' M)
  let L := (Fin d → ℤ) ⧸ N.toAddSubgroup
  have hc : M.det.natAbs = Nat.card L := by
    rw [← LinearMap.det_toLin']
    exact Submodule.natAbs_det_equiv N
      (LinearEquiv.ofInjective (Matrix.toLin' M) (Matrix.mulVec_injective_of_det_ne_zero h))
  let _ : Finite L := Nat.finite_of_card_ne_zero (hc ▸ Int.natAbs_ne_zero.mpr h)
  rw [Nat.card_congr (factor M), Nat.card_congr AddMonoidHom.toMultiplicativeLeft, hc]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative L) ℂ

theorem zpow_surjective {b : ℤ} (hb : b ≠ 0) (y : ℂˣ) : ∃ x : ℂˣ, x ^ b = y := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (Int.natAbs_pos.mpr hb)
  have hn : z ≠ 0 := by
    intro he
    rw [he, zero_pow (Int.natAbs_ne_zero.mpr hb)] at hz
    exact y.ne_zero hz.symm
  let x := Units.mk0 z hn
  have hx : x ^ (b.natAbs : ℤ) = y := by
    rw [zpow_natCast]
    exact Units.ext hz
  rcases le_total 0 b with h | h
  · exact ⟨x, by simpa [abs_of_nonneg h] using hx⟩
  · exact ⟨x⁻¹, by rw [inv_zpow']; simpa [abs_of_nonpos h] using hx⟩

theorem image_full {M : Matrix (Fin d) (Fin d) ℤ} (h : M.det ≠ 0) (y : Fin d → ℂˣ) :
    ∃ z : Fin d → ℂˣ, ∀ a, evaluate z (M.mulVec a) = evaluate y a := by
  choose x hx using fun i => zpow_surjective h (y i)
  obtain ⟨z, hz⟩ := evaluate_surjective
    ((evaluate x).comp (Matrix.toLin' M.adjugate).toAddMonoidHom)
  refine ⟨z, fun a => ?_⟩
  rw [hz]
  change evaluate x (M.adjugate.mulVec (M.mulVec a)) = _
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_zsmul]
  apply Additive.toMul.injective
  rw [toMul_zsmul]
  change (∏ i, x i ^ a i) ^ M.det = ∏ i, y i ^ a i
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, mul_comm, zpow_mul, hx]

theorem singular {M : Matrix (Fin d) (Fin d) ℤ} (h : M.det = 0) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧ ∀ x : ℂˣ, ∀ a,
      evaluate (fun i => x ^ v i) (M.mulVec a) = 0 := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  refine ⟨v, hv, fun x a => ?_⟩
  have hz : dotProduct v (M.mulVec a) = 0 := by
    rw [Matrix.dotProduct_mulVec, he, zero_dotProduct]
  change Additive.ofMul (∏ i, (x ^ v i) ^ (M.mulVec a) i) = 0
  simp only [← zpow_mul, ofMul_prod, ofMul_zpow]
  exact (Finset.sum_smul (s := Finset.univ) (f := fun i => v i * M.mulVec a i)
    (x := Additive.ofMul x)).symm.trans
      ((congrArg (· • Additive.ofMul x) hz).trans (zero_smul _ _))

end Langlands.Stabilization.StandardModel.TorusLattice
