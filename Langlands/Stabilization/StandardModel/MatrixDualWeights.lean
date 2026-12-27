import Langlands.Stabilization.StandardModel.MatrixDualTangent
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.GroupScheme.Rational.ClassFunctionsTorusDensity
import Langlands.GroupScheme.Torus.WeightDecomposition
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.DFinsupp

/-! # Detecting the adjoint weight equation on a complex torus chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Classical
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.StandardModel.MatrixDual
open Endoscopy.Parameter

theorem detect {V I Z : Type} [AddCommGroup V] [Module ℂ V]
    (U : I → Submodule ℂ V) (hd : DirectSum.IsInternal U) (A : Z → Module.End ℂ V)
    (φ : I → Z → ℂ) (hi : Function.Injective φ)
    (hw : ∀ i, ∀ v ∈ U i, ∀ z, A z v = φ i z • v)
    (i : I) (v : V) (hv : ∀ z, A z v = φ i z • v) : v ∈ U i := by
  let _ := hd.chooseDecomposition
  let u (j : I) : V := DirectSum.decompose U v j
  let s := (DirectSum.decompose U v).support
  have hu (j) : u j ∈ U j := (DirectSum.decompose U v j).property
  have he : ∑ j ∈ s, u j = v := DirectSum.sum_support_decompose U v
  rw [← he]
  apply Submodule.sum_mem
  intro j hj
  by_cases h : i = j
  · exact h.symm ▸ hu j
  obtain ⟨z,hz⟩ := Function.ne_iff.mp (hi.ne h)
  let f (k) := (φ i z - φ k z) • u k
  have hf : ∑ k ∈ s, f k = 0 := by
    calc
      _ = ∑ k ∈ s, (φ i z • u k - A z (u k)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hw k _ (hu k),← sub_smul]
      _ = 0 := by rw [Finset.sum_sub_distrib,← Finset.smul_sum,← map_sum,he,hv,sub_self]
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero U).mp
    hd.submodule_iSupIndep s f (fun k _ => (U k).smul_mem _ (hu k)) hf j hj
  rw [(smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hz)]
  exact (U i).zero_mem

theorem separate {d : ℕ} : Function.Injective (torusCharacter (d := d)) := by
  intro a b he
  funext j
  let z (k : Fin d) : ℂˣ := if k = j then Units.mk0 (2 : ℝ) (by norm_num) else 1
  have e (v : Fin d → ℤ) : torusCharacter v z = ((2 : ℝ) ^ v j : ℝ) := by
    unfold torusCharacter
    rw [Finset.prod_eq_single j]
    · simp [z,Complex.ofReal_zpow]
    · intro k _ hk
      simp [z,hk]
    · simp
  have hj := congrFun he z
  rw [e,e,Complex.ofReal_inj] at hj
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) hj

local notation "CBase" => Spec (CommRingCat.of ℂ)
variable {n : ℕ} {G : GroupScheme CBase} {S : CommGroupScheme CBase}
  (i : S.toGrp ⟶ G) (ρ : MatrixRepresentation G (Fin n))

theorem value (χ : characterLattice S) (s : rationalPoints S.toGrp) :
    Lie.characterValue χ (rationalPointEquiv ℂ S.X s) =
      rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm χ) s := by
  rw [rationalCharacterEval_eq_affineUnitsEquiv]
  rfl

variable [IsAffineHom G.X.hom]

abbrev act (s : rationalPoints S.toGrp) :=
  adjoint G ℂ (rationalPointEquiv ℂ S.X s ≫ i.hom.hom)

theorem eigen {χ : characterLattice S} {x : Additive (lieKernel G ℂ)}
    (hx : x ∈ weightSpace i χ) (s : rationalPoints S.toGrp) : act i s x =
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm χ) s : ℂ) • x := by
  have h := mem_weightSpace.mp hx (CommRingCat.of ℂ) (rationalPointEquiv ℂ S.X s)
  rw [TorusConjugation.lieKernelMapLinear_ofId_self] at h
  rw [← value]
  exact h

theorem act_matrix (s : rationalPoints S.toGrp) (x : Additive (lieKernel G ℂ)) :
    ρ.kernelDifferential ℂ (act i s x) * (ρ.rationalMatrix (rationalPoints.map i s)).val =
      (ρ.rationalMatrix (rationalPoints.map i s)).val * ρ.kernelDifferential ℂ x := by
  let g : Lie.AffinePoints G ℂ := rationalPointEquiv ℂ S.X s ≫ i.hom.hom
  have h : ρ.rationalMatrix (rationalPoints.map i s) = ρ.affineMatrix (CommAlgCat.of ℂ ℂ) g := by
    rw [Langlands.Plancherel.rationalMatrix_eq_affineMatrix]
    exact congrArg _ (rationalPointEquiv_natural ℂ i.hom.hom s)
  change ρ.tangentMatrix ℂ (lieKernelConjugation G g x.toMul) * _ = _
  rw [ρ.tangentMatrix_conjugation ℂ g x.toMul,h,mul_assoc]
  let y := ρ.affineMatrix (CommAlgCat.of ℂ ℂ) g
  rw [show y⁻¹.val * y.val = 1 from y.inv_val,mul_one]
  rfl

theorem weights [Mono ρ.hom.hom] [LocallyOfFiniteType G.X.hom]
    {T : Subgroup (ComplexGL n)} (c : TorusChart T) (hS : IsSplitTorus S.toGrp)
    (e : (Fin c.rank → ℂˣ) ≃* rationalPoints S.toGrp)
    (X : (Fin c.rank → ℤ) ≃ₗ[ℤ] characterLattice S)
    (he : ∀ z, ρ.rationalMatrix (rationalPoints.map i (e z)) = (c.coord z).val)
    (hX : ∀ α z, (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
      (X α)) (e z) : ℂ) = torusCharacter α z)
    (α : Fin c.rank → ℤ) (Y : Additive (lieKernel G ℂ)) :
    Y ∈ weightSpace i (X α) ↔
      ∀ z, (c.coord z).val.val * ρ.kernelDifferential ℂ Y =
        torusCharacter α z • (ρ.kernelDifferential ℂ Y * (c.coord z).val.val) := by
  have hact (z) := act_matrix i ρ (e z) Y
  simp only [he] at hact
  constructor
  · intro hY z
    rw [← hact, eigen i hY, hX, map_smul, smul_mul_assoc]
  · intro hY
    refine detect (weightSpace i) (isInternal_weightSpace_of_isSplitTorus ℂ G S hS i)
      (fun z => act i (e z)) (fun χ => torusCharacter (X.symm χ))
      (separate.comp X.symm.injective) ?_ (X α) Y ?_
    · intro χ v hv z
      rw [eigen i hv, ← hX, X.apply_symm_apply]
    · intro z
      rw [X.symm_apply_apply]
      apply injective ρ
      apply (c.coord z).val.isUnit.mul_right_cancel
      rw [hact, hY, map_smul, smul_mul_assoc]

end Langlands.Stabilization.StandardModel.MatrixDual
