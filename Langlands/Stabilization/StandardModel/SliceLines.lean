import Langlands.Stabilization.StandardModel.MatrixRootLine
import Langlands.Stabilization.StandardModel.SliceSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Multiplicity one for joint labels on a regular slice -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceSpectrum

open Endoscopy.Parameter Coefficient SigmaRecursion CentralQuotientReduction
  MatrixTangentLie TangentExp
open WeylDisplacement (point)
open RootParity (Points chi)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s : ComplexGL n}

def conjugation (g : ComplexGL n) : Module.End ℂ (Mat n) where
  toFun := adj g
  map_add' X Y := by simp only [adj,Matrix.mul_add,Matrix.add_mul]
  map_smul' a X := adj_smul g a X

def joint (ha : Algebraic G) (B : BasedTorus A) (s : ComplexGL n) (p : Label B) :
    Submodule ℂ (Mat n) :=
  MatrixRootLine.weight ha.neutral B.chart p.1 ⊓ (conjugation s⁻¹).eigenspace p.2

theorem mem_joint (ha : Algebraic G) (B : BasedTorus A) (s : ComplexGL n) (p : Label B) (X) :
    X ∈ joint ha B s p ↔ X ∈ MatrixRootLine.weight ha.neutral B.chart p.1 ∧
      adj s⁻¹ X = p.2 • X := by
  rw [joint,Submodule.mem_inf,Module.End.mem_eigenspace_iff]
  rfl

theorem occurs_iff (ha : Algebraic G) (B : BasedTorus A) (s : ComplexGL n) (p : Label B) :
    occurs G B s p ↔ p.1 ≠ 0 ∧ joint ha B s p ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨h,X,hx,ht,hw,he⟩
    exact ⟨h,X,(mem_joint ha B s p X).mpr ⟨⟨ht,hw⟩,he⟩,hx⟩
  · rintro ⟨h,X,hm,hx⟩
    obtain ⟨⟨ht,hw⟩,he⟩ := (mem_joint ha B s p X).mp hm
    exact ⟨h,X,hx,ht,hw,he⟩

theorem joint_eq (ha : Algebraic G) (B : BasedTorus A) (s) (z) (a) :
    joint ha B s (a,chi a z) =
      MatrixRootLine.weight (ComponentCentralizer.algebraic ha (s*point B z)).neutral B.chart a := by
  ext X
  rw [mem_joint,MatrixRootLine.mem,MatrixRootLine.mem]
  have h1 : neutral (cent G (s*point B z)) ≤ neutral G := (neutral_le_self _).trans inf_le_left
  have he := (ComponentCentralizer.cent_neutral G (s*point B z)).symm
  constructor
  · rintro ⟨⟨ht,hw⟩,hx⟩
    refine ⟨?_,hw⟩
    rw [he]
    apply CentralizerReductive.tangent ha.neutral (neutral_idem G) ht
    have h : adj (point B z) X = adj s⁻¹ X := (WeylRestriction.adj_weight B hw z).trans hx.symm
    rw [adj_mul,h,← adj_mul,mul_inv_cancel,adj_one]
  · rintro ⟨ht,hw⟩
    refine ⟨⟨fun p hp => ht p (fun x h => hp x (h1 h)),hw⟩,?_⟩
    rw [he] at ht
    have h := congrArg (adj s⁻¹) (CentralizerReductive.fixed ha.neutral (neutral_idem G) ht).symm
    rw [← adj_mul,inv_mul_cancel_left] at h
    exact h.trans (WeylRestriction.adj_weight B hw z)

theorem torsion_solution {d : ℕ} {a : Fin d → ℤ} (ha : a ≠ 0)
    {l : ℂ} (hl : l ≠ 0) {k : ℕ} (hk : 0 < k) (hp : l^k = 1) :
    ∃ z : Points d, IsOfFinOrder z ∧ chi a z = l := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  obtain ⟨u,hu⟩ := TorusLattice.zpow_surjective hi (Units.mk0 l hl)
  let z := Function.update (1 : Points d) i u
  have h : u^(a i * (k : ℤ)) = 1 := by
    rw [zpow_mul,hu,zpow_natCast]
    exact Units.ext (by simpa using hp)
  refine ⟨z,isOfFinOrder_iff_zpow_eq_one.mpr ⟨_,mul_ne_zero hi
    (Int.natCast_ne_zero_iff_pos.mpr hk),?_⟩,?_⟩
  · funext j
    by_cases he : j = i
    · simpa [z,he] using h
    · simp [z,Function.update_of_ne he]
  · change torusCharacter a z = l
    unfold torusCharacter
    rw [Finset.prod_eq_single i]
    · simpa [z] using congrArg Units.val hu
    · intro j _ hj
      simp [z,Function.update_of_ne hj]
    · simp

theorem joint_line (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (B : BasedTorus A) (hB : B.T = P.T)
    {p : Label B} (h : occurs G B s p) :
    occurs G B s (-p.1,p.2⁻¹) ∧ Module.finrank ℂ (joint hr.1 B s p) = 1 := by
  obtain ⟨a,l⟩ := p
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  obtain ⟨z,hz,e⟩ := torsion_solution h.1 h.ne hk (h.pow hp)
  change chi a z = l at e
  subst l
  have ha : point B z ∈ P.T := hB.le (B.chart.coord z).property
  have ht : s*point B z ∈ TorsionCoset.coset s P.T := ⟨_,ha,rfl⟩
  have hg : s*point B z ∈ G := G.mul_mem hs (neutral_le_self _ (neutral_le_self _ (P.le ha)).1)
  have hc : Commute s (point B z) :=
    (Subgroup.mem_centralizer_singleton_iff.mp (neutral_le_self _ (P.le ha)).2).symm
  have htf : IsOfFinOrder (s*point B z) := by
    obtain ⟨j,hj,hz'⟩ := hz.exists_pow_eq_one
    exact hc.isOfFinOrder_mul hf (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨j,hj,by rw [← map_pow,hz',map_one]⟩)
  have hr' := TorusCentralizer.neutral_reductive (SliceNormalizer.red hr hg htf)
  have hl := hB.le.trans (SliceNormalizer.inside P ht)
  have hmax : ∀ U, B.T ≤ U → U ≤ neutral (cent G (s*point B z)) →
      Nonempty (TorusChart U) → U = B.T := fun U hu hU hu' =>
    (SliceNormalizer.maximal P ht U (hB.ge.trans hu) hU hu').trans hB.symm
  obtain ⟨hneg,hline⟩ := MatrixRootLine.line hm hw hr' (neutral_idem _) B.chart hl hmax
    ((weight hr.1 B s z a).mpr h)
  refine ⟨?_,by rw [joint_eq]; exact hline⟩
  simpa only [RootParity.neg] using (weight hr.1 B s z (-a)).mp hneg

end Langlands.Stabilization.StandardModel.SliceSpectrum
