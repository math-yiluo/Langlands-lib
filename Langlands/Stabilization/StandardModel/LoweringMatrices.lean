import Langlands.Stabilization.StandardModel.MatrixTangentLie
import Mathlib.Algebra.Lie.Nilpotent

/-! # Matrices lowering a finite filtration -/

noncomputable section
open scoped Classical Matrix
namespace Langlands.Stabilization.StandardModel.LoweringMatrices

open Endoscopy.Parameter TangentExp MatrixTangentLie

abbrev V (n : ℕ) := Fin n → ℂ

structure Flag (n : ℕ) where
  E : ℕ → Submodule ℂ (V n)
  start : E 0 = ⊤
  step : ∀ i, E (i+1) ≤ E i
  stop : ∃ k, E k = ⊥

variable {n : ℕ} (F : Flag n) {X Y : Mat n} {G : Subgroup (ComplexGL n)}

def lower : Submodule ℂ (Mat n) where
  carrier := {X | ∀ i, ∀ v ∈ F.E i, X *ᵥ v ∈ F.E (i+1)}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy i v hv
    rw [Matrix.add_mulVec]
    exact (F.E _).add_mem (hx i v hv) (hy i v hv)
  smul_mem' := by
    intro a X hx i v hv
    rw [Matrix.smul_mulVec]
    exact (F.E _).smul_mem a (hx i v hv)

theorem mul_mem (hx : X ∈ lower F) (hy : Y ∈ lower F) : X * Y ∈ lower F := by
  intro i v hv
  rw [← Matrix.mulVec_mulVec]
  exact hx i _ (F.step i (hy i v hv))

def invariant (G : Subgroup (ComplexGL n)) : Submodule ℂ (Mat n) where
  carrier := {X | ∀ a ∈ G, adj a X ∈ lower F}
  zero_mem' := by simp [adj]
  add_mem' := by
    intro X Y hx hy a ha
    simpa only [adj,mul_add,add_mul] using (lower F).add_mem (hx a ha) (hy a ha)
  smul_mem' := by
    intro c X hx a ha
    simpa only [adj,mul_smul_comm,smul_mul_assoc] using (lower F).smul_mem c (hx a ha)

theorem invariant_mul (hx : X ∈ invariant F G) (hy : Y ∈ invariant F G) :
    X * Y ∈ invariant F G := by
  intro a ha
  rw [adj_product]
  exact mul_mem F (hx a ha) (hy a ha)

theorem invariant_adj (hx : X ∈ invariant F G) {a : ComplexGL n} (ha : a ∈ G) :
    adj a X ∈ invariant F G := by
  intro b hb
  rw [← adj_mul]
  exact hx _ (G.mul_mem hb ha)

theorem nilpotent_mul (hx : X ∈ invariant F G) {a : ComplexGL n} (ha : a ∈ G) :
    IsNilpotent (a.val * X) := by
  let P (k : ℕ) := (a⁻¹ ^ k).val * (a.val * X) ^ k
  have hs (k : ℕ) : P (k+1) = adj (a⁻¹ ^ k) X * P k := by
    unfold P adj
    rw [pow_succ, Units.val_mul, pow_succ' (a.val * X)]
    simp only [mul_assoc, ← mul_assoc a⁻¹.val a.val, Units.inv_mul, one_mul,
      ← mul_assoc (a⁻¹ ^ k)⁻¹.val (a⁻¹ ^ k).val]
  have hm (k : ℕ) (v : V n) : P k *ᵥ v ∈ F.E k := by
    induction k with
    | zero => rw [F.start]; trivial
    | succ k ih =>
      rw [hs, ← Matrix.mulVec_mulVec]
      exact hx _ (G.pow_mem (G.inv_mem ha) k) k _ ih
  obtain ⟨k,hk⟩ := F.stop
  have he : P k = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv := hm k v
    rw [hk] at hv
    rw [map_zero, LinearMap.zero_apply, Matrix.toLin'_apply]
    simpa using hv
  refine ⟨k,?_⟩
  have h := congrArg (fun M => (a⁻¹ ^ k)⁻¹.val * M) he
  simpa only [P, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] using h

theorem nilpotent (hx : X ∈ invariant F G) : IsNilpotent X := by
  simpa using nilpotent_mul F hx G.one_mem

section
open LieModule

variable (L : Type*) [LieRing L] [LieAlgebra ℂ L] [LieRingModule L (V n)]
    [LieModule ℂ L (V n)] [LieModule.IsNilpotent L (V n)]

def series : Flag n where
  E i := (lowerCentralSeries ℂ L (V n) i).toSubmodule
  start := by simp
  step i := antitone_lowerCentralSeries ℂ L (V n) (Nat.le_succ i)
  stop := by
    obtain ⟨k,hk⟩ := LieModule.IsNilpotent.nilpotent ℂ L (V n)
    exact ⟨k,by rw [hk]; rfl⟩

theorem lower_series (x : L) (h : ∀ v : V n, X *ᵥ v = ⁅x,v⁆) :
    X ∈ lower (series (n := n) L) := by
  intro k v hv
  change X *ᵥ v ∈ lowerCentralSeries ℂ L (V n) (k+1)
  rw [h, lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hv

end
end Langlands.Stabilization.StandardModel.LoweringMatrices
