import Langlands.Stabilization.StandardModel.LoweringMatrices
import Langlands.Stabilization.StandardModel.NeutralAlgebraic
import Langlands.Stabilization.StandardModel.CentralQuotientReduction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Reductivity excludes tangent vectors lowering a flag in every conjugate -/

noncomputable section
open scoped Classical Matrix.Norms.Operator Topology
namespace Langlands.Stabilization.StandardModel.LoweringMatrices

open Endoscopy.Parameter Coefficient TangentExp MatrixTangentLie MvPolynomial NormedSpace
open SigmaRecursion CentralQuotientReduction

variable {n : ℕ} (F : Flag n) {X : Mat n} {G : Subgroup (ComplexGL n)}

private theorem positive (hx : X ∈ invariant F G) (k : ℕ) : X ^ (k+1) ∈ invariant F G := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact invariant_mul F ih hx

private theorem inverse {g : ComplexGL n} (h : g.val - 1 ∈ invariant F G) :
    g⁻¹.val - 1 ∈ invariant F G := by
  have hy : 1 - g.val ∈ invariant F G := by simpa using (invariant F G).neg_mem h
  obtain ⟨k,hk⟩ := nilpotent F hy
  have hs := geom_sum_mul_neg (1-g.val) k
  rw [sub_sub_cancel, hk, sub_zero] at hs
  have he : ∑ i ∈ Finset.range k, (1-g.val)^i = g⁻¹.val := by
    conv_rhs => rw [← one_mul g⁻¹.val, ← hs, mul_assoc, Units.mul_inv, mul_one]
  rw [show g⁻¹.val - 1 = (∑ i ∈ Finset.range k, (1-g.val)^i) * (1-g.val)
    from by rw [he,mul_sub,mul_one,Units.inv_mul], Finset.sum_mul]
  exact (invariant F G).sum_mem fun i _ => by rw [← pow_succ]; exact positive F hy i

def group (G : Subgroup (ComplexGL n)) : Subgroup (ComplexGL n) where
  carrier := {g | g ∈ G ∧ g.val - 1 ∈ invariant F G}
  one_mem' := ⟨G.one_mem, by simp⟩
  mul_mem' := by
    rintro g h ⟨hg,eg⟩ ⟨hh,eh⟩
    refine ⟨G.mul_mem hg hh,?_⟩
    rw [Units.val_mul, show g.val*h.val - 1 = (g.val-1)*(h.val-1) + (g.val-1) + (h.val-1)
      from by simp only [sub_mul, mul_sub, one_mul, mul_one]; abel]
    exact (invariant F G).add_mem ((invariant F G).add_mem (invariant_mul F eg eh) eg) eh
  inv_mem' := fun h => ⟨G.inv_mem h.1, inverse F h.2⟩

theorem normal (g : ComplexGL n) (hg : g ∈ G) (u : ComplexGL n) (hu : u ∈ group F G) :
    g*u*g⁻¹ ∈ group F G := by
  refine ⟨G.mul_mem (G.mul_mem hg hu.1) (G.inv_mem hg),?_⟩
  simpa only [adj,mul_sub,sub_mul,mul_one,Units.mul_inv,Units.val_mul]
    using invariant_adj F hu.2 hg

private theorem linear (l : Module.Dual ℂ (Mat n)) :
    ∃ p : Pol n, ∀ g : ComplexGL n, eval (vec g.val) p = l (g.val - 1) := by
  refine ⟨(∑ i, ∑ j, X (i,j) * C (l (Matrix.single i j 1))) - C (l 1),fun g => ?_⟩
  simp only [map_sub, map_sum, map_mul, eval_X, eval_C, vec]
  congr 1
  conv_rhs => rw [Matrix.matrix_eq_sum_single g.val, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem algebraic (ha : Algebraic G) : Algebraic (group F G) := by
  intro x hx
  refine ⟨ha x (fun p hp => hx p fun g hg => hp g hg.1),?_⟩
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  obtain ⟨p,hp⟩ := linear l
  rw [← hp x]
  apply hx
  intro y hy
  rw [show (fun ij : Fin n × Fin n => y.val ij.1 ij.2) = vec y.val from rfl,hp]
  exact ((invariant F G).mem_dualAnnihilator l).mp hl _ hy.2

theorem exp_sub (hx : X ∈ invariant F G) : exp X - 1 ∈ invariant F G := by
  have h := (hasSum_nat_add_iff' 1).mpr (exp_series_hasSum_exp' (𝕂 := ℂ) X)
  simp only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul] at h
  apply (invariant F G).closed_of_finiteDimensional.mem_of_tendsto h
  exact Filter.Eventually.of_forall fun s => (invariant F G).sum_mem fun k _ =>
    (invariant F G).smul_mem _ (positive F hx k)

theorem normal_neutral {H : Subgroup (ComplexGL n)} {g : ComplexGL n}
    (h : ∀ u ∈ H, g*u*g⁻¹ ∈ H) {x : ComplexGL n} (hx : x ∈ neutral H) :
    g*x*g⁻¹ ∈ neutral H := by
  let f (a : H) : H := ⟨_,h a.val a.property⟩
  have hf : Continuous f :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have h1 : f 1 = 1 := Subtype.ext (by simp [f])
  obtain ⟨a,ha,rfl⟩ := hx
  have hm : f a ∈ connectedComponent (f 1) := hf.mapsTo_connectedComponent 1 ha
  rw [h1] at hm
  exact ⟨f a,hm,rfl⟩

theorem in_neutral (ha : Algebraic G) (hx : Tangent G X) (t : ℂ) : curve X t ∈ neutral G := by
  let f (z : ℂ) : G := ⟨_,curve_mem ha hx z⟩
  have hf : Continuous f := (curve_continuous X).subtype_mk _
  have h0 : f 0 = 1 := Subtype.ext (curve_zero X)
  have hm : f t ∈ connectedComponent (f 0) := hf.mapsTo_connectedComponent 0
    (show t ∈ connectedComponent (0 : ℂ) by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  rw [h0] at hm
  exact ⟨f t,hm,rfl⟩

theorem zero (hr : Reductive G) (hx : Tangent G X) (hl : X ∈ invariant F G) : X = 0 := by
  have ha := algebraic F hr.1
  have he : neutral (group F G) = ⊥ := by
    refine hr.2 _ (fun _ h => (neutral_le_self _ h).1) ha.neutral (neutral_idem _)
      (fun g hg _ hu => normal_neutral (normal F g hg) hu) ?_
    exact fun _ hu => nilpotent F (neutral_le_self _ hu).2
  have ht : Tangent (group F G) X := by
    apply (tangent_iff ha).mpr
    exact fun t => ⟨curve_mem hr.1 hx t, exp_sub F ((invariant F G).smul_mem t hl)⟩
  have hc (t : ℂ) : curve X t = 1 := by
    have h := in_neutral ha ht t
    rwa [he, Subgroup.mem_bot] at h
  have hd := curve_deriv X
  simp_rw [hc] at hd
  exact hd.unique (hasDerivAt_const _ _)

end Langlands.Stabilization.StandardModel.LoweringMatrices
