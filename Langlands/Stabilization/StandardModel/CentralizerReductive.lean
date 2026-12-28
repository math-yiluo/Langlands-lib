import Langlands.Stabilization.StandardModel.UnipotentTangent
import Langlands.Stabilization.StandardModel.TorusImageProof
import Langlands.Stabilization.StandardModel.EllipticLift

/-! # Reductivity of the connected centralizer in the elliptic recursion -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CentralizerReductive

open Endoscopy.Parameter Coefficient TangentExp MatrixTangentLie SigmaRecursion SigmaReductions
  WeylQuotient

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s : ComplexGL n} {X Y : Mat n}

theorem fixed (ha : Algebraic G) (hc : neutral G = G)
    (hx : Tangent (neutral (cent G s)) X) : adj s X = X := by
  apply ExponentialQuotient.curve_inj
  funext t
  rw [adj_curve, mul_inv_eq_iff_eq_mul]
  have h := neutral_le_self _ (curve_mem (EllipticLift.algebraic_cent ha hc s).neutral hx t)
  exact (Subgroup.mem_centralizer_singleton_iff.mp h.2).symm

theorem tangent (ha : Algebraic G) (hc : neutral G = G)
    (hy : Tangent G Y) (h : adj s Y = Y) : Tangent (neutral (cent G s)) Y := by
  have he := EllipticLift.algebraic_cent ha hc s
  have ht : Tangent (cent G s) Y := by
    apply (tangent_iff he).mpr
    intro z
    refine ⟨by rw [hc]; exact curve_mem ha hy z,Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    have e := adj_curve s Y z
    rw [h, eq_mul_inv_iff_mul_eq] at e
    exact e
  exact (tangent_iff he.neutral).mpr (LoweringMatrices.in_neutral he ht)

def orbitSum (s : ComplexGL n) (Y : Mat n) (k : ℕ) :=
  ∑ i ∈ Finset.range k, adj (s^i) Y

theorem fixed_sum {k : ℕ} (hp : s ^ k = 1) (Y : Mat n) :
    adj s (orbitSum s Y k) = orbitSum s Y k := by
  let f (i : ℕ) := adj (s^i) Y
  have h : adj s (orbitSum s Y k) = ∑ i ∈ Finset.range k, f (i+1) := by
    unfold orbitSum
    rw [show ∀ u : ℕ → Mat n, adj s (∑ i ∈ Finset.range k, u i) =
        ∑ i ∈ Finset.range k, adj s (u i) from
      fun _ => by simp only [adj,Finset.mul_sum,Finset.sum_mul]]
    exact Finset.sum_congr rfl fun i _ => by rw [← adj_mul, ← pow_succ']
  rw [h]
  apply add_right_cancel (b := f 0)
  rw [← Finset.sum_range_succ' f, Finset.sum_range_succ, show f k = f 0 by simp [f,hp]]
  rfl

theorem pairing (ha : Algebraic G) (hc : neutral G = G)
    (hs : ∀ i : ℕ, ∀ y ∈ G, s^i * y * (s^i)⁻¹ ∈ G)
    {k : ℕ} (hk : (k : ℂ) ≠ 0) (hp : s ^ k = 1)
    (hx : Tangent (neutral (cent G s)) X)
    (ho : ∀ Z, Tangent (neutral (cent G s)) Z → (X * Z).trace = 0)
    (hy : Tangent G Y) : (X * Y).trace = 0 := by
  have he (i : ℕ) : adj (s^i) X = X := by
    induction i with
    | zero => rw [pow_zero,adj_one]
    | succ i ih => rw [pow_succ, adj_mul, fixed ha hc hx, ih]
  have ht (i : ℕ) : (X * adj (s^i) Y).trace = (X * Y).trace := by
    rw [Matrix.trace_mul_comm, adj_trace]
    have hi : adj (s^i)⁻¹ X = X := by
      calc
        _ = adj (s^i)⁻¹ (adj (s^i) X) := by rw [he]
        _ = X := by rw [← adj_mul, inv_mul_cancel, adj_one]
    rw [hi,Matrix.trace_mul_comm]
  have hy' : Tangent G (orbitSum s Y k) :=
    (space ha).sum_mem fun i _ => adj_mem ha (hs i) hy
  have h := ho _ (tangent ha hc hy' (fixed_sum hp Y))
  simp only [orbitSum,Finset.mul_sum,Matrix.trace_sum,ht,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hk

theorem normalizing (hr : Reductive G) (hc : neutral G = G)
    (hs : ∀ i : ℕ, ∀ y ∈ G, s^i * y * (s^i)⁻¹ ∈ G)
    {k : ℕ} (hk : (k : ℂ) ≠ 0) (hp : s ^ k = 1) : Reductive (neutral (cent G s)) := by
  have ha := (EllipticLift.algebraic_cent hr.1 hc s).neutral
  refine ⟨ha,?_⟩
  intro U hU hu _ hn un
  apply UnipotentTangent.eq_bot hu un
  intro X hx
  have hx' : Tangent (neutral (cent G s)) X := fun p h => hx p fun y hy => h y (hU hy)
  have hxG : Tangent G X := fun p h => hx' p fun y hy =>
    h y (neutral_le_self _ (neutral_le_self _ hy).1)
  refine TraceRadical.trivial hr ⟨hxG,fun Y hy => ?_⟩ (UnipotentTangent.nilpotent hu un hx)
  exact pairing hr.1 hc hs hk hp hx' (UnipotentTangent.orthogonal hu ha un hn hx) hy

theorem reductive (hr : Reductive G) (hc : neutral G = G) (hs : s ∈ G)
    {k : ℕ} (hk : (k : ℂ) ≠ 0) (hp : s ^ k = 1) : Reductive (neutral (cent G s)) :=
  normalizing hr hc (fun i _ hy =>
    G.mul_mem (G.mul_mem (G.pow_mem hs i) hy) (G.inv_mem (G.pow_mem hs i))) hk hp

theorem centralizers (he : EnumerationInput) : CentralizerReductivity := by
  intro n A ha s hs
  obtain ⟨k,hk,hp⟩ := EllipticLift.finite_order he ha.1.1 ha.2.1 s hs.1.2
  exact reductive ha.1 ha.2.1 s.property hk hp

theorem reduce (ht : SigmaUnionReduction.TorusConjugacy) (he : EnumerationInput)
    (t : TorusComparisonStatement) (r : CentralQuotientRealizations) (C : Choices)
    (hd : SigmaConnected.Disconnected (value C)) : SigmaStatement :=
  TorusImageProof.reduce ht he t r (centralizers he) C hd

end Langlands.Stabilization.StandardModel.CentralizerReductive
