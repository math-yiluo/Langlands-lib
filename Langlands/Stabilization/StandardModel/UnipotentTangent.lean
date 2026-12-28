import Langlands.Stabilization.StandardModel.TraceRadical
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Tangents detect algebraic unipotent groups -/

noncomputable section
open scoped Classical Matrix.Norms.Operator Topology
namespace Langlands.Stabilization.StandardModel.UnipotentTangent

open Endoscopy.Parameter TangentExp LoweringMatrices ExponentialPolynomials
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {X : Mat n}

def Unipotent (G : Subgroup (ComplexGL n)) : Prop :=
  ∀ g ∈ G, IsNilpotent (g.val - 1)

theorem uniform (h : IsNilpotent X) : X ^ Module.finrank ℂ (V n) = 0 := by
  apply Matrix.toLin'.injective
  rw [map_zero, Matrix.toLin'_pow, ← @Polynomial.aeval_X_pow ℂ,
    ← (TraceRadical.end_nilpotent h).charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]

theorem nilpotent (ha : Algebraic G) (hu : Unipotent G) (hx : Tangent G X) :
    IsNilpotent X := by
  let S := {Y : Mat n | Y ^ Module.finrank ℂ (V n) = 0}
  have hs : IsClosed S := isClosed_eq (continuous_id.pow _) continuous_const
  refine ⟨Module.finrank ℂ (V n),hs.mem_of_tendsto (curve_deriv X).tendsto_slope_zero ?_⟩
  apply Filter.Eventually.of_forall
  intro z
  rw [zero_add,curve_zero,Units.val_one]
  exact uniform ((hu _ (curve_mem ha hx z)).smul z⁻¹)

theorem covered {x : ComplexGL n} (hx : IsNilpotent (x.val-1)) :
    MatrixInterpolation.Covered ⊥ x := by
  intro a ha
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have h : Module.End.HasEigenvalue (x.val-1).toLin' (a-1) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_,hv.2⟩
    rw [Module.End.mem_eigenspace_iff,map_sub,LinearMap.sub_apply,hv.apply_eq_smul,
      Matrix.toLin'_one,LinearMap.id_apply,sub_smul,one_smul]
  have he := h.isNilpotent_of_isNilpotent (TraceRadical.end_nilpotent hx)
  exact ⟨1,(sub_eq_zero.mp he.eq_zero).symm⟩

private theorem diff {Γ : Subgroup ℂˣ} (L : Logarithms Γ)
    {f : ℂ → ℂ} (hf : f ∈ space L) : Differentiable ℂ f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,p⟩,rfl⟩ := hf
    exact (Complex.differentiable_exp.comp (differentiable_id.mul (differentiable_const (L.log a)))).mul
      p.differentiable
  | zero => exact differentiable_const _
  | add _ _ _ _ h h' => exact h.add h'
  | smul _ _ _ h => exact (differentiable_const _).smul h

private theorem diff_matrix {Γ : Subgroup ℂˣ} (L : Logarithms Γ)
    {M : ℂ → Mat n} (h : MatrixInterpolation.Entries L M) : Differentiable ℂ M := by
  have he : M = fun z => ∑ i, ∑ j, M z i j • (Matrix.single i j (1 : ℂ) : Mat n) := by
    funext z
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    (diff L (h i j)).smul (differentiable_const _)

theorem eq_bot (ha : Algebraic G) (hu : Unipotent G) (hz : ∀ X, Tangent G X → X = 0) :
    G = ⊥ := by
  apply bot_unique
  intro x hx
  let L : Logarithms ⊥ :=
    ⟨fun _ => 0,fun _ _ => (add_zero _).symm,fun a => by
      have he : a.val = 1 := a.property
      rw [he,Units.val_one,Complex.exp_zero]⟩
  obtain ⟨f,_,h0,h1,hf⟩ := MatrixInterpolation.interpolating_curve L ha hx
    (covered (hu _ hx)) (covered (hu _ (G.inv_mem hx)))
  let M (z : ℂ) := (f z).val.val
  have hd : Differentiable ℂ M := diff_matrix L hf
  have he (z : ℂ) : deriv M z = 0 := by
    let g (t : ℂ) := f (z+t) * (f z)⁻¹
    have h : HasDerivAt (fun t : ℂ => M (z+t)) (deriv M z) 0 := by
      simpa using! (hd z).hasDerivAt.scomp_of_eq (0 : ℂ)
        ((hasDerivAt_id' (0 : ℂ)).const_add z) (by simp)
    have ht := tangent_of_deriv (f := g) (by simp [g]) (h.mul_const (f z).val⁻¹.val)
    have e := congrArg (fun A => A * (f z).val.val) (hz _ ht)
    simpa only [mul_assoc, Units.inv_mul, mul_one, zero_mul] using e
  have h := is_const_of_deriv_eq_zero hd he 1 0
  rw [Subgroup.mem_bot,← h1,← show (f 0).val = 1 from by simp [h0]]
  exact Units.ext h

theorem orthogonal {H : Subgroup (ComplexGL n)}
    (ha : Algebraic G) (hh : Algebraic H) (hu : Unipotent G)
    (hn : ∀ a ∈ H, ∀ g ∈ G, a*g*a⁻¹ ∈ G) (hx : Tangent G X)
    (Y : Mat n) (hy : Tangent H Y) : (X * Y).trace = 0 := by
  let L := MatrixTangentLie.lie ha
  let _ : LieModule.IsNilpotent L (V n) :=
    (LieModule.isNilpotent_iff_forall' (R := ℂ)).mpr fun x =>
      TraceRadical.end_nilpotent (nilpotent ha hu x.property)
  have hi : X ∈ invariant (series (n := n) L) H := by
    intro a h
    exact lower_series L ⟨_,MatrixTangentLie.adj_mem ha (hn a h) hx⟩ (fun _ => rfl)
  have ht (t : ℂ) : ((curve Y t).val * X).trace = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent
      (nilpotent_mul _ hi (curve_mem hh hy t))).eq_zero
  let T := (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap
  have hd : HasDerivAt (fun t => ((curve Y t).val * X).trace) (Y * X).trace 0 :=
    T.hasFDerivAt.comp_hasDerivAt _ ((curve_deriv Y).mul_const X)
  simp_rw [ht] at hd
  rw [Matrix.trace_mul_comm]
  exact hd.unique (hasDerivAt_const _ _)

end Langlands.Stabilization.StandardModel.UnipotentTangent
