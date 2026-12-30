import Langlands.TraceFormula.Ordinary.OutsideKernelFinite
import Langlands.TraceFormula.Local.ConstantTerm.IwasawaProof
import Langlands.Analysis.OperatorTraceOrthogonalCompression

/-! # The compact picture of continuous scalar inducing sections -/

noncomputable section

open MeasureTheory Set Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported Pointwise InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
open Local.ConstantTerm

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] (I : IwasawaChart G M) (w : C(M, ℂ))

/-- Continuous sections on the group with the given scalar covariance. -/
def sections : Submodule ℂ C(G, ℂ) where
  carrier := {φ | Covariant I w φ}
  zero_mem' := by intro m u g; simp
  add_mem' := by
    intro φ ψ hφ hψ m u g
    simp only [ContinuousMap.add_apply, hφ m u g, hψ m u g, mul_add]
  smul_mem' := by
    intro c φ hφ m u g
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hφ m u g, mul_left_comm]

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  (dk : Measure I.K) [IsFiniteMeasure dk]

/-- Restriction to the compact subgroup, as an `L²` class. -/
def restrictSection : C(G, ℂ) →ₗ[ℂ] Lp ℂ 2 dk where
  toFun φ := ContinuousMap.toLp 2 dk ℂ (φ.comp ⟨Subtype.val, continuous_subtype_val⟩)
  map_add' φ ψ := map_add (ContinuousMap.toLp 2 dk ℂ)
    (φ.comp ⟨Subtype.val, continuous_subtype_val⟩) (ψ.comp ⟨Subtype.val, continuous_subtype_val⟩)
  map_smul' c φ := map_smul (ContinuousMap.toLp 2 dk ℂ) c
    (φ.comp ⟨Subtype.val, continuous_subtype_val⟩)

/-- The closure of the restrictions of continuous covariant sections. -/
def picture : Submodule ℂ (Lp ℂ 2 dk) :=
  ((sections I w).map (restrictSection I dk)).topologicalClosure

instance picture_complete : CompleteSpace (picture I w dk) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] in
theorem mem_picture (φ : C(G, ℂ)) (h : Covariant I w φ) :
    restrictSection I dk φ ∈ picture I w dk :=
  Submodule.le_topologicalClosure _ ⟨φ, h, rfl⟩

variable [LocallyCompactSpace G] [IsTopologicalGroup M] [LocallyCompactSpace M]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (f : C_c(G, ℂ)) (dm : Measure M) (du : Measure I.U)
  [dm.IsHaarMeasure] [du.IsHaarMeasure]

/-- Extend a column of the inducing kernel from `K` to `G`. -/
def columnSection (l : I.K) : C(G, ℂ) where
  toFun g := ∫ q : M × I.U, w q.1 * f (g⁻¹ * (I.i q.1 * q.2.val) * l.val) ∂dm.prod du
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro g
    obtain ⟨s, hs, hg⟩ := exists_compact_mem_nhds g
    have hk := I.levi.isCompact_preimage ((hs.mul f.hasCompactSupport).mul I.compact)
    refine (continuousOn_integral_of_compact_support (μ := dm.prod du)
      (f := fun a (q : M × I.U) => w q.1 * f (a⁻¹ * (I.i q.1 * q.2.val) * l.val))
      hk ?_ ?_).continuousAt hg
    · apply Continuous.continuousOn
      fun_prop
    intro a q ha hq
    apply mul_eq_zero_of_right
    by_contra hn
    apply hq
    change I.i q.1 * q.2.val ∈ s * tsupport f * (I.K : Set G)
    rw [show I.i q.1 * q.2.val = a * (a⁻¹ * (I.i q.1 * q.2.val) * l.val) * l.val⁻¹ by group]
    exact mul_mem_mul (mul_mem_mul ha (subset_tsupport f hn)) (I.K.inv_mem l.property)

variable (hw : ∀ m n, w (m * n) = w m * w n)

omit [T2Space G] [T2Space M] in
include hw in
theorem column_covariant (l : I.K) : Covariant I w (columnSection I w f dm du l) := by
  let dp := (dm.prod du).map I.leviHomeomorph
  have : dp.IsMulLeftInvariant := I.isMulLeftInvariant_levi dm du
  let F := fun (g : G) (p : I.P) => w (I.leviHomeomorph.symm p).1 * f (g⁻¹ * p.val * l.val)
  have he (g : G) : columnSection I w f dm du l g = ∫ p, F g p ∂dp := by
    change _ = ∫ p, F g p ∂(dm.prod du).map I.leviHomeomorph.toMeasurableEquiv
    rw [integral_map_equiv]
    apply integral_congr_ae
    filter_upwards with q
    change _ = F g (I.leviHomeomorph q)
    simp only [F, Homeomorph.symm_apply_apply, IwasawaChart.leviHomeomorph_apply]
  intro m u g
  rw [he, he, ← integral_mul_left_eq_self (μ := dp) _ (I.leviHomeomorph (m, u)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  obtain ⟨q, rfl⟩ := I.leviHomeomorph.surjective p
  unfold F
  rw [I.leviHomeomorph_mul, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    ← I.leviHomeomorph_mul, Subgroup.coe_mul, IwasawaChart.leviHomeomorph_apply,
    mul_inv_rev, mul_assoc g⁻¹, inv_mul_cancel_left, hw, mul_assoc]

include hw in
theorem operator_mem (v : Lp ℂ 2 dk) : operator I f dm du dk w v ∈ picture I w dk := by
  let j := ContinuousMap.toLp (E := ℂ) 2 dk ℂ
  let W := (picture I w dk).comap j.toLinearMap
  have hc : IsClosed (W : Set C(I.K, ℂ)) :=
    (Submodule.isClosed_topologicalClosure _).preimage j.continuous
  exact profile_mem dk (kernel I f dm du w).toContinuousMap W hc
    (fun l => mem_picture I w dk _ (column_covariant I w f dm du hw l)) v

/-- The inducing kernel compressed to the Hilbert space of sections. -/
def sectionOperator : picture I w dk →L[ℂ] picture I w dk :=
  orthogonalCompression (picture I w dk) (operator I f dm du dk w)

include hw in
theorem sectionOperator_apply (v : picture I w dk) :
    (sectionOperator I w dk f dm du v : Lp ℂ 2 dk) = operator I f dm du dk w v :=
  subtype_orthogonalCompression_apply _ _ (fun v => operator_mem I w dk f dm du hw v) v

include hw in
theorem sectionOperator_section (dg : Measure G) [dg.IsMulLeftInvariant]
    (hi : I.IsIwasawaMeasure dg dm (du.prod dk)) (φ : C(G, ℂ)) (hφ : Covariant I w φ) :
    ((sectionOperator I w dk f dm du
      ⟨restrictSection I dk φ, mem_picture I w dk φ hφ⟩).val : I.K → ℂ) =ᵐ[dk]
        fun k => ∫ g, f g * φ (k.val * g) ∂dg := by
  rw [sectionOperator_apply I w dk f dm du hw]
  exact operator_section I f dm du dk dg hi w φ hφ _
    (ContinuousMap.coeFn_toLp (p := 2) (μ := dk) (𝕜 := ℂ)
      (φ.comp ⟨Subtype.val, continuous_subtype_val⟩))

private theorem compression_of_range {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Submodule ℂ H) [CompleteSpace S]
    (A : H →L[ℂ] H) (ht : IsTraceClass A) (ha : ∀ v, A v ∈ S) :
    IsTraceClass (orthogonalCompression S A) ∧
      operatorTrace (orthogonalCompression S A) = operatorTrace A := by
  obtain ⟨h, _, e⟩ := operatorTrace_orthogonalCompression_add S _ ht
  have hz : orthogonalCompression Sᗮ A = 0 := by
    ext v : 1
    change Sᗮ.orthogonalProjectionOnto (A v.val) = 0
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact ha v
  rw [hz, operatorTrace_zero, add_zero] at e
  exact ⟨h, e.symm⟩

include hw in
theorem sectionOperator_trace (ht : IsTraceClass (operator I f dm du dk w)) :
    IsTraceClass (sectionOperator I w dk f dm du) ∧
      operatorTrace (sectionOperator I w dk f dm du) = operatorTrace (operator I f dm du dk w) :=
  compression_of_range (picture I w dk) _ ht (operator_mem I w dk f dm du hw)

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
