import Langlands.TraceFormula.TwistedDiscrete.TraceStatement
import Langlands.Analysis.TraceClassFiniteRankApproximation
import Langlands.Analysis.CompressionSubspace
import Langlands.Representation.Unitary.CommutingFixedVector
import Langlands.Representation.Unitary.IntegratedOperator
import Mathlib.MeasureTheory.Group.Integral

/-! # Trace estimates for selected discrete classes and restriction to fixed vectors -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

universe uG uH

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

/-- The part of `D` satisfying all finite linear relations among the left translates of `f`.
For example, left invariance under `k` forces every such vector to be fixed by `ρ k`. -/
def translateSpace (D : Submodule ℂ H) (f : G → ℂ) : Submodule ℂ H where
  carrier := {x | x ∈ D ∧ ∀ (n : ℕ) (c : Fin n → ℂ) (k : Fin n → G),
    (∀ y, ∑ i, c i * f ((k i)⁻¹ * y) = 0) → ∑ i, c i • ρ (k i) x = 0}
  add_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, h'⟩
    refine ⟨D.add_mem hx hy, fun n c k hck => ?_⟩
    simp only [map_add, smul_add, Finset.sum_add_distrib, h n c k hck, h' n c k hck, add_zero]
  zero_mem' := ⟨D.zero_mem, by simp⟩
  smul_mem' := by
    rintro a x ⟨hx, h⟩
    refine ⟨D.smul_mem a hx, fun n c k hck => ?_⟩
    simp only [map_smul, smul_comm (c _) a, ← Finset.smul_sum, h n c k hck, smul_zero]

variable [MeasurableSpace G]

/-- A scalar approximation and dimension bound. No operator norm or trace occurs here. -/
def HasTranslateEstimate (μ : Measure G) (D : Submodule ℂ H) (f : G → ℂ) : Prop :=
  ∃ (a : ℕ → G → ℂ) (d : ℕ) (B C : ℝ), 0 ≤ B ∧ 0 ≤ C ∧
    (∀ n, Integrable (a n) μ) ∧
    (∀ n, FiniteDimensional ℂ (translateSpace ρ D (a n))) ∧
    (∀ n, (Module.finrank ℂ (translateSpace ρ D (a n)) : ℝ) ≤ B * ((n : ℝ) + 1) ^ d) ∧
    ∀ n, (∫ y, ‖f y - a n y‖ ∂μ) ≤ C / ((n : ℝ) + 1) ^ (d + 2)

theorem hasTranslateEstimate_of_finite (μ : Measure G) (D : Submodule ℂ H)
    (f : G → ℂ) (hf : Integrable f μ) (hd : FiniteDimensional ℂ (translateSpace ρ D f)) :
    HasTranslateEstimate ρ μ D f := by
  exact ⟨fun _ => f, 0, Module.finrank ℂ (translateSpace ρ D f), 0,
    by positivity, le_rfl, fun _ => hf, fun _ => hd, by simp, by simp⟩

variable [CompleteSpace H] (μ : Measure G)
  (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ)

/-- The integrated operator in the bounded realization of `ρ`. -/
abbrev action (f : G → ℂ) (hf : Integrable f μ) : H →L[ℂ] H :=
  integratedIsometricAction μ (boundedAction ρ hρ) hρ hm f hf

theorem action_bicommutant (f : G → ℂ) (hf : Integrable f μ) :
    IsInBicommutant ρ (action ρ hρ μ hm f hf) := by
  intro Y hY
  apply ContinuousLinearMap.ext
  intro x
  change (∫ g, f g • ρ g (Y x) ∂μ) = Y (∫ g, f g • ρ g x ∂μ)
  have hint : Integrable (fun g => f g • ρ g x) μ :=
    isometricActionIntegrand_integrable μ (boundedAction ρ hρ) hρ hm f hf x
  rw [← Y.integral_comp_comm hint]
  simp only [map_smul, hY]

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Left translation of the test acts on the output of the integrated operator. -/
theorem action_translate (f : G → ℂ) (hf : Integrable f μ) (k : G) (x : H) :
    ρ k (action ρ hρ μ hm f hf x) = ∫ y, f (k⁻¹ * y) • ρ y x ∂μ := by
  have hint : Integrable (fun g => f g • ρ g x) μ :=
    isometricActionIntegrand_integrable μ (boundedAction ρ hρ) hρ hm f hf x
  change boundedAction ρ hρ k (∫ y, f y • ρ y x ∂μ) = _
  rw [← (boundedAction ρ hρ k).integral_comp_comm hint,
    ← integral_mul_left_eq_self (fun y => f (k⁻¹ * y) • ρ y x) k]
  simp only [map_smul, boundedAction_apply, inv_mul_cancel_left, map_mul, Module.End.mul_apply]

theorem action_leftFixed (f : G → ℂ) (hf : Integrable f μ) (k : G)
    (hk : ∀ y, f (k * y) = f y) (x : H) :
    ρ k (action ρ hρ μ hm f hf x) = action ρ hρ μ hm f hf x := by
  rw [action_translate]
  have h (y : G) : f (k⁻¹ * y) = f y := by simpa using (hk (k⁻¹ * y)).symm
  simp only [h]
  rfl

theorem action_relations (f : G → ℂ) (hf : Integrable f μ) (x : H)
    (n : ℕ) (c : Fin n → ℂ) (k : Fin n → G)
    (hck : ∀ y, ∑ i, c i * f ((k i)⁻¹ * y) = 0) :
    ∑ i, c i • ρ (k i) (action ρ hρ μ hm f hf x) = 0 := by
  have hi (i : Fin n) : Integrable (fun y => c i • (f ((k i)⁻¹ * y) • ρ y x)) μ :=
    (isometricActionIntegrand_integrable μ (boundedAction ρ hρ) hρ hm
      _ (hf.comp_mul_left (k i)⁻¹) x).smul (c i)
  simp only [action_translate, ← integral_smul]
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp only [smul_smul, ← Finset.sum_smul, hck, zero_smul, integral_zero]

variable (D : Submodule ℂ H) [CompleteSpace D] (hD : ∀ g, ∀ x ∈ D, ρ g x ∈ D)
  (U : H ≃ₗᵢ[ℂ] H)

local notation "U'" => U.toContinuousLinearEquiv.toContinuousLinearMap

/-- The actual twisted compression. -/
abbrev compressed (f : G → ℂ) (hf : Integrable f μ) : D →L[ℂ] D :=
  summandCompression D (action ρ hρ μ hm f hf ∘L U')

include hD in
theorem compressed_mem (f : G → ℂ) (hf : Integrable f μ) (x : D) :
    (compressed ρ hρ μ hm D U f hf x : H) ∈ translateSpace ρ D f := by
  refine ⟨(compressed ρ hρ μ hm D U f hf x).property, fun n c k hck => ?_⟩
  change ∑ i, c i • ρ (k i) (D.starProjection (action ρ hρ μ hm f hf (U x))) = 0
  simp only [← starProjection_map_comm ρ hρ hD, ← map_smul D.starProjection, ← map_sum,
    action_relations ρ hρ μ hm f hf (U x) n c k hck, map_zero]

include hD in
theorem compressed_rank (f : G → ℂ) (hf : Integrable f μ)
    (hd : FiniteDimensional ℂ (translateSpace ρ D f)) :
    FiniteDimensional ℂ (compressed ρ hρ μ hm D U f hf).toLinearMap.range ∧
    Module.finrank ℂ (compressed ρ hρ μ hm D U f hf).toLinearMap.range ≤
      Module.finrank ℂ (translateSpace ρ D f) := by
  let W := (compressed ρ hρ μ hm D U f hf).toLinearMap.range
  have hW : ∀ y : W, ((y : D) : H) ∈ translateSpace ρ D f := by
    rintro ⟨y, x, rfl⟩
    exact compressed_mem ρ hρ μ hm D hD U f hf x
  let i : W →ₗ[ℂ] translateSpace ρ D f :=
    (D.subtype.comp W.subtype).codRestrict _ hW
  have hi : Function.Injective i := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : translateSpace ρ D f => (z : H)) e
  exact ⟨FiniteDimensional.of_injective i hi, LinearMap.finrank_le_finrank_of_injective hi⟩

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
theorem compressed_error (f a : G → ℂ) (hf : Integrable f μ) (ha : Integrable a μ) :
    ‖compressed ρ hρ μ hm D U f hf - compressed ρ hρ μ hm D U a ha‖ ≤
      ∫ g, ‖f g - a g‖ ∂μ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro x
  have h : action ρ hρ μ hm f hf (U x) - action ρ hρ μ hm a ha (U x) =
      action ρ hρ μ hm (f - a) (hf.sub ha) (U x) := by
    have hi (b : G → ℂ) (hb : Integrable b μ) : Integrable (fun g => b g • ρ g (U x)) μ :=
      isometricActionIntegrand_integrable μ (boundedAction ρ hρ) hρ hm b hb (U x)
    change (∫ g, f g • ρ g (U x) ∂μ) - (∫ g, a g • ρ g (U x) ∂μ) =
      ∫ g, (f g - a g) • ρ g (U x) ∂μ
    rw [← integral_sub (hi f hf) (hi a ha)]
    simp only [sub_smul]
  change ‖D.orthogonalProjectionOnto (action ρ hρ μ hm f hf (U x)) -
    D.orthogonalProjectionOnto (action ρ hρ μ hm a ha (U x))‖ ≤ _
  rw [← map_sub, h]
  apply (D.norm_orthogonalProjectionOnto_apply_le _).trans
  have hb := integratedIsometricActionLinear_bound μ (boundedAction ρ hρ) hρ hm
    (f - a) (hf.sub ha) (U x)
  rw [U.norm_map] at hb
  exact hb

include hD in
/-- Polynomial dimension growth and sufficiently fast scalar `L¹` approximation suffice
for trace class on `D`, even when the twist does not stabilize `D`. -/
theorem traceClass (f : G → ℂ) (hf : Integrable f μ) (he : HasTranslateEstimate ρ μ D f) :
    IsTraceClass (compressed ρ hρ μ hm D U f hf) := by
  obtain ⟨a, d, B, C, hB, hC, ha, hd, hb, hc⟩ := he
  refine traceClassFiniteRankApproximation D _
    (fun n => compressed ρ hρ μ hm D U (a n) (ha n)) d B C hB hC
    (fun n => (compressed_rank ρ hρ μ hm D hD U _ (ha n) (hd n)).1) (fun n => ?_)
    (fun n => (compressed_error ρ hρ μ hm D U f _ hf (ha n)).trans (hc n))
  exact (Nat.cast_le.mpr (compressed_rank ρ hρ μ hm D hD U _ (ha n) (hd n)).2).trans (hb n)

/-- Trace on the closed subspace of `K`-fixed vectors of `D`, viewed in the ambient space. -/
def fixedTrace (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (D : Submodule ℂ H) [CompleteSpace D]
    (K : Subgroup G) (T : H →L[ℂ] H) : ℂ :=
  haveI : CompleteSpace (fixedIn ρ D (K : Set G)) :=
    (isClosed_fixedIn ρ (inner_map_map_of_norm hρ)
      (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace D)).isClosed (K : Set G)).completeSpace_coe
  operatorTrace (summandCompression (fixedIn ρ D (K : Set G)) T)

include hD in
/-- On left-invariant tests the output, even after projection to `D`, is `K`-fixed.
Consequently the trace on all of `D` equals the trace on the fixed vectors. -/
theorem fixedTrace_eq (K : Subgroup G) (f : G → ℂ) (hf : Integrable f μ)
    (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) (ht : IsTraceClass (compressed ρ hρ μ hm D U f hf)) :
    fixedTrace ρ hρ D K (action ρ hρ μ hm f hf ∘L U') =
      operatorTrace (compressed ρ hρ μ hm D U f hf) := by
  let P := fixedIn ρ D (K : Set G)
  have hP : P ≤ D := fun _ hx => hx.1
  have : CompleteSpace P :=
    (isClosed_fixedIn ρ (inner_map_map_of_norm hρ)
      (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace D)).isClosed (K : Set G)).completeSpace_coe
  let Q := P.comap D.subtype
  have : CompleteSpace Q :=
    ((completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace P)).isClosed.preimage
      D.subtypeL.continuous).completeSpace_coe
  have hr (x : D) : compressed ρ hρ μ hm D U f hf x ∈ Q := by
    refine ⟨(compressed ρ hρ μ hm D U f hf x).property, fun k hk => ?_⟩
    change ρ k (D.starProjection (action ρ hρ μ hm f hf (U x))) =
      D.starProjection (action ρ hρ μ hm f hf (U x))
    rw [← starProjection_map_comm ρ hρ hD, action_leftFixed ρ hρ μ hm f hf k (hK k hk)]
  have h := compression_trace_of_range Q _ ht hr
  exact (compression_traceClass_of_comap D P hP (action ρ hρ μ hm f hf ∘L U') h.1).2.trans h.2

include hD in
/-- On a twist-stable space the fixed-vector compression is a restriction. -/
theorem maps_fixed (hU : ∀ x ∈ D, U x ∈ D) (K : Subgroup G) (f : G → ℂ)
    (hf : Integrable f μ) (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) (x : H) (hx : x ∈ D) :
    action ρ hρ μ hm f hf (U x) ∈ fixedIn ρ D (K : Set G) := by
  refine ⟨?_, fun k hk => action_leftFixed ρ hρ μ hm f hf k (hK k hk) (U x)⟩
  have h := action_bicommutant ρ hρ μ hm f hf D.starProjection (starProjection_map_comm ρ hρ hD)
  have he : action ρ hρ μ hm f hf (D.starProjection (U x)) =
      D.starProjection (action ρ hρ μ hm f hf (U x)) :=
    congrArg (fun T : H →L[ℂ] H => T (U x)) h.eq
  rw [Submodule.starProjection_eq_self_iff.mpr (hU x hx)] at he
  exact Submodule.starProjection_eq_self_iff.mp he.symm

variable {ρ hρ} (S : Set (isotypicParts ρ hρ))

/-- The same closed span as in `DiscreteTermSeparation`. -/
abbrev space : Submodule ℂ H := (⨆ E : S, (E.1 : Submodule ℂ H)).topologicalClosure

omit [CompleteSpace H] [MeasurableSpace G] [MeasurableMul G] in
theorem invariant_part (E : isotypicParts ρ hρ) : ∀ g, ∀ x ∈ E.1, ρ g x ∈ E.1 := by
  obtain ⟨W, -, h⟩ := E.2
  rw [← h]
  apply topologicalClosure_sSup_invariant ρ hρ
  rintro V ⟨hV, -⟩
  exact hV.2.2.1

omit [CompleteSpace H] [MeasurableSpace G] [MeasurableMul G] in
theorem invariant : ∀ g, ∀ x ∈ space S, ρ g x ∈ space S := by
  unfold space
  rw [iSup]
  apply topologicalClosure_sSup_invariant ρ hρ
  rintro _ ⟨E, rfl⟩
  exact invariant_part E.1

/-- The analytic estimate on the selected spectrum implies trace class on the
whole span and identifies that trace with the one on the outside fixed vectors. -/
theorem trace_eq (K : Subgroup G) (f : G → ℂ) (hf : Integrable f μ)
    (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) (he : HasTranslateEstimate ρ μ (space S) f) :
    IsTraceClass (compressed ρ hρ μ hm (space S) U f hf) ∧
    fixedTrace ρ hρ (space S) K (action ρ hρ μ hm f hf ∘L U') =
      operatorTrace (compressed ρ hρ μ hm (space S) U f hf) := by
  have ht := traceClass ρ hρ μ hm (space S) (invariant S) U f hf he
  exact ⟨ht, fixedTrace_eq ρ hρ μ hm (space S) (invariant S) U K f hf hK ht⟩

/-- The sum over fixed classes, with each class evaluated on its `K`-fixed vectors.
The abstract twisted decomposition is isolated from the analytic estimate. -/
theorem hasSum_fixed (hdisc : DiscreteTwistedTraceStatement.{uG,uH})
    {θ : G ≃* G} {ω : G →* Circle} (hU : TwistCovariant ρ θ ω U)
    (K : Subgroup G) (f : G → ℂ) (hf : Integrable f μ)
    (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) (he : HasTranslateEstimate ρ μ (space S) f) :
    HasSum (fun E : {E : S // twistImage U E.1.1 = E.1.1} =>
      fixedTrace ρ hρ E.val.val.val K (action ρ hρ μ hm f hf ∘L U'))
      (operatorTrace (compressed ρ hρ μ hm (space S) U f hf)) := by
  have ht := traceClass ρ hρ μ hm (space S) (invariant S) U f hf he
  have hs := (hdisc ρ hρ θ ω U hU _ (action_bicommutant ρ hρ μ hm f hf)).2 S ht
  apply hs.congr_fun
  intro E
  let P := E.val.val.val
  have hP : P ≤ space S := (le_iSup (fun F : S => F.val.val) E.val).trans
    (Submodule.le_topologicalClosure _)
  have : CompleteSpace (P.comap (space S).subtype) :=
    ((completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace P)).isClosed.preimage
      (space S).subtypeL.continuous).completeSpace_coe
  have htP := (compression_traceClass_of_comap (space S) P hP
    (action ρ hρ μ hm f hf ∘L U') (isTraceClass_compression _ _ ht)).1
  exact fixedTrace_eq ρ hρ μ hm P (invariant_part E.val.val) U K f hf hK htP

/-- Separation for a family of normalized tests from an expansion on the fixed vectors. -/
theorem separation {ι : Type*} (K : Subgroup G) (I R : ι → ℂ) (f : ι → G → ℂ)
    (hf : ∀ i, Integrable (f i) μ) (hK : ∀ i, ∀ k ∈ K, ∀ y, f i (k * y) = f i y)
    (he : ∀ i, HasTranslateEstimate ρ μ (space S) (f i))
    (hI : ∀ i, I i = fixedTrace ρ hρ (space S) K
      (action ρ hρ μ hm (f i) (hf i) ∘L U') + R i) :
    DiscreteTermSeparation I R (fun i => action ρ hρ μ hm (f i) (hf i)) U S := by
  intro i
  obtain ⟨ht, heq⟩ := trace_eq μ hm U S K (f i) (hf i) (hK i) (he i)
  exact ⟨ht, (hI i).trans (congrArg (· + R i) heq)⟩

end Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
