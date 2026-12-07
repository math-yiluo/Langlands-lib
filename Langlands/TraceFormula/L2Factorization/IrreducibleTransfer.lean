import Langlands.TraceFormula.L2Factorization.TraceInduction

/-!
# Transfer of an irreducible unitary subrepresentation along an intertwiner

Let `α` and `β` be unitary actions of a group `G` on Hilbert spaces `V` and `V'`, and let `W` be
a closed `α`-invariant subspace of `V` with no closed invariant subspaces other than `⊥` and `W`.

* `exists_linearIsometry_intertwining`: if a bounded intertwiner `A : V → V'` does not vanish on
  `W`, a positive multiple of its restriction to `W` is an isometric intertwiner `W → V'`
  (Schur's lemma).
* `exists_linearIsometry_intertwining_of_inner_ne_zero`: the same conclusion when some vector of
  `W` is not orthogonal to the image of a bounded intertwiner `E : V' → V`, using the adjoint
  of `E`.
* For an isometric intertwiner `U : W → V'`, its range is a closed `β`-invariant subspace with no
  closed invariant subspaces other than `⊥` and itself (`isClosed_range_linearIsometry`,
  `range_linearIsometry_invariant`, `range_linearIsometry_irreducible`), nonzero when `W` is
  (`range_linearIsometry_ne_bot`), and `U` is a unitary
  equivalence onto it intertwining the restricted actions (`linearIsometryRangeEquiv`).
* `exists_integral_traceClass_of_linearIsometryEquiv`: integrated operators of trace class with
  a given trace transfer along a unitary equivalence intertwining two families of operators.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.L2Factorization

section Intertwiner

variable {G : Type*} [Group G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
  (α : G →* (V →L[ℂ] V)) (β : G →* (V' →L[ℂ] V'))
  (hα : ∀ g x y, inner ℂ (α g x) (α g y) = inner ℂ x y)
  (hβ : ∀ g x y, inner ℂ (β g x) (β g y) = inner ℂ x y)
  (W : Submodule ℂ V) [CompleteSpace W] (hW : ∀ g, ∀ x ∈ W, α g x ∈ W)
  (hWirr : ∀ Q : Submodule ℂ V, Q ≤ W → IsClosed (Q : Set V) →
    (∀ g, ∀ x ∈ Q, α g x ∈ Q) → Q = ⊥ ∨ Q = W)

include hα hβ hWirr in
/-- **Schur's lemma for an intertwiner out of an irreducible subspace.** If a bounded intertwiner
`A : V → V'` does not vanish on the irreducible subspace `W`, then a positive multiple of its
restriction to `W` is an isometric intertwiner `W → V'`. -/
theorem exists_linearIsometry_intertwining (A : V →L[ℂ] V')
    (hA : ∀ g x, A (α g x) = β g (A x)) {w : V} (hw : w ∈ W) (hAw : A w ≠ 0) :
    ∃ U : W →ₗᵢ[ℂ] V', ∀ g (x : W), U (restrictAction α W hW g x) = β g (U x) := by
  let B : W →L[ℂ] V' := A ∘L W.subtypeL
  have hB : B ∈ Archimedean.boundedIntertwiners (restrictAction α W hW) β :=
    fun g x => hA g x
  have hBadj := Archimedean.adjoint_mem_boundedIntertwiners (restrictAction α W hW) β
    (restrictAction_inner α W hW hα) hβ ⟨B, hB⟩
  let Z : Archimedean.boundedIntertwiners (restrictAction α W hW) (restrictAction α W hW) :=
    ⟨B.adjoint ∘L B, fun g x => by
      change B.adjoint (B (restrictAction α W hW g x)) =
        restrictAction α W hW g (B.adjoint (B x))
      rw [hB g x]
      exact hBadj g (B x)⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hAw (map_zero A)
  let w₀ : W := ((‖w‖⁻¹ : ℝ) : ℂ) • ⟨w, hw⟩
  have hw₀ : ‖w₀‖ = 1 := by
    rw [norm_smul]
    change ‖((‖w‖⁻¹ : ℝ) : ℂ)‖ * ‖w‖ = 1
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)
  obtain ⟨c, hc⟩ := boundedIntertwiners_self_eq_smul α W hW hα hWirr w₀ hw₀ Z
  have key : ∀ x y : W, inner ℂ (B x) (B y) = c * inner ℂ x y := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ x (Z.val y) = _
    rw [hc, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
  set r : ℝ := ‖B w₀‖ with hr
  have hBw₀ : B w₀ = ((‖w‖⁻¹ : ℝ) : ℂ) • A w := by
    change A ((((‖w‖⁻¹ : ℝ) : ℂ) • ⟨w, hw⟩ : W) : V) = _
    rw [Submodule.coe_smul, map_smul]
  have hr0 : r ≠ 0 := by
    rw [hr, hBw₀, norm_ne_zero_iff]
    exact smul_ne_zero (by simpa using hw0) hAw
  have hnormsq : ∀ x : W, ‖B x‖ ^ 2 = ‖c‖ * ‖x‖ ^ 2 := by
    intro x
    have h := congrArg norm (key x x)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_pow,
      RCLike.norm_ofReal, RCLike.norm_ofReal, abs_norm, abs_norm] at h
    exact h
  have hnorm : ∀ x : W, ‖B x‖ = r * ‖x‖ := by
    intro x
    have hc : ‖c‖ = r ^ 2 := by
      have h := hnormsq w₀
      rw [hw₀, one_pow, mul_one] at h
      rw [hr]
      exact h.symm
    have h' : ‖B x‖ ^ 2 = (r * ‖x‖) ^ 2 := by
      rw [hnormsq, hc, mul_pow]
    exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      two_ne_zero).mp h'
  have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
  let U : W →ₗᵢ[ℂ] V' :=
    { toLinearMap := (((r⁻¹ : ℝ) : ℂ) • B).toLinearMap
      norm_map' := fun x => by
        change ‖((r⁻¹ : ℝ) : ℂ) • B x‖ = ‖x‖
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos),
          hnorm, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul] }
  refine ⟨U, fun g x => ?_⟩
  change ((r⁻¹ : ℝ) : ℂ) • B (restrictAction α W hW g x) = β g (((r⁻¹ : ℝ) : ℂ) • B x)
  rw [hB g x, map_smul]

include hα hβ hWirr in
/-- If some vector of the irreducible subspace `W` is not orthogonal to the image of a bounded
intertwiner `E : V' → V`, there is an isometric intertwiner `W → V'`. -/
theorem exists_linearIsometry_intertwining_of_inner_ne_zero (E : V' →L[ℂ] V)
    (hE : ∀ g φ, E (β g φ) = α g (E φ)) {w : V} (hw : w ∈ W) {φ : V'}
    (hφ : inner ℂ (E φ) w ≠ 0) :
    ∃ U : W →ₗᵢ[ℂ] V', ∀ g (x : W), U (restrictAction α W hW g x) = β g (U x) := by
  have hEadj := Archimedean.adjoint_mem_boundedIntertwiners β α hβ hα ⟨E, hE⟩
  refine exists_linearIsometry_intertwining α β hα hβ W hW hWirr E.adjoint
    (fun g x => hEadj g x) hw ?_
  intro h0
  apply hφ
  rw [← ContinuousLinearMap.adjoint_inner_right, h0, inner_zero_right]

variable {α β W hW}
variable (U : W →ₗᵢ[ℂ] V') (hU : ∀ g (x : W), U (restrictAction α W hW g x) = β g (U x))

/-- The range of a linear isometry out of a complete space is closed. -/
theorem isClosed_range_linearIsometry :
    IsClosed (LinearMap.range U.toLinearMap : Set V') :=
  U.antilipschitzWith.isClosed_range U.isometry.uniformContinuous

include hU in
/-- The range of an isometric intertwiner is invariant. -/
theorem range_linearIsometry_invariant :
    ∀ g, ∀ y ∈ LinearMap.range U.toLinearMap, β g y ∈ LinearMap.range U.toLinearMap := by
  rintro g _ ⟨x, rfl⟩
  exact ⟨restrictAction α W hW g x, hU g x⟩

include hU hWirr in
/-- The range of an isometric intertwiner out of an irreducible subspace has no closed invariant
subspaces other than `⊥` and itself. -/
theorem range_linearIsometry_irreducible :
    ∀ T : Submodule ℂ V', T ≤ LinearMap.range U.toLinearMap → IsClosed (T : Set V') →
      (∀ g, ∀ y ∈ T, β g y ∈ T) → T = ⊥ ∨ T = LinearMap.range U.toLinearMap := by
  intro T hTU hTc hTi
  have hWc : IsClosed (W : Set V) := (completeSpace_coe_iff_isComplete.mp ‹_›).isClosed
  let Q : Submodule ℂ V := (T.comap U.toLinearMap).map W.subtype
  have hQW : Q ≤ W := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hQc : IsClosed (Q : Set V) := by
    have h1 : IsClosed ((T.comap U.toLinearMap : Submodule ℂ W) : Set W) :=
      hTc.preimage U.continuous
    rw [Submodule.map_coe]
    exact hWc.isClosedEmbedding_subtypeVal.isClosedMap _ h1
  have hQi : ∀ g, ∀ x ∈ Q, α g x ∈ Q := by
    rintro g _ ⟨x, hx, rfl⟩
    refine ⟨restrictAction α W hW g x, ?_, rfl⟩
    change U (restrictAction α W hW g x) ∈ T
    rw [hU g x]
    exact hTi g _ hx
  rcases hWirr Q hQW hQc hQi with h | h
  · left
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := hTU hy
    have hxQ : (x : V) ∈ Q := ⟨x, hy, rfl⟩
    rw [h, Submodule.mem_bot] at hxQ
    have hx0 : x = 0 := Subtype.ext hxQ
    rw [hx0]
    exact map_zero _
  · right
    refine le_antisymm hTU ?_
    rintro _ ⟨x, rfl⟩
    have hxQ : (x : V) ∈ Q := by
      rw [h]
      exact x.2
    obtain ⟨x', hx', hxx'⟩ := hxQ
    have : x' = x := Subtype.ext hxx'
    rw [← this]
    exact hx'

/-- The range of a linear isometry out of a nonzero space is nonzero. -/
theorem range_linearIsometry_ne_bot (hW0 : W ≠ ⊥) : LinearMap.range U.toLinearMap ≠ ⊥ := by
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  intro h
  have hmem : U ⟨x, hxW⟩ ∈ LinearMap.range U.toLinearMap := ⟨⟨x, hxW⟩, rfl⟩
  rw [h, Submodule.mem_bot] at hmem
  have h0 : (⟨x, hxW⟩ : W) = 0 := U.injective (hmem.trans (map_zero U).symm)
  exact hx0 (congrArg Subtype.val h0)

/-- An isometric intertwiner is a unitary equivalence onto its range. -/
def linearIsometryRangeEquiv : W ≃ₗᵢ[ℂ] LinearMap.range U.toLinearMap :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := U.toLinearMap.rangeRestrict
      norm_map' := fun x => U.norm_map x }
    (LinearMap.surjective_rangeRestrict _)

@[simp]
theorem coe_linearIsometryRangeEquiv_apply (x : W) :
    (linearIsometryRangeEquiv U x : V') = U x :=
  rfl

end Intertwiner

section Trace

universe uX

variable {G : Type*} [MeasurableSpace G] (μ : Measure G)
  {X₁ X₂ : Type uX} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] [CompleteSpace X₂]

/-- **Transfer of an integrated trace along a unitary equivalence.** Let `e : X₁ ≃ X₂` be a
linear isometric equivalence carrying the operators `a g` to the operators `b g`. If the
integral of `f(g) b(g)` is a trace-class operator with trace `c`, then so is the integral of
`f(g) a(g)`. -/
theorem exists_integral_traceClass_of_linearIsometryEquiv (e : X₁ ≃ₗᵢ[ℂ] X₂)
    (a : G → X₁ →L[ℂ] X₁) (b : G → X₂ →L[ℂ] X₂) (hab : ∀ g x, e (a g x) = b g (e x))
    (f : G → ℂ) (c : ℂ)
    (h : ∃ T : X₂ →L[ℂ] X₂, IsTraceClass T ∧ operatorTrace T = c ∧
      ∀ y : X₂, Integrable (fun g => f g • b g y) μ ∧ T y = ∫ g, f g • b g y ∂μ) :
    ∃ T : X₁ →L[ℂ] X₁, IsTraceClass T ∧ operatorTrace T = c ∧
      ∀ x : X₁, Integrable (fun g => f g • a g x) μ ∧ T x = ∫ g, f g • a g x ∂μ := by
  obtain ⟨T, hT, hTc, hTi⟩ := h
  obtain ⟨h1, h2⟩ := operatorTrace_conj e T hT
  refine ⟨_, h1, h2.trans hTc, fun x => ?_⟩
  have hpt : ∀ g, f g • a g x = e.symm (f g • b g (e x)) := by
    intro g
    rw [map_smul, ← hab, LinearIsometryEquiv.symm_apply_apply]
  simp_rw [hpt]
  refine ⟨(e.symm.toContinuousLinearEquiv.toContinuousLinearMap).integrable_comp (hTi (e x)).1,
    ?_⟩
  have hcomm := (e.symm.toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm
    (hTi (e x)).1
  change e.symm (T (e x)) = _
  rw [(hTi (e x)).2]
  exact hcomm.symm

end Trace

end Langlands.TraceFormula.L2Factorization
