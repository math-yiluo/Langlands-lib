import Langlands.Stabilization.TwistedElliptic.TamagawaHeckePowers
import Langlands.TraceFormula.CompactOperatorTraceReplacement
import Langlands.TraceFormula.TwistedKernelOperator
import Langlands.Analysis.TraceClassKernelDiagonalProof
import Langlands.Stabilization.TwistedElliptic.SimplyConnectedGaugeRatioReductionProof
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelIndex

/-! # From traces of powers to paired peak tests -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints TraceDensity Analysis.OperatorIdeals

universe u

namespace TraceDensity

section Spectral

open Module.End ContinuousLinearMap

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem basis_on_block (T H : E →L[ℂ] E) (hs : IsCompactOperator (star T * T))
    (hcom : Commute T H) (hH : H.IsSymmetric) (z : ℂ) :
    let W := eigenspace (star T * T).toLinearMap z
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ W), ∀ i,
      T (b i) = 0 ∨ ∃ t : ℝ, H (b i) = (t : ℂ) • (b i : E) := by
  classical
  let S := star T * T
  let W := eigenspace S.toLinearMap z
  have : CompleteSpace W := (S.isClosed_eigenspace z).completeSpace_coe
  by_cases hz : z = 0
  · obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ W
    refine ⟨s, b, fun i => Or.inl ?_⟩
    have h : S (b i) = z • (b i : E) := mem_eigenspace_iff.mp (b i).2
    rw [hz, zero_smul] at h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← adjoint_inner_left, ← star_eq_adjoint]
    change ⟪S (b i), (b i : E)⟫_ℂ = 0
    rw [h, inner_zero_left]
  have : FiniteDimensional ℂ W := S.finite_dimensional_eigenspace hs z hz
  have hstar : star H = H := hH.clm_adjoint_eq
  have h' : Commute (star T) H := by
    have ht := congrArg star hcom.eq
    simp only [star_mul, hstar] at ht
    exact ht.symm
  have hS : Commute S H := h'.mul_left hcom
  have hinv : ∀ ⦃x⦄, x ∈ W → H.toLinearMap x ∈ W := by
    intro x hx
    have hz' : S x = z • x := mem_eigenspace_iff.mp hx
    apply mem_eigenspace_iff.mpr
    change (S * H) x = z • H x
    rw [hS.eq, mul_apply_eq_comp, hz', map_smul]
  have hr := hH.restrict_invariant hinv
  let n := Module.finrank ℂ W
  let e := (hr.eigenvectorBasis (n := n) rfl).reindex (Equiv.ulift.{u}).symm
  refine ⟨ULift.{u} (Fin n), e.toHilbertBasis, fun i => Or.inr ?_⟩
  refine ⟨hr.eigenvalues (n := n) rfl i.down, ?_⟩
  rw [OrthonormalBasis.coe_toHilbertBasis]
  simp only [e, OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.ulift_apply]
  exact congrArg Subtype.val (hr.apply_eigenvectorBasis (n := n) rfl i.down)

private theorem adapted_basis (T H : E →L[ℂ] E) (hT : IsTraceClass T)
    (hcom : Commute T H) (hH : H.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ E), ∀ i,
      T (b i) = 0 ∨ ∃ t : ℝ, H (b i) = (t : ℂ) • b i := by
  let S := star T * T
  let W := fun z : ℂ => eigenspace S.toLinearMap z
  have : ∀ z, CompleteSpace (W z) := fun z => (S.isClosed_eigenspace z).completeSpace_coe
  have hs : IsCompactOperator S := hilbertSchmidtCompact E E S
    (isHilbertSchmidt_of_isTraceClass S (isTraceClass_postcomp T (star T) hT))
  have hS : S.IsSymmetric := (IsSelfAdjoint.star_mul_self T).isSymmetric
  have hW : IsHilbertSum ℂ (fun z => W z) (fun z => (W z).subtypeₗᵢ) :=
    IsHilbertSum.mkInternal W hS.orthogonalFamily_eigenspaces
      (Submodule.topologicalClosure_eq_top_iff.mpr
        (S.orthogonalComplement_iSup_eigenspaces_eq_bot hs hS)).ge
  choose κ b hb using basis_on_block T H hs hcom hH
  let e : (Σ z, κ z) → E := fun i => (W i.1).subtypeₗᵢ (b i.1 i.2)
  have he : Orthonormal ℂ e :=
    hW.OrthogonalFamily.orthonormal_sigma_orthonormal fun z => (b z).orthonormal
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot he (orthogonal_span_sigma_eq_bot W hW b), ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact fun i => hb i.1 i.2

/-- All real traces use the same sequence of weights and spectral parameters. -/
theorem power_trace_hasSum [TopologicalSpace.SeparableSpace E]
    (T H : E →L[ℂ] E) (hT : IsTraceClass T) (hcom : Commute T H)
    (hH : H.IsSymmetric) (hn : ‖H‖ ≤ 1) (hp : ∀ x, 0 ≤ (⟪x, H x⟫_ℂ).re) :
    ∃ (c : ℕ → ℝ) (s : ℕ → unitInterval), Summable c ∧ ∀ k : ℕ,
      HasSum (fun i => c i * (s i : ℝ) ^ k) (operatorTrace (T * H ^ k)).re := by
  obtain ⟨ι, b, hb⟩ := adapted_basis T H hT hcom hH
  have hval (i : ι) : ∃ t : unitInterval, ∀ k : ℕ,
      (T * H ^ k) (b i) = ((t : ℝ) : ℂ) ^ k • T (b i) := by
    rcases hb i with hi | ⟨t, ht⟩
    · refine ⟨0, fun k => ?_⟩
      rw [(hcom.pow_right k).eq, mul_apply_eq_comp, hi, map_zero, smul_zero]
    have ht0 := hp (b i)
    rw [ht, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at ht0
    have ht1 := H.le_opNorm (b i)
    rw [ht, norm_smul, b.orthonormal.1 i, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at ht1
    refine ⟨⟨t, by simpa using ht0, (le_abs_self t).trans (ht1.trans hn)⟩, fun k => ?_⟩
    have hk : (H ^ k) (b i) = (t : ℂ) ^ k • b i := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_apply_eq_comp, ht, map_smul, ih, smul_smul, pow_succ']
    rw [mul_apply_eq_comp, hk, map_smul]
  choose s hs using hval
  let c := fun i => (⟪b i, T (b i)⟫_ℂ).re
  have hc : Summable c := (Complex.reCLM.hasSum
    (operatorTraceBasis E T _ b hT).1.of_norm.hasSum).summable
  have : Countable ι := countable_of_hilbertBasis b
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat ι
  refine ⟨Function.extend j c 0, Function.extend j s 0, (summable_extend_zero hj).mpr hc, ?_⟩
  intro k
  apply (hj.hasSum_iff ?_).mp
  · obtain ⟨hnorm, ht⟩ := operatorTraceBasis E (T * H ^ k) ι b (isTraceClass_precomp T _ hT)
    rw [ht, traceIn]
    refine (Complex.reCLM.hasSum hnorm.of_norm.hasSum).congr_fun fun i => ?_
    simp only [Function.comp_apply, hj.extend_apply, hs, inner_smul_right, c]
    rw [← Complex.ofReal_pow]
    simp [mul_comm, -Complex.ofReal_pow]
  · intro i hi
    rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_mul]

end Spectral

private theorem separable_L2 {X : Type u} [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

open _root_.Polynomial in
/-- The positive Laurent degree gives finite fibers in the last coordinate. -/
theorem HasLaurentMoments.exists_law {m : ℕ → ℝ} (hm : HasLaurentMoments m) :
    ∃ (law : Measure unitInterval) (_ : IsProbabilityMeasure law) (_ : NullSingletonClass law),
      ∀ k, m k = ∫ t, (t : ℝ) ^ k ∂law := by
  classical
  obtain ⟨Y, mY, N, hN, σ, hσ, hs, P, hP, h, ha, hh, hpoly, hpow⟩ := hm
  refine ⟨P.map h, ⟨by rw [Measure.map_apply hh MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ⟨fun c => ?_⟩, fun k => ?_⟩
  · rw [Measure.map_apply hh (measurableSet_singleton c)]
    apply ha
    rw [Measure.prod_apply (hh (measurableSet_singleton c))]
    rw [← lintegral_zero (μ := N)]
    apply lintegral_congr_ae
    filter_upwards with y
    obtain ⟨p, d, hd, hp⟩ := hpoly y
    let q := p - C ((c : ℝ) : ℂ) * X ^ d
    have hq : q ≠ 0 := sub_ne_zero.mpr fun he => by
      rw [he] at hd
      exact (not_lt_of_ge (natDegree_C_mul_X_pow_le _ _)) hd
    apply Set.Finite.measure_zero
    refine ((q.roots.toFinset.finite_toSet.preimage Circle.coe_injective.injOn)).subset ?_
    intro z hz
    change h (y, z) = c at hz
    change (z : ℂ) ∈ q.roots.toFinset
    rw [Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
    simp [q]
    rw [hp z, hz, sub_self]
  · rw [hpow, integral_map hh.aemeasurable (by fun_prop)]

open TraceFormula QuotientIntegration
open scoped CompactlySupported

section Kernel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A finite reference measure suffices. Pull each row back from its compactly
supported descent using the pushforward of that same measure. -/
theorem real_diagonal_of_kernel (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [IsFiniteMeasure μ] (f : C_c(G, ℂ))
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hT : IsTraceClass T)
    (hrep : ∀ φ : Lp ℂ 2 μ, (T φ : G → ℂ) =ᵐ[μ] fun x =>
      ∫ y, (∑' γ : Γ, f (x⁻¹ * γ.val * y)) * φ y ∂μ) :
    ∃ d : G → ℝ, (∀ x, HasSum (fun γ : Γ => (f (x⁻¹ * γ.val * x)).re) (d x)) ∧
      Integrable d μ ∧ (∫ x, d x ∂μ) = (operatorTrace T).re := by
  let θ := ContinuousMulEquiv.refl G
  let K := twistedKernel Γ θ (f : G → ℂ)
  have hc : Continuous (Function.uncurry K) :=
    continuous_uncurry_twistedKernel Γ θ θ.continuous f
  have hrow (x : G) : MemLp (K x) 2 μ := by
    let := borel (LeftQuotient Γ)
    let : BorelSpace (LeftQuotient Γ) := ⟨rfl⟩
    have hq := (leftQuotient_isOpenQuotientMap Γ).continuous.measurable
    exact (memLp_twistedQuotientKernel_row Γ (μ.map (leftQuotientMap Γ)) θ
      (fun _ => Iff.rfl) f (leftQuotientMap Γ x) 2).comp_of_map hq.aemeasurable
  have hk := memLp_uncurry_of_isHilbertSchmidt T (isHilbertSchmidt_of_isTraceClass T hT) K
    hc.aestronglyMeasurable (Filter.Eventually.of_forall hrow) hrep
  obtain ⟨hi, ht⟩ := traceClassContinuousKernelDiagonal G μ T K hT hk hrep
    (Filter.Eventually.of_forall fun _ => hc.continuousAt)
  refine ⟨fun x => (K x x).re, fun x => ?_, hi.re, ?_⟩
  · have hs : Summable fun γ : Γ => f (x⁻¹ * γ.val * x) := by
      apply summable_of_hasFiniteSupport
      refine (finite_twistedKernel_support Γ θ θ.continuous f
        (isCompact_singleton (x := x)) (isCompact_singleton (x := x))).subset ?_
      exact fun γ hγ => ⟨x, rfl, x, rfl, hγ⟩
    exact Complex.reCLM.hasSum hs.hasSum
  · rw [ht]
    exact integral_re hi

end Kernel

open _root_.Polynomial in
private theorem peak_expansion (b : unitInterval) (n : ℕ) :
    ∃ (I : Finset ℕ) (w : ℕ → ℝ), ∀ x : unitInterval,
      tracePeak b n x = ∑ k ∈ I, w k * (x : ℝ) ^ k := by
  let p : ℝ[X] := (1 - (X - C (b : ℝ)) ^ 2) ^ n
  refine ⟨Finset.range (p.natDegree + 1), p.coeff, fun x => ?_⟩
  rw [← eval_eq_sum_range]
  simp [p, tracePeak]

private theorem peak_moment (law : Measure unitInterval) [IsProbabilityMeasure law]
    {m : ℕ → ℝ} (hm : ∀ k, m k = ∫ t, (t : ℝ) ^ k ∂law)
    (b : unitInterval) (n : ℕ) (I : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x : unitInterval, tracePeak b n x = ∑ k ∈ I, w k * (x : ℝ) ^ k) :
    (∫ x, tracePeak b n x ∂law) = ∑ k ∈ I, w k * m k := by
  simp_rw [hw]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, hm]
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

private theorem peak_spectrum {c : ℕ → ℝ} {s : ℕ → unitInterval} {v : ℕ → ℝ}
    (hv : ∀ k, HasSum (fun i => c i * (s i : ℝ) ^ k) (v k))
    (b : unitInterval) (n : ℕ) (I : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x : unitInterval, tracePeak b n x = ∑ k ∈ I, w k * (x : ℝ) ^ k) :
    (∑' i, c i * tracePeak b n (s i)) = ∑ k ∈ I, w k * v k := by
  apply HasSum.tsum_eq
  refine (hasSum_sum (s := I) (fun k _ => (hv k).mul_left (w k))).congr_fun fun i => ?_
  rw [hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

variable {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
  {d : ℕ}

/-- Form the real peak tests on a single group. The remainder is evaluated in
terms of the common power sequence, using the actual mass of the domain. -/
theorem GaugeLevel.HasPowerTrace.to_tests {a : GaugeLevel A d} (hA : IsSemisimple A)
    {D : Set (AdelicGroupPoints F A)}
    (hD : IsFundamentalDomain (rationalSubgroup F A) D (a.m.map Subtype.val))
    {m r : ℕ → ℝ} (hg : a.HasPowerTrace D m r)
    {law : Measure unitInterval} [IsProbabilityMeasure law]
    (hm : ∀ k, m k = ∫ t, (t : ℝ) ^ k ∂law)
    (I : unitInterval → ℕ → Finset ℕ) (w : unitInterval → ℕ → ℕ → ℝ)
    (hw : ∀ b n (x : unitInterval), tracePeak b n x = ∑ k ∈ I b n, w b n k * (x : ℝ) ^ k) :
    ∃ f, a.HasTraceTests D law f ∧ ∀ b n,
      (∫ x in D, traceRemainder (f b n) x ∂(a.m.map Subtype.val)) =
        ∑ k ∈ I b n, w b n k * r k := by
  have := a.reductive.isAffineHom
  have := a.reductive.smooth
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have := AdelicGroupPoints.secondCountableTopology F A
  let dm := (a.m.map Subtype.val).restrict D
  have hmass : dm.real Set.univ = a.t := by
    rw [Measure.real, Measure.restrict_apply_univ, a.strip_eq_of_semisimple hA hD]
  have : IsFiniteMeasure ((a.m.map Subtype.val).restrict D) := by
    exact ⟨lt_top_iff_ne_top.mpr (fun ht => by
      have hp := a.strip.2.1
      rw [← hmass, Measure.real, ht, ENNReal.toReal_top] at hp
      exact (lt_irrefl _ hp))⟩
  have := separable_L2 ((a.m.map Subtype.val).restrict D)
  obtain ⟨T, H, g, hT, hcom, hH, hn, hp, htest⟩ := hg
  obtain ⟨c, s, hc, hspec⟩ := power_trace_hasSum T H hT hcom hH hn hp
  choose v hv hi ht using fun k => real_diagonal_of_kernel (rationalSubgroup F A) dm
    (g k) (T * H ^ k) (isTraceClass_precomp T _ hT) (htest k).2.2
  let f := fun b n (x : AdelicGroupPoints F A) => ∑ k ∈ I b n, w b n k * (g k x).re
  let L := fun b n (x : AdelicGroupPoints F A) => ∑ k ∈ I b n, w b n k * v k x
  have hsum (b n) (x : AdelicGroupPoints F A) : HasSum (fun q : rationalSubgroup F A =>
      f b n (x⁻¹ * q.val * x)) (L b n x) :=
    hasSum_sum (s := I b n) (fun k _ => (hv k x).mul_left (w b n k))
  have hrem (b n) : traceRemainder (f b n) = fun x => L b n x - f b n 1 := by
    funext x
    rw [traceRemainder, (hsum b n x).tsum_eq]
  have hint (b n) : Integrable (L b n) dm :=
    integrable_finsetSum (I b n) (fun k _ => (hi k).const_mul (w b n k))
  have htr (b n) : (∫ x, L b n x ∂dm) = ∑ k ∈ I b n, w b n k * (operatorTrace (T * H ^ k)).re := by
    unfold L
    rw [integral_finsetSum (I b n) (fun k _ => (hi k).const_mul (w b n k))]
    simp_rw [integral_const_mul, ht]
  have hid (b n) : f b n 1 = ∑ k ∈ I b n, w b n k * m k :=
    Finset.sum_congr rfl (fun k _ => congrArg _ (htest k).1)
  refine ⟨f, ⟨hD, c, s, hc, fun b n => ?_⟩, fun b n => ?_⟩
  · refine ⟨?_, ?_, fun x => (hsum b n x).summable, ?_,
      (hid b n).trans (peak_moment law hm b n _ _ (hw b n)).symm, ?_⟩
    · exact continuous_finsetSum _ fun k _ => continuous_const.mul
        (Complex.continuous_re.comp (g k).continuous)
    · have hs : ∀ k ∈ I b n, HasCompactSupport (fun x => w b n k * (g k x).re) := fun k _ =>
        (g k).hasCompactSupport.comp_left (g := fun z : ℂ => w b n k * z.re) (by simp)
      convert HasCompactSupport.finset_sum hs using 1
      funext x
      rw [Finset.sum_apply]
    · rw [hrem]
      exact (hint b n).sub (integrable_const _)
    · simp_rw [hrem, sub_add_cancel]
      exact (htr b n).trans (peak_spectrum hspec b n _ _ (hw b n)).symm
  · rw [hrem]
    change (∫ x, L b n x - f b n 1 ∂dm) = _
    rw [integral_sub (hint b n) (integrable_const _), htr, integral_const, hmass, smul_eq_mul,
      hid, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(htest k).2.1]
    ring

end TraceDensity

/-- Matched power traces give paired real trace tests. -/
theorem kottwitzHeckePowersReduction : KottwitzHeckePowersReductionStatement.{u} := by
  intro h hHP F _ _ A d a hA hn ha hsmall Q e a₀ ha₀
  obtain ⟨D, hD⟩ := a.strip.2.2.2.2.1
  obtain ⟨D₀, hD₀⟩ := a₀.strip.2.2.2.2.1
  obtain ⟨m, r, hm, hg, hg₀⟩ := h hHP a hA hn ha hsmall Q a₀ ha₀ D D₀ hD hD₀
  obtain ⟨law, hprob, hnull, hlaw⟩ := hm.exists_law
  choose I w hw using peak_expansion
  obtain ⟨f, hf, hrem⟩ := GaugeLevel.HasPowerTrace.to_tests (a := a) (r := r)
    hA.isSemisimple hD hg hlaw I w hw
  obtain ⟨f₀, hf₀, hrem₀⟩ := GaugeLevel.HasPowerTrace.to_tests (a := a₀) (r := r)
    (Q.isSimplyConnected_model hA).isSemisimple hD₀ hg₀ hlaw I w hw
  exact ⟨law, hprob, hnull, D, D₀, f, f₀, hf, hf₀, fun b n => (hrem b n).trans (hrem₀ b n).symm⟩

end Langlands.Stabilization.TwistedElliptic
