import Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Weighted integrability under descent and passage to imaginary quotients -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter

private theorem change_weight {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : X → ℂ}
    {u v : X → ℝ} {C : ℝ} (h : Integrable (fun x => r x / (u x : ℂ)) μ)
    (hu : Measurable u) (hv : Measurable v) (hu' : ∀ x, 0 < u x) (hv' : ∀ x, 0 < v x)
    (hle : ∀ x, u x ≤ C * v x) : Integrable (fun x => r x / (v x : ℂ)) μ := by
  have hmeas : Measurable (fun x => (↑(u x / v x) : ℂ)) := by fun_prop
  have hbd : ∀ᵐ x ∂μ, ‖(↑(u x / v x) : ℂ)‖ ≤ C := by
    filter_upwards with x
    rw [Complex.norm_real, Real.norm_of_nonneg (div_pos (hu' x) (hv' x)).le]
    exact (div_le_iff₀ (hv' x)).mpr (hle x)
  refine (h.mul_bdd hmeas.aestronglyMeasurable hbd).congr ?_
  filter_upwards with x
  rw [Complex.ofReal_div, ← mul_div_assoc, div_mul_cancel₀ _ (by exact_mod_cast (hu' x).ne')]

section Weights

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {ν : Measure F}
    {r : E → ℂ} {s : F → ℂ} {m n : ℕ}

theorem WeightedL1.const_mul (hr : WeightedL1 μ r m) (a : ℂ) :
    WeightedL1 μ (fun x => a * r x) m := by
  unfold WeightedL1 at *
  simpa only [mul_div_assoc] using hr.const_mul a

variable [BorelSpace E]

theorem WeightedL1.mono (hr : WeightedL1 μ r m) (hmn : m ≤ n) : WeightedL1 μ r n := by
  apply change_weight (C := 1) hr (by fun_prop) (by fun_prop) (by intro; positivity)
    (by intro; positivity)
  intro x
  rw [one_mul]
  exact pow_le_pow_right₀ (by simp) hmn

variable [BorelSpace F] [SecondCountableTopology F]

/-- Independent variables contribute additively to the required order. -/
theorem WeightedL1.prod (hr : WeightedL1 μ r m) (hs : WeightedL1 ν s n) :
    WeightedL1 (μ.prod ν) (fun x => r x.1 * s x.2) (m + n) := by
  unfold WeightedL1 at *
  have h := hr.mul_prod hs
  simp_rw [div_mul_div_comm, ← Complex.ofReal_mul] at h
  apply change_weight (C := 1) h (by fun_prop) (by fun_prop)
    (by intro; positivity) (by intro; positivity)
  intro x
  rw [one_mul, pow_add]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Project away a variable along which the scalar factor is constant. -/
theorem WeightedL1.of_fst [SFinite μ] [SFinite ν] [NeZero ν]
    (h : WeightedL1 (μ.prod ν) (fun x => r x.1) n) : WeightedL1 μ r n := by
  unfold WeightedL1 at *
  obtain ⟨y, hy⟩ := h.prod_left_ae.exists
  apply change_weight (C := (1 + ‖y‖) ^ n) hy (by fun_prop) (by fun_prop)
    (by intro; positivity) (by intro; positivity)
  intro x
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  change 1 + max ‖x‖ ‖y‖ ≤ _
  rw [add_max]
  exact max_le (by nlinarith [norm_nonneg y, mul_nonneg (norm_nonneg y) (norm_nonneg x)])
    (by nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg y) (norm_nonneg x)])

end Weights

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    {μ : Measure E} {ν : Measure F} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {s : F → ℂ} {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Invariance of the order under changes of linear coordinates and Haar normalization. -/
theorem WeightedL1.comp_equiv (hs : WeightedL1 ν s n) (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) : WeightedL1 μ (s ∘ e) n := by
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hm : WeightedL1 (μ.map e) s n := by
    rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) ν]
    exact Integrable.smul_measure_nnreal hs
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  unfold WeightedL1 at hm ⊢
  rw [he.integrable_map_iff] at hm
  let a := e.toContinuousLinearMap
  apply change_weight (u := fun x => (1 + ‖e x‖) ^ n) (C := (1 + ‖a‖) ^ n) hm
    (by fun_prop) (by fun_prop) (by intro; positivity) (by intro; positivity)
  intro x
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  change 1 + ‖a x‖ ≤ _
  nlinarith [a.le_opNorm x, norm_nonneg x, norm_nonneg a]

omit [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F] in
private theorem exists_splitting (p : E →ₗ[ℝ] F) (hp : Function.Surjective p) :
    ∃ e : (F × LinearMap.ker p) ≃L[ℝ] E, ∀ z, p (e z) = z.1 := by
  obtain ⟨g, hg⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hpg (z : F) : p (g z) = z := DFunLike.congr_fun hg z
  let e : (F × LinearMap.ker p) ≃ₗ[ℝ] E :=
    { g.coprod (LinearMap.ker p).subtype with
      invFun := fun x => (p x, ⟨x - g (p x), by simp [LinearMap.mem_ker, hpg]⟩)
      left_inv := by
        rintro ⟨z, y⟩
        have hy : p y = 0 := y.2
        ext <;> simp [hpg, hy]
      right_inv := by intro x; simp }
  refine ⟨e.toContinuousLinearEquiv, fun z => ?_⟩
  change p (g z.1 + z.2) = _
  rw [map_add, hpg, show p z.2 = 0 from z.2.2, add_zero]

/-- The growth bound for a function factoring through a quotient implies the
same bound on the quotient, for any choices of additive Haar measures. -/
theorem WeightedL1.of_surjective (p : E →ₗ[ℝ] F) (hp : Function.Surjective p)
    (h : WeightedL1 μ (s ∘ p) n) (ν : Measure F) [ν.IsAddHaarMeasure] : WeightedL1 ν s n := by
  obtain ⟨e, he⟩ := exists_splitting p hp
  let κ := Measure.addHaar (G := LinearMap.ker p)
  have hcomp := h.comp_equiv (ν.prod κ) e
  simp only [Function.comp_def, he] at hcomp
  exact hcomp.of_fst

/-- The constant function has a weighted integral of order `dim E + 1`. -/
theorem weightedL1_one (μ : Measure E) [μ.IsAddHaarMeasure] :
    WeightedL1 μ (fun _ => 1) (Module.finrank ℝ E + 1) := by
  let k := Module.finrank ℝ E + 1
  have h : Integrable (fun x : E => (1 + ‖x‖) ^ (-(k : ℝ))) μ := by
    apply integrable_one_add_norm
    simp [k]
  unfold WeightedL1
  refine (h.ofReal (𝕜 := ℂ)).congr ?_
  filter_upwards with x
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, RCLike.ofReal_inv, one_div]
  rfl

/-- Pullback along a quotient costs at most one more than the kernel dimension. -/
theorem WeightedL1.comp_surjective (hs : WeightedL1 ν s n) (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : E →ₗ[ℝ] F) (hp : Function.Surjective p) :
    WeightedL1 μ (s ∘ p) (n + (Module.finrank ℝ (LinearMap.ker p) + 1)) := by
  obtain ⟨e, he⟩ := exists_splitting p hp
  let κ := Measure.addHaar (G := LinearMap.ker p)
  have h := (hs.prod (weightedL1_one κ)).comp_equiv μ e.symm
  have he' (x : E) : (e.symm x).1 = p x := by rw [← he, e.apply_symm_apply]
  simpa only [Function.comp_def, he', mul_one] using h

end Linear

section Descent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {r s : E → ℂ} {m n : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coprod_surjective {U V : Submodule ℝ E} (h : U ⊔ V = ⊤) :
    Function.Surjective (U.subtype.coprod V.subtype) := by
  intro x
  obtain ⟨u, v, huv⟩ := Submodule.mem_sup'.mp (show x ∈ U ⊔ V by simp [h])
  exact ⟨(u, v), huv⟩

private theorem restriction {U V : Submodule ℝ E} (h : U ⊔ V = ⊤)
    (hr : WeightedL1 μ r m) (hrV : ∀ x : E, ∀ v : V, r (x + v) = r x) :
    ∃ k, WeightedL1 Measure.addHaar (fun u : U => r u) k := by
  have hc := hr.comp_surjective ((Measure.addHaar (G := U)).prod (Measure.addHaar (G := V)))
    _ (coprod_surjective h)
  simp only [Function.comp_def, LinearMap.coprod_apply, Submodule.subtype_apply, hrV] at hc
  exact ⟨_, hc.of_fst⟩

/-- Two factors can be multiplied if their translation-invariance spaces span
the parameter space. The intersection may contain common central directions. -/
theorem WeightedL1.mul_of_invariant (hr : WeightedL1 μ r m) (hs : WeightedL1 μ s n)
    {U V : Submodule ℝ E} (h : U ⊔ V = ⊤)
    (hrV : ∀ x : E, ∀ v : V, r (x + v) = r x)
    (hsU : ∀ x : E, ∀ u : U, s (x + u) = s x) :
    ∃ k, WeightedL1 μ (fun x => r x * s x) k := by
  obtain ⟨a, ha⟩ := restriction h hr hrV
  obtain ⟨b, hb⟩ := restriction (sup_comm U V ▸ h : V ⊔ U = ⊤) hs hsU
  refine ⟨a + b, WeightedL1.of_surjective _ (coprod_surjective h)
    (μ := (Measure.addHaar (G := U)).prod (Measure.addHaar (G := V))) ?_ μ⟩
  have he (x : U × V) : s ((x.1 : E) + x.2) = s x.2 := by rw [add_comm, hsU]
  simpa only [Function.comp_def, LinearMap.coprod_apply, Submodule.subtype_apply, hrV, he]
    using ha.prod hb

variable {ι : Type*} [Fintype ι]

/-- The scalar descent sum in X.4.1 (1), with one index for a pair of Levis.
The factors are functions on the full imaginary parameter space. -/
def descent (d : ι → ℂ) (a b : ι → E → ℂ) (x : E) : ℂ :=
  ∑ i, d i * (a i x * b i x)

/-- The general descent step of the growth lemma. All conditions on summands
are needed only at nonzero descent coefficients. -/
theorem weightedL1_descent (d : ι → ℂ) (a b : ι → E → ℂ)
    (hab : ∀ i, d i ≠ 0 → (∃ m, WeightedL1 μ (a i) m) ∧ (∃ n, WeightedL1 μ (b i) n))
    (hspan : ∀ i, d i ≠ 0 → ∃ U V : Submodule ℝ E, U ⊔ V = ⊤ ∧
      (∀ x : E, ∀ v : V, a i (x + v) = a i x) ∧ (∀ x : E, ∀ u : U, b i (x + u) = b i x)) :
    ∃ k, WeightedL1 μ (descent d a b) k := by
  have hterm (i : ι) : ∃ k, WeightedL1 μ (fun x => d i * (a i x * b i x)) k := by
    by_cases hi : d i = 0
    · exact ⟨0, by simp [WeightedL1, hi]⟩
    obtain ⟨⟨_, ha⟩, _, hb⟩ := hab i hi
    obtain ⟨U, V, h, hV, hU⟩ := hspan i hi
    obtain ⟨k, hk⟩ := ha.mul_of_invariant hb h hV hU
    exact ⟨k, hk.const_mul _⟩
  choose k hk using hterm
  refine ⟨Finset.univ.sup k, ?_⟩
  unfold WeightedL1 descent
  simp_rw [Finset.sum_div]
  exact integrable_finsetSum _ fun i hi => (hk i).mono (Finset.le_sup hi)

/-- Apply full-space growth bounds to the quotient integrals of X.4.9 (1). -/
theorem converges_of_quotient {Λ : Type*} [Fintype Λ] {Q : Λ → Type*}
    [∀ l, NormedAddCommGroup (Q l)] [∀ l, NormedSpace ℝ (Q l)] [∀ l, FiniteDimensional ℝ (Q l)]
    [∀ l, MeasurableSpace (Q l)] [∀ l, BorelSpace (Q l)]
    {ν : ∀ l, Measure (Q l)} [∀ l, (ν l).IsAddHaarMeasure] {a I : ∀ l, Q l → ℂ}
    (p : ∀ l, E →ₗ[ℝ] Q l) (hp : ∀ l, Function.Surjective (p l))
    (ha : ∀ l, ∃ m, WeightedL1 μ (a l ∘ p l) m) (hI : ∀ l, RapidDecay (ν l) (I l)) :
    Converges ν a I := by
  refine converges_of_rapidDecay (fun l => ?_) hI
  obtain ⟨m, hm⟩ := ha l
  exact ⟨m, WeightedL1.of_surjective (p l) (hp l) hm (ν l)⟩

end Descent

end Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
