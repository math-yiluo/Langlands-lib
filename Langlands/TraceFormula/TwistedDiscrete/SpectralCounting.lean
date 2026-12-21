import Langlands.TraceFormula.TwistedDiscrete.FrequencyMass

/-! # Spectral counting and elliptic estimates for compressed rows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.TraceFormula.TwistedDiscrete

universe u v w

/-- Polynomial counting with multiplicity `d` below spectral height `D`.
The finite-sum formulation allows arbitrarily many inactive indices. -/
structure SpectralCounting {ι : Type*} (D d : ι → ℝ) (C : ℝ) (b : ℕ) : Prop where
  one_le : ∀ i, 1 ≤ D i
  nonneg : ∀ i, 0 ≤ d i
  constant_nonneg : 0 ≤ C
  count : ∀ R : ℝ, 1 ≤ R → ∀ s : Finset ι, (∀ i ∈ s, D i ≤ R) →
    ∑ i ∈ s, d i ≤ C * R ^ b

namespace SpectralCounting

variable {ι : Type*} {D d : ι → ℝ} {C : ℝ} {b k : ℕ} (h : SpectralCounting D d C b)

include h in
private theorem shell_le (hk : b < k) (n : ℕ) (s : Finset ι)
    (hs : ∀ i ∈ s, 2 ^ n ≤ D i ∧ D i < 2 ^ (n + 1)) :
    ∑ i ∈ s, d i / D i ^ k ≤ C * 2 ^ b * (1 / 2) ^ n := by
  have hC := h.constant_nonneg
  have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ∑ i ∈ s, d i / ((2 : ℝ) ^ n) ^ (b + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact div_le_div_of_nonneg_left (h.nonneg i) (by positivity)
        ((pow_le_pow_left₀ (by positivity) (hs i hi).1 _).trans (pow_le_pow_right₀ (h.one_le i) hk))
    _ ≤ C * (2 ^ (n + 1)) ^ b / ((2 : ℝ) ^ n) ^ (b + 1) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (h.count _ (one_le_pow₀ (by norm_num)) s
        (fun i hi => (hs i hi).2.le)) (by positivity)
    _ = _ := by
      rw [pow_succ (2 : ℝ) n, mul_pow, pow_succ, div_pow, one_pow]
      field_simp

include h in
/-- A uniform estimate for all finite spectral sums above the counting exponent. -/
theorem sum_le (hk : b < k) (s : Finset ι) :
    ∑ i ∈ s, d i / D i ^ k ≤ C * 2 ^ b * 2 := by
  classical
  choose j hj using fun i => exists_nat_pow_near (h.one_le i) (by norm_num : (1 : ℝ) < 2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := j) (t := s.image j)
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  refine (Finset.sum_le_sum (g := fun n => C * 2 ^ b * (1 / 2 : ℝ) ^ n)
    (fun n _ => h.shell_le hk n _ (fun i hi => ?_))).trans ?_
  · rw [(Finset.mem_filter.mp hi).2.symm]
    exact hj i
  · rw [← Finset.mul_sum]
    have hC := h.constant_nonneg
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hser := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    refine (hser.sum_le_tsum _ (fun _ _ => by positivity)).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

include h in
theorem summable (hk : b < k) : Summable (fun i => d i / D i ^ k) :=
  summable_of_sum_le (fun i => div_nonneg (h.nonneg i)
    (pow_nonneg (zero_le_one.trans (h.one_le i)) _)) (h.sum_le hk)

include h in
theorem tsum_le (hk : b < k) : ∑' i, d i / D i ^ k ≤ C * 2 ^ b * 2 :=
  le_of_tendsto (h.summable hk).hasSum (Filter.Eventually.of_forall (h.sum_le hk))

include h in
/-- Refine blocks into individual rows, allowing many rows of mass zero. -/
theorem refine_blocks {α : Type*} (block : α → ι) {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ i, ∀ t : Finset α, (∀ x ∈ t, block x = i) → ∑ x ∈ t, w x ≤ d i) :
    SpectralCounting (D ∘ block) w C b where
  one_le x := h.one_le _
  nonneg := hw
  constant_nonneg := h.constant_nonneg
  count R hR s hs := by
    classical
    rw [← Finset.sum_fiberwise_of_maps_to (g := block) (t := s.image block)
      (fun i hi => Finset.mem_image_of_mem _ hi)]
    refine (Finset.sum_le_sum (g := d) (fun i _ => hf i _
      (fun x hx => (Finset.mem_filter.mp hx).2))).trans (h.count R hR _ ?_)
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact hs x hx

end SpectralCounting

namespace SpectralCounting

open NormalizedDiscrete

variable {J : Type u} {E : J → Type v} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    {ι : J → Type w} {D d : (Σ j, ι j) → ℝ} {C : ℝ} {b k : ℕ}
    (h : SpectralCounting D d C b) (hk : b < k) (e : ∀ j, HilbertBasis (ι j) ℂ (E j))

/-- Use the inverse elliptic weight at order `2*k` in the spectral bases. -/
def rows : SpectralRows E := by
  have hn (i : Σ j, ι j) : 0 ≤ 4 ^ k * (d i / D i ^ k) :=
    mul_nonneg (by positivity) (div_nonneg (h.nonneg i)
      (pow_nonneg (zero_le_one.trans (h.one_le i)) _))
  have hs := (summable_sigma_of_nonneg hn).mp ((h.summable hk).mul_left (4 ^ k))
  exact ⟨ι, e, fun j i => 4 ^ k * (d ⟨j, i⟩ / D ⟨j, i⟩ ^ k),
    fun j i => hn ⟨j, i⟩, hs.1, hs.2⟩

theorem rows_mass_le :
    ∑' j, ∑' i, (h.rows hk e).weight j i ≤ 4 ^ k * (C * 2 ^ b * 2) := by
  have hs := (h.summable hk).mul_left (4 ^ k)
  change ∑' j, ∑' i : ι j, 4 ^ k * (d ⟨j, i⟩ / D ⟨j, i⟩ ^ k) ≤ _
  rw [← hs.tsum_sigma, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (h.tsum_le hk) (by positivity)

/-- A lower bound of the form (11.1) and the scalar action of the differentiated
test on each active row imply the absolute row comparison. -/
theorem rows_comparison {A : Type*} {T L : ∀ j, A → E j →L[ℂ] E j}
    (hact : ∀ j i p, (∀ x, inner ℂ (e j i) (T j p x) = 0) ∨
      (1 ≤ d ⟨j, i⟩ ∧ ∃ z : ℂ, D ⟨j, i⟩ ≤ 4 * ‖z‖ ^ 2 ∧
        ∀ x, inner ℂ (e j i) (L j p x) = z ^ (2 * k) * inner ℂ (e j i) (T j p x))) :
    (h.rows hk e).Comparison T L := by
  intro j i p x
  rcases hact j i p with hzero | ⟨hd, z, hz, he⟩
  · change ‖inner ℂ (e j i) (T j p x)‖ ≤ _
    rw [hzero, norm_zero]
    exact mul_nonneg ((h.rows hk e).nonneg j i) (norm_nonneg _)
  change ‖inner ℂ (e j i) (T j p x)‖ ≤
    4 ^ k * (d ⟨j, i⟩ / D ⟨j, i⟩ ^ k) * ‖inner ℂ (e j i) (L j p x)‖
  rw [he, norm_mul, norm_pow, ← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  have hp := zero_lt_one.trans_le (h.one_le ⟨j, i⟩)
  rw [← mul_div_assoc, div_mul_eq_mul_div, one_le_div (by positivity), pow_mul]
  calc
    _ ≤ (4 * ‖z‖ ^ 2) ^ k := pow_le_pow_left₀ hp.le hz k
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hd) (by positivity)

/-- It suffices to know a single differentiation law on the test space.
The scalar may depend on the frequency, and inactive rows may depend on the test. -/
theorem rows_comparison_iterate {A Y : Type*} (Δ : Y → Y) (T : Y → ∀ j, A → E j →L[ℂ] E j)
    (f : Y) (hact : ∀ j i p, (∀ x, inner ℂ (e j i) (T f j p x) = 0) ∨
      (1 ≤ d ⟨j, i⟩ ∧ ∃ z : ℂ, D ⟨j, i⟩ ≤ 4 * ‖z‖ ^ 2 ∧
        ∀ g x, inner ℂ (e j i) (T (Δ g) j p x) = z * inner ℂ (e j i) (T g j p x))) :
    (h.rows hk e).Comparison (T f) (T (Δ^[2 * k] f)) := by
  apply h.rows_comparison hk e
  intro j i p
  rcases hact j i p with hzero | ⟨hd, z, hz, he⟩
  · exact Or.inl hzero
  refine Or.inr ⟨hd, z, hz, fun x => ?_⟩
  suffices ∀ m : ℕ, inner ℂ (e j i) (T (Δ^[m] f) j p x) =
      z ^ m * inner ℂ (e j i) (T f j p x) from this _
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', he, ih, pow_succ', mul_assoc]

end SpectralCounting

end Langlands.TraceFormula.TwistedDiscrete
