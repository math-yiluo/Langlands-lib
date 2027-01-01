import Langlands.TraceFormula.TruncationPolynomial
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

open MeasureTheory

namespace Langlands.TraceFormula.Truncation

open Global

variable {ι E X : Type*} [AddCommGroup E]

/-- A sequence of sums with independent translation steps for the summands.
No summand is required to be integrable. -/
def TranslatedSum (s : Finset ι) (g : ℕ → E → ℂ) : Prop :=
  ∃ f : ι → ℕ → E → ℂ, (∀ n x, g n x = ∑ i ∈ s, f i n x) ∧
    ∀ i ∈ s, ∃ z : E, ∀ n x, f i (n + 1) (x + z) = f i n x

variable {s : Finset ι} {g : ℕ → E → ℂ}

namespace TranslatedSum

theorem difference [DecidableEq ι] {i : ι} (hi : i ∉ s)
    (h : TranslatedSum (insert i s) g) :
    ∃ z : E, TranslatedSum s (fun n x => g (n + 1) (x + z) - g n x) := by
  obtain ⟨f,hg,hf⟩ := h
  obtain ⟨z,hz⟩ := hf i (Finset.mem_insert_self i s)
  refine ⟨z,fun j n x => f j (n + 1) (x + z) - f j n x,?_,?_⟩
  · intro n x
    simp only [hg,Finset.sum_insert hi,hz,add_sub_add_left_eq_sub,
      Finset.sum_sub_distrib]
  · intro j hj
    obtain ⟨w,hw⟩ := hf j (Finset.mem_insert_of_mem hj)
    exact ⟨w,fun n x => by simp only [add_right_comm x w z,hw]⟩

theorem recover (h : TranslatedSum s g) (P : (E → ℂ) → Prop) (hz : P 0)
    (hs : ∀ f f', P f → P f' → P (fun x => f x - f' x))
    (ht : ∀ f, P f → ∀ z, P (fun x => f (x + z)))
    (hp : ∀ n : ℕ, P (g (n + 1))) : P (g 0) := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
    obtain ⟨_,hg,_⟩ := h
    rwa [show g 0 = 0 by ext x; simp [hg]]
  | @insert i s hi ih =>
    obtain ⟨z,hz'⟩ := h.difference hi
    have hd := ih hz' (fun n => hs _ _ (ht _ (hp (n + 1)) z) (hp n))
    simpa only [sub_sub_cancel] using hs _ _ (ht _ (hp 0) z) hd

theorem integrable [MeasurableSpace E] [MeasurableAdd E] {μ : Measure E}
    [μ.IsAddRightInvariant] (h : TranslatedSum s g)
    (hg : ∀ n : ℕ, Integrable (g (n + 1)) μ) : Integrable (g 0) μ :=
  h.recover (fun f => Integrable f μ) (integrable_zero E ℂ μ)
    (fun _ _ hf hf' => hf.sub hf') (fun _ hf z => hf.comp_add_right z) hg

end TranslatedSum

theorem extrapolate_zero (d : ℕ) : extrapolate d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [extrapolate,sub_self,ih]

theorem extrapolate_mul (d : ℕ) (f : ℕ → ℂ) (a : ℂ) :
    extrapolate d (fun n => f n * a) = extrapolate d f * a := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [extrapolate,← sub_mul,ih]

theorem extrapolate_const_mul (d : ℕ) (f : ℕ → ℂ) (a : ℂ) :
    extrapolate d (fun n => a * f n) = a * extrapolate d f := by
  simp only [mul_comm a,extrapolate_mul]

theorem TranslatedSum.extrapolate_integral [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] (h : TranslatedSum s g)
    (hg : ∀ n : ℕ, Integrable (g (n + 1)) μ) {d : ℕ} (hd : s.card ≤ d) :
    extrapolate d (fun n => ∫ x, g (n + 1) x ∂μ) = ∫ x, g 0 x ∂μ := by
  classical
  induction s using Finset.induction_on generalizing g d with
  | empty =>
    obtain ⟨_,he,_⟩ := h
    simp only [he,Finset.sum_empty,integral_zero,extrapolate_zero]
  | @insert i s hi ih =>
    have h₀ := h.integrable hg
    obtain ⟨z,hz⟩ := h.difference hi
    rw [Finset.card_insert_of_notMem hi] at hd
    cases d with
    | zero => omega
    | succ d =>
      have he := ih hz (fun n => ((hg (n + 1)).comp_add_right z).sub (hg n))
        (Nat.le_of_succ_le_succ hd)
      simp only [integral_sub ((hg _).comp_add_right z) (hg _),
        integral_sub ((hg 0).comp_add_right z) h₀,integral_add_right_eq_self] at he
      rw [extrapolate,he,sub_sub_cancel]

theorem integral_extrapolate [MeasurableSpace X] {μ : Measure X} (d : ℕ)
    {f : ℕ → X → ℂ} (hf : ∀ n, Integrable (f n) μ) :
    Integrable (fun x => extrapolate d (fun n => f n x)) μ ∧
    (∫ x, extrapolate d (fun n => f n x) ∂μ) = extrapolate d (fun n => ∫ x, f n x ∂μ) := by
  induction d generalizing f with
  | zero => exact ⟨hf 0,rfl⟩
  | succ d ih =>
    obtain ⟨hi,he⟩ := ih (f := fun n x => f (n + 1) x - f n x)
      (fun n => (hf (n + 1)).sub (hf n))
    refine ⟨(hf 0).sub hi,?_⟩
    simp only [extrapolate,integral_sub (hf 0) hi,he,integral_sub (hf _) (hf _)]

theorem integral_of_extrapolate [MeasurableSpace X] {μ : Measure X} [Module ℝ E]
    {d r : ℕ} {p : E → ℂ} (hp : p ∈ polynomialFunctions E r) (hr : r ≤ d) (t u : E)
    {f : E → X → ℂ} (hi : ∀ n : ℕ, Integrable (f (t + (n + 1) • u)) μ)
    (he : ∀ n : ℕ, p (t + (n + 1) • u) = ∫ x, f (t + (n + 1) • u) x ∂μ)
    (hs : ∀ x, extrapolate d (fun n => f (t + (n + 1) • u) x) = f t x) :
    Integrable (f t) μ ∧ p t = ∫ x, f t x ∂μ := by
  have hle : polynomialFunctions E r ≤ polynomialFunctions E d := by
    refine Submodule.span_mono ?_
    rintro a ⟨k,hk,ℓ,rfl⟩
    exact ⟨k,hk.trans hr,ℓ,rfl⟩
  obtain ⟨h₁,h₂⟩ := integral_extrapolate d (f := fun n => f (t + (n + 1) • u)) hi
  simp only [hs] at h₁ h₂
  exact ⟨h₁,(extrapolate_eq (hle hp) t u _ (fun n _ => (he n).symm)).symm.trans h₂.symm⟩

end Langlands.TraceFormula.Truncation
