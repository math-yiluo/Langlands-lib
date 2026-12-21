import Langlands.TraceFormula.Ordinary.OutsideGrowth

/-! # Finite order is independent of finitely many Euler factors -/

noncomputable section
set_option autoImplicit false
open Filter Classical Set Langlands.GMFamily
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate

namespace EntireOfFiniteOrder
variable {f g : ℂ → ℂ}

theorem const (c : ℂ) : EntireOfFiniteOrder (fun _ => c) := by
  refine ⟨fun _ _ => analyticAt_const, ‖c‖, 0, norm_nonneg _, fun _ => ?_⟩
  rw [pow_zero, mul_one]
  linarith [Real.add_one_le_exp ‖c‖]

theorem add (hf : EntireOfFiniteOrder f) (hg : EntireOfFiniteOrder g) :
    EntireOfFiniteOrder (fun z => f z + g z) := by
  simpa only [zero_sub, sub_neg_eq_add] using hf.sub ((const 0).sub hg)

theorem pow (hf : EntireOfFiniteOrder f) (n : ℕ) : EntireOfFiniteOrder (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem eval (hf : EntireOfFiniteOrder f) (p : Polynomial ℂ) :
    EntireOfFiniteOrder (fun z => p.eval (f z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a => simpa only [Polynomial.eval_monomial] using (const a).mul (hf.pow n)

theorem exponential : EntireOfFiniteOrder Complex.exp := by
  refine ⟨fun _ _ => analyticAt_cexp, 1, 1, zero_le_one, fun z => ?_⟩
  rw [Complex.norm_exp, Real.exp_le_exp, one_mul, pow_one]
  exact (Complex.re_le_norm z).trans (le_add_of_nonneg_left zero_le_one)

theorem prod {V : Type*} (T : Finset V) (f : V → ℂ → ℂ)
    (h : ∀ v ∈ T, EntireOfFiniteOrder (f v)) : EntireOfFiniteOrder (fun z => ∏ v ∈ T, f v z) := by
  induction T using Finset.induction_on with
  | empty => simpa using const 1
  | @insert v T hv ih =>
    simp only [Finset.prod_insert hv]
    exact (h v (Finset.mem_insert_self ..)).mul (ih (fun w hw => h w (Finset.mem_insert_of_mem hw)))

end EntireOfFiniteOrder

theorem EulerBlock.finiteOrder (B : EulerBlock) :
    EntireOfFiniteOrder (fun z => B.denominator z 0) := by
  have h := (EntireOfFiniteOrder.exponential.affine 0 (-(Real.log B.q : ℂ))).eval B.poly
  simpa [EulerBlock.denominator, EulerBlock.argument_eq, mul_comm] using h

variable {V : Type*} {A : Set V} {B : V → EulerBlock}

namespace PartialL
variable {F G : PartialL}

/-- It suffices to have the cleared identity on punctured neighborhoods. -/
theorem finiteOrder_of_germ {P Q : ℂ → ℂ} (hp : EntireOfFiniteOrder P)
    (hq : EntireOfFiniteOrder Q) (hn : ∃ c, Q c ≠ 0)
    (he : ∀ z, ∀ᶠ w in 𝓝[≠] z, P w = F.value w * Q w) : F.FiniteOrder := by
  refine ⟨P, Q, hp, hq, hn, fun z hz => ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hp.1 z trivial).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hz.continuousAt.mul (hq.1 z trivial).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    (he z)

theorem FiniteOrder.congr (hf : F.FiniteOrder)
    (h : ∀ z, F.value =ᶠ[𝓝[≠] z] G.value) : G.FiniteOrder := by
  obtain ⟨P, Q, hp, hq, hn, he⟩ := hf
  refine finiteOrder_of_germ hp hq hn (fun z => ?_)
  filter_upwards [(F.mero z trivial).eventually_analyticAt, h z] with w hw heq
  rw [he w hw, heq]

/-- The entire multiplier for removing the places in `T`. -/
def depletionFactor (T : Finset V) (B : V → EulerBlock) (z : ℂ) : ℂ :=
  ∏ v ∈ T, (B v).denominator z 0

theorem finiteOrder_deplete_iff (F : PartialL) (T : Finset V) (B : V → EulerBlock) :
    (F.deplete T B).FiniteOrder ↔ F.FiniteOrder := by
  let H := depletionFactor T B
  have hH : EntireOfFiniteOrder H := EntireOfFiniteOrder.prod T
    (fun v z => (B v).denominator z 0) (fun v _ => (B v).finiteOrder)
  constructor
  · rintro ⟨P, Q, hp, hq, hn, he⟩
    have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v ∈ T, (B v).denominator z 0 ≠ 0 :=
      (eventually_all_finset T).mpr fun v _ => (B v).eventually_ne_complex
    have hnq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Q z ≠ 0 := by
      by_contra! h
      obtain ⟨c, hc⟩ := hn
      exact hc (hq.1.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (mem_univ _) h (mem_univ c))
    obtain ⟨c, hc, hnc⟩ := (hd.and hnq).exists
    refine finiteOrder_of_germ hp (hH.mul hq)
      ⟨c, mul_ne_zero (Finset.prod_ne_zero_iff.mpr hc) hnc⟩ (fun z => ?_)
    filter_upwards [((F.deplete T B).mero z trivial).eventually_analyticAt] with w hw
    rw [he w hw, ← mul_assoc]
    rfl
  · rintro ⟨P, Q, hp, hq, hn, he⟩
    refine finiteOrder_of_germ (hp.mul hH) hq hn (fun z => ?_)
    filter_upwards [(F.mero z trivial).eventually_analyticAt] with w hw
    change P w * H w = F.value w * H w * Q w
    rw [he w hw, mul_right_comm]

/-- Transfer growth to any continuation of the Euler product with additional
places omitted. -/
theorem finiteOrder_change_iff {T : Finset V} (hT : (T : Set V) ⊆ A)
    (hf : HasEulerProduct A B F.value)
    (hg : HasEulerProduct (A \ (T : Set V)) B G.value) : G.FiniteOrder ↔ F.FiniteOrder := by
  have h := (hf.deplete hT).germ hg (F.deplete T B).mero G.mero
  rw [← F.finiteOrder_deplete_iff T B]
  exact ⟨fun hG => hG.congr fun z => (h z).symm, fun hF => hF.congr h⟩

end PartialL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R P : Finset E} {a L : Submodule ℝ E}

/-- The finite-order estimate at the initial omitted set suffices for all its
finite enlargements, even with independently continued Euler products. -/
theorem change_of_initial_growth (T : Finset V) (b : V → E → EulerBlock) (F G : E → PartialL)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hT : (T : Set V) ⊆ A) (hb : ∀ β ∈ P, ∀ v ∈ T, (b v β).scale = (F β).scale)
    (hk : ∀ β ∈ P, (F β).scale = (G β).scale)
    (hF : ∀ β ∈ P, HasEulerProduct A (fun v => b v β) (F β).value)
    (hG : ∀ β ∈ P, HasEulerProduct (A \ (T : Set V)) (fun v => b v β) (G β).value)
    (hf : ∀ β ∈ P, (F β).FiniteOrder) (hL : L ∈ leviSpaces R a) :
    partialCoefficient R a P F L = combine R a (partialCoefficient R a P G)
      (finiteCoefficient T b R a P) L :=
  change_finiteOrder T b F G hR ha hP hT hb hk hF hG hf
    (fun β hβ => (PartialL.finiteOrder_change_iff hT (hF β hβ) (hG β hβ)).mpr (hf β hβ)) hL

/-- Direct construction of the enlarged coefficient by finite deletion. -/
theorem change_depleted (T : Finset V) (b : V → E → EulerBlock) (F : E → PartialL)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hb : ∀ β ∈ P, ∀ v ∈ T, (b v β).scale = (F β).scale)
    (hf : ∀ β ∈ P, (F β).FiniteOrder) (hL : L ∈ leviSpaces R a) :
    partialCoefficient R a P F L = combine R a (partialCoefficient R a P (depleted T b F))
      (finiteCoefficient T b R a P) L :=
  change_partial T b F hR ha hP hb (extends_partial hR ha hP hf)
    (extends_partial hR ha hP (fun β hβ =>
      ((F β).finiteOrder_deplete_iff T (fun v => b v β)).mpr (hf β hβ))) hL

end Langlands.TraceFormula.Ordinary.OutsideRatios
