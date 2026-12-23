import Langlands.TraceFormula.Ordinary.OutsideDepletion

/-! # Finite products and quotients of partial L-functions -/

noncomputable section
set_option autoImplicit false
open Filter Classical Set
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

variable {I : Type*} [Fintype I]

theorem EntireOfFiniteOrder.eventually_ne {P : ℂ → ℂ}
    (h : EntireOfFiniteOrder P) (hn : ∃ c, P c ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
  by_contra! he
  obtain ⟨c, hc⟩ := hn
  exact hc (h.1.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ _) he (mem_univ c))

namespace PartialL

/-- The product on the complex plane with a specified twist scale for its argument. -/
def product (k : ℝ) (hk : k ≠ 0) (f : I → PartialL) : PartialL where
  scale := k
  hs := hk
  value z := ∏ i, (f i).value z
  mero := MeromorphicOn.fun_prod (f := fun i => (f i).value) (fun i _ => (f i).mero)
  nontrivial := by
    refine ⟨0, ?_⟩
    filter_upwards [eventually_all.mpr (fun i => (f i).eventually_ne 0)] with z hz
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hz i

/-- Quotient on the complex plane with the numerator's twist scale. -/
def quotient (F G : PartialL) : PartialL where
  scale := F.scale
  hs := F.hs
  value z := F.value z / G.value z
  mero := F.mero.div G.mero
  nontrivial := by
    refine ⟨0, ?_⟩
    filter_upwards [F.eventually_ne 0, G.eventually_ne 0] with z hf hg
    exact div_ne_zero hf hg

theorem finiteOrder_product (k : ℝ) (hk : k ≠ 0) {f : I → PartialL}
    (h : ∀ i, (f i).FiniteOrder) : (product k hk f).FiniteOrder := by
  choose P Q hp hq hn he using h
  refine finiteOrder_of_germ (EntireOfFiniteOrder.prod Finset.univ P (fun i _ => hp i))
    (EntireOfFiniteOrder.prod Finset.univ Q (fun i _ => hq i)) ?_ (fun z => ?_)
  · obtain ⟨w, hw⟩ := (eventually_all.mpr (fun i => (hq i).eventually_ne (hn i) 0)).exists
    exact ⟨w, Finset.prod_ne_zero_iff.mpr fun i _ => hw i⟩
  · filter_upwards [eventually_all.mpr (fun i => ((f i).mero z trivial).eventually_analyticAt)]
      with w hw
    change ∏ i, P i w = (∏ i, (f i).value w) * ∏ i, Q i w
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => he i w (hw i)

theorem FiniteOrder.quotient {F G : PartialL} (hf : F.FiniteOrder) (hg : G.FiniteOrder) :
    (F.quotient G).FiniteOrder := by
  obtain ⟨P, Q, hp, hq, hn, he⟩ := hf
  obtain ⟨R, S, hr, hs, hm, hd⟩ := hg
  refine finiteOrder_of_germ (hp.mul hs) (hq.mul hr) ?_ (fun z => ?_)
  · obtain ⟨w, hw, hw', ha, hg⟩ := ((hq.eventually_ne hn 0).and ((hs.eventually_ne hm 0).and
      (((G.mero 0 trivial).eventually_analyticAt).and (G.eventually_ne 0)))).exists
    refine ⟨w, mul_ne_zero hw ?_⟩
    rw [hd w ha]
    exact mul_ne_zero hg hw'
  · filter_upwards [(F.mero z trivial).eventually_analyticAt,
      (G.mero z trivial).eventually_analyticAt, G.eventually_ne z] with w hw hw' hne
    change P w * S w = F.value w / G.value w * (Q w * R w)
    rw [he w hw, hd w hw']
    field_simp

end PartialL

namespace HasEulerProduct
variable {V : Type*} {A : Set V}

/-- A factorization of each included polynomial gives the product of the continuations. -/
theorem product {B : I → V → EulerBlock} {C : V → EulerBlock} {f : I → PartialL}
    (k : ℝ) (hk : k ≠ 0) (h : ∀ i, HasEulerProduct A (B i) (f i).value)
    (hq : ∀ i, ∀ v ∈ A, (B i v).q = (C v).q)
    (he : ∀ v ∈ A, (C v).poly = ∏ i, (B i v).poly) :
    HasEulerProduct A C (PartialL.product k hk f).value := by
  choose σ hσ using h
  obtain ⟨a, ha⟩ := (Set.finite_range σ).bddAbove
  refine ⟨a, fun s hs => ?_⟩
  have hprod := fun i => hσ i s (lt_of_le_of_lt (ha (Set.mem_range_self i)) hs)
  refine ⟨(hasProd_prod (s := Finset.univ) (f := fun i => A.mulIndicator fun v =>
    (B i v).factor s 0) (a := fun i => (f i).value s) (fun i _ => (hprod i).1)).congr_fun
    (fun v => ?_), Finset.prod_ne_zero_iff.mpr fun i _ => (hprod i).2⟩
  by_cases hv : v ∈ A
  · simp only [Set.mulIndicator_of_mem hv, EulerBlock.factor, EulerBlock.denominator, he v hv,
      Polynomial.eval_prod, Finset.prod_inv_distrib]
    simp [EulerBlock.argument_eq, hq _ v hv]
  · simp [hv]

/-- Cancel a common local polynomial. Nonzero Euler products ensure the validity of
the cancellation throughout a common half-plane. -/
theorem quotient {B C D : V → EulerBlock} {F G : PartialL}
    (hf : HasEulerProduct A B F.value) (hg : HasEulerProduct A C G.value)
    (hb : ∀ v ∈ A, (B v).q = (D v).q) (hc : ∀ v ∈ A, (C v).q = (D v).q)
    (he : ∀ v ∈ A, (B v).poly = (D v).poly * (C v).poly) :
    HasEulerProduct A D (F.quotient G).value := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hB⟩ := hg
  refine ⟨max a b, fun s hs => ?_⟩
  obtain ⟨hp, hn⟩ := ha s (max_lt_iff.mp hs).1
  obtain ⟨hp', hn'⟩ := hB s (max_lt_iff.mp hs).2
  refine ⟨?_, div_ne_zero hn hn'⟩
  change HasProd _ (F.value s / G.value s)
  rw [div_eq_mul_inv]
  refine (hp.mul (hp'.inv₀ hn')).congr_fun fun v => ?_
  by_cases hv : v ∈ A
  · have hne : (C v).factor s 0 ≠ 0 := fun heq =>
      hn' (hp'.unique (hasProd_zero_of_exists_eq_zero ⟨v, by
        rw [Set.mulIndicator_of_mem hv, heq]⟩))
    have hfac : (B v).factor s 0 = (D v).factor s 0 * (C v).factor s 0 := by
      simp [EulerBlock.factor, EulerBlock.denominator, EulerBlock.argument_eq,
        he v hv, hb v hv, hc v hv]
      exact mul_comm _ _
    simp only [Set.mulIndicator_of_mem hv, hfac, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  · simp [hv]

end HasEulerProduct
end Langlands.TraceFormula.Ordinary.OutsideRatios
