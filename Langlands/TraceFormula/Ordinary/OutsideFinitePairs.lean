import Langlands.TraceFormula.Ordinary.OutsideUnordered
import Langlands.TraceFormula.Ordinary.OutsideQuotient

/-! Finite Euler products and descent of the correction for an enlargement of places. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Filter Langlands.GMFamily
open scoped Topology ComplexConjugate RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate

variable {V : Type*} (T : Finset V)

namespace PartialL

variable (B : V → EulerBlock) (k : ℝ) (hk : k ≠ 0)

theorem depletionFactor_order : EntireOfFiniteOrder (depletionFactor T B) :=
  EntireOfFiniteOrder.prod T (fun v z => (B v).denominator z 0) (fun v _ => (B v).finiteOrder)

theorem depletionFactor_nontrivial : ∃ c, depletionFactor T B c ≠ 0 := by
  obtain ⟨c, hc⟩ := ((eventually_all_finset T).mpr
    (fun v _ => (B v).eventually_ne_complex)).exists
  exact ⟨c, Finset.prod_ne_zero_iff.mpr hc⟩

/-- The partial L-function containing just the factors in `T`. -/
def finiteEuler : PartialL where
  scale := k
  hs := hk
  value z := (depletionFactor T B z)⁻¹
  mero z _ := ((depletionFactor_order T B).1 z trivial).meromorphicAt.inv
  nontrivial := ⟨0, ((depletionFactor_order T B).eventually_ne
    (depletionFactor_nontrivial T B) 0).mono fun _ hw => inv_ne_zero hw⟩

theorem finiteEuler_order : (finiteEuler T B k hk).FiniteOrder := by
  refine finiteOrder_of_germ (EntireOfFiniteOrder.const 1) (depletionFactor_order T B)
    (depletionFactor_nontrivial T B) (fun z => ?_)
  filter_upwards [(depletionFactor_order T B).eventually_ne
    (depletionFactor_nontrivial T B) z] with w hw
  exact (inv_mul_cancel₀ hw).symm

theorem finiteEuler_value (z : ℂ) :
    (finiteEuler T B k hk).value z = ∏ v ∈ T, (B v).factor z 0 := by
  simp only [finiteEuler, depletionFactor, EulerBlock.factor, Finset.prod_inv_distrib]

theorem finiteEuler_ratio (hs : ∀ v ∈ T, (B v).scale = k) (t : ℝ) :
    (finiteEuler T B k hk).ratio t = ∏ v ∈ T, (B v).ratio t := by
  have he (s : ℂ) : (finiteEuler T B k hk).value ((finiteEuler T B k hk).line s t) =
      ∏ v ∈ T, (B v).factor s t := by
    rw [finiteEuler_value]
    refine Finset.prod_congr rfl fun v hv => ?_
    simp [EulerBlock.factor, EulerBlock.denominator, EulerBlock.argument_eq, hs v hv,
      line, finiteEuler]
  rw [ratio, he 0, he 1, ← Finset.prod_div_distrib]
  rfl

theorem finiteEuler_symmetric (z : ℂ) :
    (finiteEuler T B k hk).symmetricValue z = ∏ v ∈ T, (B v).paired z := by
  change (finiteEuler T B k hk).value z * conj ((finiteEuler T B k hk).value (conj z)) = _
  rw [finiteEuler_value, finiteEuler_value, map_prod, ← Finset.prod_mul_distrib]
  rfl

end PartialL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R P : Finset E} {a L : Submodule ℝ E}
  (B C : V → E → EulerBlock) (k : E → ℝ) (hk : ∀ β, k β ≠ 0)

theorem finiteCoefficient_eq_partial (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hL : L ∈ leviSpaces R a)
    (hs : ∀ β ∈ P, ∀ v ∈ T, (B v β).scale = k β) :
    finiteCoefficient T B R a P L = partialCoefficient R a P
      (fun β => PartialL.finiteEuler T (fun v => B v β) (k β) (hk β)) L := by
  let f := fun β => PartialL.finiteEuler T (fun v => B v β) (k β) (hk β)
  let D := fun β => finiteDomain T B β ∩ (f β).domain
  have hd (β : E) (_ : β ∈ R) : IsOpen (D β) ∧ Dense (D β) :=
    ⟨(finiteDomain_open_dense T B β).1.inter (f β).open_domain,
      (finiteDomain_open_dense T B β).2.inter_of_isOpen_left (f β).dense_domain
        (finiteDomain_open_dense T B β).1⟩
  obtain ⟨ab, eb⟩ := extends_finite T B hR ha hP L hL
  obtain ⟨af, ef⟩ := extends_partial (F := f) hR ha hP
    (fun β _ => PartialL.finiteEuler_order T (fun v => B v β) _ _) L hL
  have eq : Set.EqOn (finiteCoefficient T B R a P L) (partialCoefficient R a P f L)
      (regularSet R a D L) := by
    intro x hx
    rw [← eb (fun β hβ hn hu => (hx β hβ hn hu).1), ← ef (fun β hβ hn hu => (hx β hβ hn hu).2)]
    refine raw_congr hP ((mem_leviSpaces_iff hR ha L).mp hL).1 (fun β hβ => (hd β hβ).1)
      (fun β hβ t _ => ?_) hx
    have he := PartialL.finiteEuler_ratio T (fun v => B v β) _ (hk β) (hs β hβ) t
    exact ⟨he.symm, by simp only [Factors.prod, unramified, partialRatios, f, he, map_prod]⟩
  exact funext fun x => eq.closure ab.1.continuous af.1.continuous (dense_regularSet hd a L x)

include hk in
/-- At zero, the correction only uses the paired factors at the added places. -/
theorem finiteCoefficient_paired_zero (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hL : L ∈ leviSpaces R a)
    (hs : ∀ β ∈ P, ∀ v ∈ T, (B v β).scale = k β)
    (ht : ∀ β ∈ P, ∀ v ∈ T, (C v β).scale = k β)
    (he : ∀ β ∈ P, ∀ v ∈ T, ∀ z, (B v β).paired z = (C v β).paired z) :
    finiteCoefficient T B R a P L 0 = finiteCoefficient T C R a P L 0 := by
  rw [finiteCoefficient_eq_partial T B k hk hR ha hP hL hs,
    finiteCoefficient_eq_partial T C k hk hR ha hP hL ht]
  unfold partialCoefficient polynomial
  refine Finset.sum_congr rfl fun J hJ => congrArg (· * _) (Finset.prod_congr rfl fun β hβ => ?_)
  have hb := (Finset.mem_inter.mp ((Finset.mem_powerset.mp hJ) hβ)).1
  rw [show coord a ((0 : ↥(a ⊓ Lᗮ)) : E) β = 0 by simp [coord]]
  refine PartialL.slope_eq_of_symmetric (PartialL.finiteEuler_order T (fun v => B v β) _ (hk β))
    (PartialL.finiteEuler_order T (fun v => C v β) _ (hk β)) rfl (fun _ => ?_) _
  refine Eventually.of_forall fun z => ?_
  rw [PartialL.finiteEuler_symmetric, PartialL.finiteEuler_symmetric]
  exact Finset.prod_congr rfl fun v hv => he β hb v hv z

end Langlands.TraceFormula.Ordinary.OutsideRatios
