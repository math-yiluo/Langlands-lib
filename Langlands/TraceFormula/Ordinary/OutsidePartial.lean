import Langlands.TraceFormula.Ordinary.OutsideEuler

/-! # Meromorphic partial L-functions and omission of unramified places -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical
open scoped Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate

/-- Meromorphic input for one root, with the conversion from the real root
coordinate to the imaginary twist. The last condition rules out the zero germ. -/
structure PartialL where
  scale : ℝ
  hs : scale ≠ 0
  value : ℂ → ℂ
  mero : MeromorphicOn value Set.univ
  nontrivial : ∃ z, ∀ᶠ w in 𝓝[≠] z, value w ≠ 0

namespace PartialL
variable (F : PartialL)

def line (s : ℂ) (t : ℝ) : ℂ := s + Complex.I * F.scale * t

theorem analytic_line (s : ℂ) (t : ℝ) : AnalyticAt ℝ (F.line s) t :=
  analyticAt_const.add (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _))

theorem tendsto_line (s : ℂ) (t : ℝ) : Tendsto (F.line s) (𝓝[≠] t) (𝓝[≠] F.line s t) := by
  have h := ((((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * F.scale)).const_add s)
  exact h.tendsto_nhdsNE (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr F.hs)) (by simp))

theorem eventually_ne (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, F.value w ≠ 0 := by
  obtain ⟨y, hy⟩ := F.nontrivial
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (F.mero z trivial)).mp
    (F.mero.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ y) (Set.mem_univ z)
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (F.mero y trivial)).mpr hy))

def good (s : ℂ) : Set ℝ :=
  {t | AnalyticAt ℂ F.value (F.line s t) ∧ F.value (F.line s t) ≠ 0}

theorem open_good (s : ℂ) : IsOpen (F.good s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨ha, hn⟩
  exact (F.analytic_line s t).continuousAt.tendsto.eventually
    (ha.eventually_analyticAt.and (ha.continuousAt.eventually_ne hn))

theorem eventually_good (s : ℂ) (t : ℝ) : ∀ᶠ u in 𝓝[≠] t, u ∈ F.good s :=
  (F.tendsto_line s t).eventually
    ((F.mero (F.line s t) trivial).eventually_analyticAt.and (F.eventually_ne _))

def domain := F.good 0 ∩ F.good 1

theorem open_domain : IsOpen F.domain := (F.open_good 0).inter (F.open_good 1)

theorem dense_domain : Dense F.domain := by
  intro t
  rw [mem_closure_iff_frequently]
  have h : ∀ᶠ u in 𝓝[≠] t, u ∈ F.domain := (F.eventually_good 0 t).and (F.eventually_good 1 t)
  exact h.frequently.filter_mono nhdsWithin_le_nhds

/-- The normalizing ratio at an imaginary twist. -/
def ratio (t : ℝ) : ℂ := F.value (F.line 0 t) / F.value (F.line 1 t)

theorem analytic_ratio {t : ℝ} (ht : t ∈ F.domain) : AnalyticAt ℝ F.ratio t ∧ F.ratio t ≠ 0 := by
  have h (s : ℂ) (hs : t ∈ F.good s) : AnalyticAt ℝ (fun u => F.value (F.line s u)) t :=
    (hs.1.restrictScalars (𝕜 := ℝ)).comp (F.analytic_line s t)
  exact ⟨(h 0 ht.1).div (h 1 ht.2) ht.2.2, div_ne_zero ht.1.2 ht.2.2⟩

end PartialL

namespace EulerBlock
variable (B : EulerBlock)

theorem analytic_complex (z : ℂ) : AnalyticAt ℂ (fun w => B.denominator w 0) z := by
  have h : AnalyticAt ℂ (fun w => B.argument w 0) z := by
    unfold argument
    exact analyticAt_cexp.comp (((analyticAt_id.neg).mul analyticAt_const).add analyticAt_const)
  exact h.aeval_polynomial B.poly

theorem eventually_ne_complex : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.denominator z 0 ≠ 0 := by
  rcases (B.analytic_complex 0).eventually_eq_zero_or_eventually_ne_zero with h | h
  · let φ : ℝ → ℂ := fun t => Complex.I * B.scale * t
    have hd : Tendsto φ (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous φ := by unfold φ; fun_prop
      simpa [φ] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    obtain ⟨u, hu, hn⟩ := ((hd.eventually h).and (B.eventually_nonzero 0 0)).exists
    exact False.elim (hn (by simpa [φ, denominator, argument_eq] using hu))
  · exact h

end EulerBlock

variable {V E : Type*} {P : Finset E}

namespace PartialL
variable (F : PartialL) (T : Finset V) (B : V → EulerBlock)

/-- Omit the Euler factors at the places in `T`. -/
def deplete : PartialL where
  scale := F.scale
  hs := F.hs
  value z := F.value z * ∏ v ∈ T, (B v).denominator z 0
  mero z hz := (F.mero z hz).mul (T.analyticAt_fun_prod
    (f := fun v w => (B v).denominator w 0) (fun v _ => (B v).analytic_complex z)).meromorphicAt
  nontrivial := by
    have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v ∈ T, (B v).denominator z 0 ≠ 0 :=
      (eventually_all_finset T).mpr fun v _ => (B v).eventually_ne_complex
    refine ⟨0, ?_⟩
    filter_upwards [F.eventually_ne 0, h] with z hz hv
    exact mul_ne_zero hz (Finset.prod_ne_zero_iff.mpr hv)

/-- Deleting finitely many places divides the normalizing ratio by their product. -/
theorem ratio_deplete (hB : ∀ v ∈ T, (B v).scale = F.scale) (t : ℝ) :
    (F.deplete T B).ratio t = F.ratio t / ∏ v ∈ T, (B v).ratio t := by
  have he (s : ℂ) : (∏ v ∈ T, (B v).denominator (F.line s t) 0) =
      ∏ v ∈ T, (B v).denominator s t := by
    refine Finset.prod_congr rfl fun v hv => ?_
    simp [EulerBlock.denominator, EulerBlock.argument_eq, hB v hv, line]
  change (F.value (F.line 0 t) * ∏ v ∈ T, (B v).denominator (F.line 0 t) 0) /
    (F.value (F.line 1 t) * ∏ v ∈ T, (B v).denominator (F.line 1 t) 0) = _
  rw [he 0, he 1]
  simp only [EulerBlock.ratio_eq, Finset.prod_div_distrib]
  simp only [ratio, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

end PartialL

/-- Pair the ratio with its complex conjugate for the opposite root. -/
def partialRatios (F : E → PartialL) : Factors E :=
  ⟨fun β => (F β).ratio, fun β t => conj ((F β).ratio t)⟩

theorem regular_partial (F : E → PartialL) :
    Regular P (fun β => (F β).domain) (partialRatios F) := by
  intro β _ t ht
  obtain ⟨ha, hn⟩ := (F β).analytic_ratio ht
  exact ⟨ha.differentiableAt, hn,
    ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp ha).differentiableAt,
    (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hn⟩

variable (T : Finset V) (B : V → E → EulerBlock) (F : E → PartialL)

/-- The new family of partial L-functions after enlarging the omitted set. -/
def depleted (β : E) : PartialL := (F β).deplete T (fun v => B v β)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E} {p q : Coefficients a}

/-- Change of omitted places for continued coefficients of partial L-ratios.
The scale compatibility is only needed on the chosen positive roots. -/
theorem change_partial (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hB : ∀ β ∈ P, ∀ v ∈ T, (B v β).scale = (F β).scale)
    (hp : Extends R a (fun β => (F β).domain) (raw R a P (partialRatios F)) p)
    (hq : Extends R a (fun β => (depleted T B F β).domain)
      (raw R a P (partialRatios (depleted T B F))) q)
    {L : Submodule ℝ E} (hL : L ∈ leviSpaces R a) :
    p L = combine R a q (finiteCoefficient T B R a P) L := by
  refine change_unramified T B hR ha hP (D' := fun β => (depleted T B F β).domain)
    (fun β _ => ⟨(F β).open_domain, (F β).dense_domain⟩)
    (fun β _ => ⟨(depleted T B F β).open_domain, (depleted T B F β).dense_domain⟩)
    (regular_partial F) hp ?_ hL
  intro W hW
  refine ⟨(hq W hW).1, Set.EqOn.trans (raw_congr hP ((mem_leviSpaces_iff hR ha W).mp hW).1
    (fun β _ => (depleted T B F β).open_domain) ?_) (hq W hW).2⟩
  intro β hβ t _
  have he := (F β).ratio_deplete T (fun v => B v β) (hB β hβ) t
  refine ⟨he.symm, ?_⟩
  simpa only [Factors.remove, Factors.prod, partialRatios, unramified, depleted,
    map_div₀, map_prod] using congrArg (starRingEnd ℂ) he.symm

end Langlands.TraceFormula.Ordinary.OutsideRatios
