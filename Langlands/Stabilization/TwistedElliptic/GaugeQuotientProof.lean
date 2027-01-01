import Langlands.Stabilization.TwistedElliptic.GaugeIntegration

/-! # Additivity of logarithmic gauge factors in a quotient sequence -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Global Adelic AdelicGroupPoints TraceDensity
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace GaugeQuotient

variable {F : Type u} [Field F] [NumberField F]
  {K B H A : GroupScheme (Spec (CommRingCat.of F))} {k h d : ℕ}

/-- The product formula here is eventually an exact equality. -/
theorem eventually_gram {q : F} (hq : q ≠ 0) :
    ∀ᶠ s : Finset (Place F) in atTop, ∏ p ∈ s, gramFactor q p = 1 := by
  classical
  have h : ∀ᶠ p : Place F in cofinite, gramFactor q p = 1 := by
    apply eventually_place_of_finite F
    have hfin : ∀ᶠ v : FinitePlace F in cofinite, ‖finiteProjection F v (diagonal F q)‖ = 1 :=
      eventually_cofinite.mpr (AdelicSiegelFactors.hasFiniteMulSupport_norm_finiteProjection_diagonal F hq)
    filter_upwards [hfin] with v hv
    rw [gramFactor, rationalModulus, hv, Real.sqrt_one]
  have hf := eventually_cofinite.mp h
  filter_upwards [eventually_ge_atTop hf.toFinset] with s hs
  have hs' : HasProd (gramFactor q) (∏ p ∈ s, gramFactor q p) :=
    hasProd_prod_of_ne_finset_one fun p hp =>
      Classical.byContradiction fun hn => hp (hs (hf.mem_toFinset.mpr hn))
  exact hs'.unique (hasProd_gramFactor hq)

theorem unit_pos (p : Place F) (d : ℕ) : 0 < gaugeBall p d 1 := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    have := (ChartField.infinitePlace w).1
    exact ball_pos w.Completion d one_pos
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    have := (ChartField.finitePlace v).1
    exact ball_pos (FiniteCompletion F v) d one_pos

def reference (s : Finset (Place F)) (d : ℕ) (r : ℝ) :=
  ∏ p ∈ s, gaugeBall p d r / gaugeBall p d 1

theorem reference_mul (s : Finset (Place F)) (k h : ℕ) {r : ℝ} (hr : 0 < r) :
    reference s (k+h) r = reference s k r * reference s h r := by
  unfold reference
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    have := (ChartField.infinitePlace w).1
    exact ball_mul w.Completion k h hr
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    have := (ChartField.finitePlace v).1
    exact ball_mul (FiniteCompletion F v) k h hr

def coefficient (l : GaugeLevel A d) (x : ℝ) (s : Finset (Place F)) :=
  x / l.volume s * ∏ p ∈ s, gaugeBall p d 1

theorem coefficient_pos (l : GaugeLevel A d) {x : ℝ} (hx : 0 < x) (s : Finset (Place F)) :
    0 < coefficient l x s :=
  mul_pos (div_pos hx (l.volume_pos s)) (Finset.prod_pos fun p _ => unit_pos p d)

theorem log_coefficient (l : GaugeLevel A d) {x : ℝ} (hx : 0 < x) (s : Finset (Place F)) :
    l.logFactor x s = -Real.log (coefficient l x s) := by
  have hp : 0 < ∏ p ∈ s, gaugeBall p d 1 := Finset.prod_pos fun p _ => unit_pos p d
  rw [GaugeLevel.logFactor, coefficient, Real.log_mul (div_pos hx (l.volume_pos s)).ne' hp.ne',
    Real.log_div hx.ne' (l.volume_pos s).ne', Real.log_prod (fun p _ => (unit_pos p d).ne')]
  ring

/-- Normalize by the product of *relative* ball masses. -/
theorem patch_limit [IsAffine A.X.left] (s : Finset (Place F)) (l : GaugeLevel A d)
    {da : AdelicMeasure A} {x : ℝ} (ha : IsCovolume da x)
    (U : ∀ p, ℝ → Set (PlaceGroupPoints F A p)) (a : Place F → ℝ)
    (ht : ∀ p, Tendsto (fun r => mass l p (U p r) / gaugeBall p d r) (𝓝[>] 0) (𝓝 (a p))) :
    Tendsto (fun r => (da (patch s l (fun p => U p r))).toReal / reference s d r)
      (𝓝[>] 0) (𝓝 (coefficient l x s * ∏ p ∈ s, a p)) := by
  have h := tendsto_finsetProd (a := a) (f := fun p r => mass l p (U p r) / gaugeBall p d r)
    s (fun p _ => ht p)
  refine (h.const_mul (coefficient l x s)).congr fun r => ?_
  rw [patch_mass _ _ _ ha, coefficient, reference, Finset.prod_div_distrib, Finset.prod_div_distrib]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

section
variable [IsAffine K.X.left] [IsAffine B.X.left] [IsAffine H.X.left]
    {i : K ⟶ B} {π : B ⟶ H} {dk : AdelicMeasure K} {db : AdelicMeasure B} {dh : AdelicMeasure H}
    {x y z : ℝ}

theorem log_eq (hπ : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π)
    (hk : IsCovolume dk x) (hb : IsCovolume db y) (hh : IsCovolume dh z)
    (hint : QuotientIntegrates i π dk db dh)
    (l : GaugeLevel K k) (m : GaugeLevel B (k+h)) (n : GaugeLevel H h)
    {q : F} (ht : ∀ p, Tests i π l m n p q) (s : Finset (Place F))
    (hout : Fibres (awayKernelMap F s i) (awayKernelMap F s π)
      (Subtype.val ⁻¹' l.K) (Subtype.val ⁻¹' m.K) (Subtype.val ⁻¹' n.K))
    (hq : ∏ p ∈ s, factor m q p = 1) :
    m.logFactor y s = l.logFactor x s + n.logFactor z s := by
  classical
  unfold Tests at ht
  choose U V W ho hu hv hw using ht
  have tK := patch_limit s l hk U (fun _ => 1) hu
  have tB := patch_limit s m hb V (factor m q) hv
  have tH := patch_limit s n hh W (fun _ => 1) hw
  simp only [Finset.prod_const_one, mul_one, hq] at tK tB tH
  have he : coefficient m y s = coefficient l x s * coefficient n z s := by
    apply tendsto_nhds_unique tB
    refine (tK.mul tH).congr' ?_
    have htest : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ s,
        IsOpen (U p r) ∧ IsOpen (V p r) ∧ IsOpen (W p r) ∧
        Fibres (K.affinePointsTarget i (placeCompletion F p))
          (B.affinePointsTarget π (placeCompletion F p)) (U p r) (V p r) (W p r) :=
      (eventually_all_finset s).mpr fun p _ => ho p
    filter_upwards [htest, self_mem_nhdsWithin] with r hr hr0
    have hmass := integrate l.reductive hk.1 hπ hint
      (measurable_patch s l (U := fun p => U p r) (fun p hp => (hr p hp).1))
      (measurable_patch s m (U := fun p => V p r) (fun p hp => (hr p hp).2.1))
      (measurable_patch s n (U := fun p => W p r) (fun p hp => (hr p hp).2.2.1))
      (patch_fibres s i π l m n hout (fun p hp => (hr p hp).2.2.2))
    simp only [hmass, reference_mul s k h (show 0 < r from hr0), div_mul_div_comm]
  rw [log_coefficient _ hb.2.1, log_coefficient _ hk.2.1, log_coefficient _ hh.2.1, he,
    Real.log_mul (coefficient_pos l hk.2.1 s).ne' (coefficient_pos n hh.2.1 s).ne', neg_add]
end
end GaugeQuotient

open GaugeQuotient

/-- The dimension and the logarithmic gauge factors add along the full kernel. -/
theorem gaugeQuotient : GaugeQuotientStatement.{u} := by
  intro F _ _ K B H i π hi hπ dk db dh x y z hk hb hh hint k b h l m n
  have := l.reductive.smooth
  have := m.reductive.smooth
  have := n.reductive.smooth
  have := l.reductive.isAffineHom
  have := m.reductive.isAffineHom
  have := n.reductive.isAffineHom
  have : IsAffine K.X.left := isAffine_of_isAffineHom K.X.hom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨a,ha⟩ := l.basis
  obtain ⟨c,hc⟩ := n.basis
  obtain ⟨w,h1,h2⟩ := adapted i π hi hπ l.reductive.smooth a c
  have hd : b = k + h := by
    obtain ⟨v,_⟩ := m.basis
    simpa using (Module.finrank_eq_card_basis v).symm.trans (Module.finrank_eq_card_basis w)
  subst b
  refine ⟨rfl, ?_⟩
  have hq := gramOf_det_ne_zero m.ρ m.reductive m.closed w
  have ht := tests i π l m n hi hπ a w c ha hc h1 h2
  filter_upwards [outside_fibres i π hi hπ l m n, eventually_gram hq,
    eventually_gram m.det_ne_zero] with s hout hq' hm
  apply log_eq hπ hk hb hh hint l m n ht s hout
  unfold factor
  rw [Finset.prod_div_distrib, hq', hm, div_one]

end Langlands.Stabilization.TwistedElliptic
