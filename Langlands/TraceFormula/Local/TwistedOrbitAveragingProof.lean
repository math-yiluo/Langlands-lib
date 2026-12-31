import Langlands.TraceFormula.Local.TwistedOrbitAveragingStatement
import Langlands.Endoscopy.Weighted.RaoOrbitProof
import Langlands.Analysis.Local.ModularQuotientAveraging

/-! # Modular averaging and finite stabilizer fibers on twisted orbits -/

noncomputable section
set_option autoImplicit false

open Classical MeasureTheory MeasureTheory.Measure Function Set Topology
open scoped ENNReal NNReal

namespace Langlands.TraceFormula.Local
open QuotientIntegration Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted.Unramified
  Endoscopy.Weighted.Unramified.RaoOrbit

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v
namespace TwistedAveraging

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (C : TwistedSpace G Y) (hC : C.IsTopological) (p : Y)
  (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

include hC dg in
/-- Modular averaging with support control above each compact set. -/
theorem average (Q : Subgroup G) (hQ : IsClosed (Q : Set G)) (σ : Measure Y)
    [IsFiniteMeasureOnCompacts σ] (hne : σ ≠ 0)
    (horb : ∀ᵐ y ∂σ, ∃ q : Q, C.conj q.val p = y) (hCov : OrbitCovariance C Q hQ σ)
    (hbound : ∀ S : Set Y, IsCompact S → ∃ K : Set G, IsCompact K ∧
        ∀ g, C.conj g p ∈ S → ∃ q : Q, q.val⁻¹ * g ∈ K) :
    ∃ M : Measure Y, M ≠ 0 ∧ IsFiniteMeasureOnCompacts M ∧
      (∀ᵐ y ∂M, ∃ g, C.conj g p = y) ∧ ∀ g, M.map (C.conj g) = M := by
  let : LocallyCompactSpace Q := hQ.locallyCompactSpace
  have : SecondCountableTopology Q := inferInstanceAs (SecondCountableTopology ↥(Q : Set G))
  let dq : Measure Q := haar
  obtain ⟨ρ, hc, hρ, hctrl⟩ := exists_continuous_isNormalizingFunction Q hQ dq.inv
  let d : G → ℝ≥0∞ := fun g => ρ g
  let m := dg.withDensity d
  let : IsLocallyFiniteMeasure m := IsLocallyFiniteMeasure.withDensity_coe hc
  have hm : m ≠ 0 := by
    intro hz
    have ha := (withDensity_eq_zero_iff hρ.measurable.aemeasurable).mp hz
    have hzero : support ρ = ∅ := by
      by_contra h
      have ho : IsOpen (support ρ) := isOpen_compl_singleton.preimage hc
      have hp := ho.measure_pos dg (nonempty_iff_ne_empty.mpr h)
      exact hp.ne' (by simpa [support, d] using ae_iff.mp ha)
    have hZ (g : G) : d g = 0 := ENNReal.coe_eq_zero.mpr (notMem_support.mp (by simp [hzero]))
    have hn := hρ.lintegral_eq_one (1 : G)
    change (∫⁻ q : Q, d (q.val * 1) ∂dq.inv) = 1 at hn
    simp [hZ] at hn
  let a : G × Y → Y := fun z => C.conj z.1 z.2
  have ha : Continuous a := continuous_conj C hC
  have cg (g : G) : Continuous (C.conj g) := ha.comp (continuous_const.prodMk continuous_id)
  let M := (m.prod σ).map a
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : M univ = 0 := by rw [h]; rfl
    rw [show M = (m.prod σ).map a from rfl, Measure.map_apply ha.measurable
      MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod] at h0
    exact mul_ne_zero (measure_univ_ne_zero.mpr hm) (measure_univ_ne_zero.mpr hne) h0
  · constructor
    intro S hS
    obtain ⟨K, hK, hrep⟩ := hbound S hS
    obtain ⟨L, hL, hL'⟩ := hctrl K hK
    let D := a '' (L⁻¹ ×ˢ S)
    have hD : IsCompact D := (hL.inv.prod hS).image ha
    have hsub : a ⁻¹' S ⊆ (L ×ˢ D) ∪ ((support ρ)ᶜ ×ˢ univ) ∪
        (univ ×ˢ {y | ¬ ∃ q : Q, C.conj q.val p = y}) := by
      rintro ⟨g, y⟩ hy
      by_cases h : ∃ q : Q, C.conj q.val p = y
      · left
        by_cases hg : ρ g = 0
        · exact Or.inr ⟨notMem_support.mpr hg, mem_univ _⟩
        obtain ⟨q, rfl⟩ := h
        have hx : C.conj (q.val * g) p ∈ S := by rw [C.conj_mul]; exact hy
        obtain ⟨q', hq'⟩ := hrep _ hx
        have eq : (q⁻¹ * q' : Q).val * (q'.val⁻¹ * (q.val * g)) = g := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
        have hgl : g ∈ L := by
          have := hL' (q⁻¹ * q') _ hq' (by rw [eq]; exact hg)
          rwa [eq] at this
        exact Or.inl ⟨hgl, ⟨(g⁻¹, a (g, C.conj q.val p)),
          ⟨Set.inv_mem_inv.mpr hgl, hy⟩, conj_inv_conj C g _⟩⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    have hzero : m (support ρ)ᶜ = 0 := by
      have ho : IsOpen (support ρ) := isOpen_compl_singleton.preimage hc
      rw [show m = dg.withDensity d from rfl, withDensity_apply _ ho.measurableSet.compl]
      rw [setLIntegral_congr_fun ho.measurableSet.compl (g := fun _ => 0)
        (fun g hg => by simp [d, notMem_support.mp hg]), lintegral_zero]
    rw [show M = (m.prod σ).map a from rfl, Measure.map_apply ha.measurable hS.measurableSet]
    refine lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt
      (measure_union_le _ _) (lt_of_le_of_lt (add_le_add_left (measure_union_le _ _) _) ?_))
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hzero, zero_mul,
      show σ {y | ¬ ∃ q : Q, C.conj q.val p = y} = 0 from ae_iff.mp horb, mul_zero,
      add_zero, add_zero]
    exact ENNReal.mul_lt_top hL.measure_lt_top hD.measure_lt_top
  · have h' : ∀ᵐ z ∂m.prod σ, ∃ g, C.conj g p = a z := by
      filter_upwards [quasiMeasurePreserving_snd.ae horb] with z hz
      obtain ⟨q, hq⟩ := hz
      exact ⟨q.val * z.1, by rw [C.conj_mul, hq]⟩
    have ho : Continuous (fun g => C.conj g p) := ha.comp (continuous_id.prodMk continuous_const)
    have hmeas : MeasurableSet (range (fun g => C.conj g p)) := by
      obtain ⟨K, hK, h⟩ := isSigmaCompact_range ho
      rw [← h]
      exact MeasurableSet.iUnion fun i => (hK i).measurableSet
    exact (ae_map_iff ha.measurable.aemeasurable hmeas).mpr h'
  · have hInt (f : Y → ℝ≥0∞) (hf : Measurable f) :
        ∫⁻ z, f z ∂M = ∫⁻ g, d g * ∫⁻ y, f (a (g, y)) ∂σ ∂dg := by
      have hj : Measurable (fun z : G × Y => f (a z)) := hf.comp ha.measurable
      rw [show M = (m.prod σ).map a from rfl, lintegral_map hf ha.measurable,
        lintegral_prod _ hj.aemeasurable]
      exact lintegral_withDensity_eq_lintegral_mul dg hρ.measurable hj.lintegral_prod_right'
    intro k
    apply Measure.ext_of_lintegral
    intro f hf
    let φ : G → ℝ≥0∞ := fun g => ∫⁻ y, f (a (g, y)) ∂σ
    have hφ : Measurable φ := (hf.comp ha.measurable).lintegral_prod_right'
    have hMod (q : Q) (g : G) : φ (q.val * g) = (modularCharacter q : ℝ≥0∞) * φ g := by
      have e (y : Y) : a (q.val * g, y) = a (g, C.conj q.val y) := C.conj_mul _ _ _
      have hh : Measurable (fun y => f (a (g, y))) := hf.comp (cg g).measurable
      unfold φ
      simp_rw [e]
      rw [← lintegral_map hh (cg q.val).measurable, hCov, lintegral_smul_measure]
      rfl
    have e (g : G) (y : Y) : C.conj k (a (g, y)) = a (g * k, y) := (C.conj_mul _ _ _).symm
    rw [lintegral_map hf (cg k).measurable,
      hInt (fun z => f (C.conj k z)) (hf.comp (cg k).measurable), hInt _ hf]
    simp_rw [e]
    exact lintegral_modularEquivariant_mul_right Q dg dq hφ hMod hρ k

section Fiber
variable {G : Type u} [Group G] {Z H : Subgroup G}

def fiberPoint (Z : Subgroup G) (q : LeftQuotient (Z.subgroupOf H)) (g : G) : LeftQuotient Z :=
  leftQuotientMap Z (q.out.val * g)

theorem fiberPoint_mk (Z : Subgroup G) (h : H) (g : G) :
    fiberPoint Z (leftQuotientMap (Z.subgroupOf H) h) g = leftQuotientMap Z (h.val * g) := by
  let q := leftQuotientMap (Z.subgroupOf H) h
  have e : leftQuotientMap (Z.subgroupOf H) q.out = leftQuotientMap (Z.subgroupOf H) h :=
    Quotient.out_eq q
  have hv : h * q.out⁻¹ ∈ Z.subgroupOf H := QuotientGroup.rightRel_apply.mp (Quotient.exact e)
  change h.val * q.out.val⁻¹ ∈ Z at hv
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  change h.val * g * (q.out.val * g)⁻¹ ∈ Z
  rwa [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

theorem sum_fiber [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype (LeftQuotient (Z.subgroupOf H))] (f : LeftQuotient Z → ℝ≥0∞)
    (g k : G) (h : g * k⁻¹ ∈ H) :
    (∑ q : LeftQuotient (Z.subgroupOf H), f (fiberPoint Z q g)) =
      ∑ q : LeftQuotient (Z.subgroupOf H), f (fiberPoint Z q k) := by
  let a : H := ⟨g * k⁻¹, h⟩
  refine Fintype.sum_equiv (rightTranslate (Z.subgroupOf H) a).toEquiv _ _ ?_
  intro q
  obtain ⟨b, rfl⟩ := Quotient.exists_rep q
  change f (fiberPoint Z (leftQuotientMap (Z.subgroupOf H) b) g) =
    f (fiberPoint Z (leftQuotientMap (Z.subgroupOf H) (b * a)) k)
  rw [fiberPoint_mk, fiberPoint_mk, Subgroup.coe_mul, mul_assoc]
  simp [a]

end Fiber

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] [dg.IsHaarMeasure]
  [dg.IsMulRightInvariant] in
include hC in
/-- Lift an invariant measure carried by the orbit to the quotient by the smaller
stabilizer, taking the sum over each finite fiber. -/
theorem finite_lift {Z : Subgroup G} (hle : Z ≤ C.centralizer p)
    (hfin : Finite (LeftQuotient (Z.subgroupOf (C.centralizer p))))
    (m : OrbitMeasure dg Z) (M : Measure Y) [IsFiniteMeasureOnCompacts M] (hne : M ≠ 0)
    (horb : ∀ᵐ y ∂M, ∃ g, C.conj g p = y) (hinv : ∀ g, M.map (C.conj g) = M) :
    ∀ S : Set Y, IsCompact S → m.ν (cosetOrbit C p hle ⁻¹' S) ≠ ⊤ := by
  let H := C.centralizer p
  let I := LeftQuotient (Z.subgroupOf H)
  let : Fintype I := Fintype.ofFinite _
  let : T2Space (LeftQuotient Z) := leftQuotient_t2Space _ m.closed
  let : LocallyCompactSpace (LeftQuotient Z) := leftQuotient_locallyCompactSpace _
  let : SecondCountableTopology (LeftQuotient Z) :=
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  let : LocallyCompactSpace Z := m.closed.locallyCompactSpace
  have : SecondCountableTopology Z := inferInstanceAs (SecondCountableTopology ↥(Z : Set G))
  have ha := continuous_conj C hC
  have hc : Continuous (fun g => C.conj g p) := ha.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr, hr'⟩ := Global.WeilSiegel.exists_measurable_orbit_section _ hc
  let t (q : I) (y : Y) := fiberPoint (H := H) Z q (r y)
  have ht (q : I) : Measurable (t q) :=
    (leftQuotient_isOpenQuotientMap Z).continuous.measurable.comp
      (measurable_const.mul hr)
  let e := cosetOrbit C p hle
  have he : Continuous e :=
    (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr hc
  have heq (q : I) : ∀ᵐ y ∂M, e (t q y) = y := by
    filter_upwards [horb] with y hy
    change C.conj (q.out.val * r y) p = y
    rw [C.conj_mul, show C.conj q.out.val p = p from q.out.property]
    exact hr' y hy
  let N := ∑ q : I, M.map (t q)
  have hN (f : LeftQuotient Z → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ x, f x ∂N = ∫⁻ y, ∑ q : I, f (t q y) ∂M := by
    unfold N
    rw [lintegral_finsetSum_measure, lintegral_finsetSum _
      (f := fun q y => f (t q y)) (fun q _ => hf.comp (ht q))]
    exact Finset.sum_congr rfl fun q _ => lintegral_map hf (ht q)
  have hbound (S : Set Y) (hS : IsCompact S) : N (e ⁻¹' S) < ⊤ := by
    unfold N
    rw [Measure.finsetSum_apply]
    apply ENNReal.sum_lt_top.mpr
    intro q _
    rw [Measure.map_apply (ht q) (he.measurable hS.measurableSet)]
    refine lt_of_le_of_lt (measure_mono_ae ?_) hS.measure_lt_top
    filter_upwards [heq q] with y hy
    exact fun h => hy ▸ (show e (t q y) ∈ S from h)
  have : IsFiniteMeasureOnCompacts N := by
    constructor
    intro A hA
    exact lt_of_le_of_lt (measure_mono (subset_preimage_image e A)) (hbound _ (hA.image he))
  have hNne : N ≠ 0 := by
    have q : I := leftQuotientMap _ (1 : H)
    intro h
    have hz : N univ = 0 := by rw [h]; rfl
    unfold N at hz
    rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)] at hz
    exact measure_univ_ne_zero.mpr ((Measure.map_ne_zero_iff (ht q).aemeasurable).mpr hne)
      (hz q (Finset.mem_univ q))
  have hNinv (g : G) : MeasurePreserving (rightTranslate Z g) N N := by
    have hm := (rightTranslate Z g).continuous.measurable
    refine ⟨hm, ?_⟩
    apply Measure.ext_of_lintegral
    intro f hf
    let F (y : Y) := ∑ q : I, f (t q y)
    have hF : Measurable F := Finset.measurable_fun_sum _ (fun q _ => hf.comp (ht q))
    have hcg : Continuous (C.conj g) := ha.comp (continuous_const.prodMk continuous_id)
    rw [lintegral_map hf hm, hN (fun x => f (rightTranslate Z g x)) (hf.comp hm), hN _ hf]
    change _ = ∫⁻ y, F y ∂M
    conv_rhs => rw [← hinv g, lintegral_map hF hcg.measurable]
    apply lintegral_congr_ae
    filter_upwards [horb] with y hy
    have h₁ := hr' y hy
    have h₂ := hr' (C.conj g y) ⟨r y * g, (C.conj_mul _ _ _).trans (congrArg (C.conj g) h₁)⟩
    have h : r y * g * (r (C.conj g y))⁻¹ ∈ H := by
      change C.conj _ p = p
      rw [C.conj_mul, C.conj_mul, h₁]
      exact (congrArg (C.conj (r (C.conj g y))⁻¹) h₂.symm).trans (conj_inv_conj C _ _)
    change (∑ q : I, f (leftQuotientMap Z (q.out.val * r y * g))) = _
    simp_rw [mul_assoc]
    exact sum_fiber f _ _ h
  have : m.ν.Regular := m.compat.regular
  obtain ⟨c, _, h⟩ := exists_pos_smul_eq_of_rightInvariant_quotient Z m.closed m.dh
    m.ν N m.compat.nonzero hNne m.compat.right_invariant hNinv
  intro S hS
  rw [h, Measure.smul_apply]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hbound S hS).ne

end TwistedAveraging

theorem twistedOrbitAveraging : TwistedOrbitAveragingStatement.{u,v} := by
  intro G _ _ _ _ _ _ _ _ Y _ _ _ _ _ _ C hC p Z hle hfin dg _ _ m Q hQ σ _ hne horb hcov hbound
  obtain ⟨M, hM, hMc, hMo, hMi⟩ := TwistedAveraging.average C hC p dg Q hQ σ hne horb hcov hbound
  exact TwistedAveraging.finite_lift C hC p dg hle hfin m M hM hMo hMi

end Langlands.TraceFormula.Local
