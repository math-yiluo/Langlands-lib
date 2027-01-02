import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoRootEntry

/-! # Lower Iwasawa coordinates and the action of the unweighted matrix -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Langlands.HarishChandraSchwartz

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

open CompactLevel

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "K₀" => (integral F : Set G)
local notation "D" => (G × diagonal F × F)

/-- Lower triangular times inverse compact factor, with the torus first. -/
def lowerIwasawaMap (z : D) : G := z.2.1.val * lowerShear z.2.2 * z.1⁻¹

omit [IsUltrametricDist F] [LocallyCompactSpace F] in
theorem continuous_lowerIwasawaMap : Continuous (lowerIwasawaMap (F := F)) :=
  (continuous_snd.fst.subtype_val.mul (continuous_lowerShear.comp continuous_snd.snd)).mul
    continuous_fst.inv

omit [LocallyCompactSpace F] in
theorem exists_lowerIwasawa (g : G) :
    ∃ y ∈ integral F, ∃ t : diagonal F, ∃ v : F, g = lowerIwasawaMap (y,t,v) := by
  obtain ⟨a, ha⟩ := (mem_lattice_iff F _).mp ((lattice F).neg_mem (heightLower_mem g))
  let s := diagUnit a
  have h : g⁻¹ * s.val⁻¹ ∈ heightSlice F := by
    change heightLower F (g⁻¹ * s.val⁻¹)⁻¹ = 0
    rw [_root_.mul_inv_rev, inv_inv, inv_inv, heightLower_diagonal, show height F s = _ from ha,
      neg_add_cancel]
  obtain ⟨v, hv⟩ := (mem_heightSlice_iff_shear _).mp h
  refine ⟨_, hv, s⁻¹, v, ?_⟩
  change g = s.val⁻¹ * lowerShear v * (g⁻¹ * s.val⁻¹ * lowerShear v)⁻¹
  group

/-- Continuous functions in normalized induction from the lower triangular subgroup. -/
def principalSections (χ : PontryaginDual (diagonal F)) : Submodule ℂ (G → ℂ) where
  carrier := {φ | Continuous φ ∧ ∀ (t : diagonal F) (v : F) (g : G),
    φ (t.val * lowerShear v * g) = (normalizedAbs F (t.val.val 1 1) : ℂ) * (χ t : ℂ) * φ g}
  zero_mem' := ⟨continuous_const, fun _ _ _ => (mul_zero _).symm⟩
  add_mem' := by
    intro φ ψ hφ hψ
    exact ⟨hφ.1.add hψ.1, fun t v g => by simp only [Pi.add_apply, hφ.2 t v g, hψ.2 t v g, mul_add]⟩
  smul_mem' := by
    intro c φ hφ
    exact ⟨continuous_const.smul hφ.1, fun t v g => by
      simp only [Pi.smul_apply, smul_eq_mul, hφ.2 t v g]; ring⟩

omit [IsUltrametricDist F] in
theorem principalSections_right {χ : PontryaginDual (diagonal F)} {φ : G → ℂ}
    (hφ : φ ∈ principalSections χ) (x : G) : (fun g => φ (g * x)) ∈ principalSections χ := by
  refine ⟨hφ.1.comp (continuous_id.mul continuous_const), fun t v g => ?_⟩
  simp only [mul_assoc (t.val * lowerShear v) g x, hφ.2]

theorem principalSections_ext {χ : PontryaginDual (diagonal F)} {φ ψ : G → ℂ}
    (hφ : φ ∈ principalSections χ) (hψ : ψ ∈ principalSections χ)
    (he : ∀ y ∈ integral F, φ y⁻¹ = ψ y⁻¹) : φ = ψ := by
  funext g
  obtain ⟨y, hy, t, v, rfl⟩ := exists_lowerIwasawa g
  simp only [lowerIwasawaMap, hφ.2, hψ.2, he y hy]

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  [MeasurableSpace F] [BorelSpace F]

local notation "dtn" => Measure.prod dt (rootMeasure (F := F))
local notation "dktn" => Measure.prod (Measure.restrict dg K₀) dtn

include ht in
theorem measurePreserving_lowerIwasawa : MeasurePreserving lowerIwasawaMap dktn dg := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := sigmaFinite_diagonal dt
  have := rightInvariant_group dg
  have := invInvariant_group dg
  have := invInvariant_diagonal dt
  have : (rootMeasure (F := F)).IsNegInvariant := IsAddHaarMeasure.isNegInvariant_of_regular _
  have hs : MeasurePreserving (fun z : G × diagonal F => z.1 * z.2.val)
      ((dg.restrict (heightSlice F)).prod dt) dg :=
    ⟨by fun_prop, map_mul_slice dg dt measurableSet_heightSlice (measure_heightSlice_fiber dt ht)⟩
  have hl : MeasurePreserving lowerCoordinates ((dg.restrict K₀).prod rootMeasure)
      (dg.restrict (heightSlice F)) := ⟨continuous_lowerCoordinates.measurable, map_lowerCoordinates dg⟩
  have hswap : MeasurePreserving Prod.swap dtn ((rootMeasure (F := F)).prod dt) :=
    Measure.measurePreserving_swap
  have hr := (MeasurePreserving.id (dg.restrict K₀)).prod
    (((measurePreserving_neg rootMeasure).prod (measurePreserving_inv dt)).comp hswap)
  have ha := (measurePreserving_prodAssoc (dg.restrict K₀) (rootMeasure (F := F)) dt).symm
    MeasurableEquiv.prodAssoc
  have h := (measurePreserving_inv dg).comp (hs.comp
    ((hl.prod (MeasurePreserving.id dt)).comp (ha.comp hr)))
  convert h using 1
  funext z
  change lowerIwasawaMap z = (z.1 * lowerShear (-z.2.2) * z.2.1.val⁻¹)⁻¹
  simp only [lowerIwasawaMap, lowerShear_neg, _root_.mul_inv_rev, inv_inv, mul_assoc]

/-- Convolution in the right translation model, evaluated at `x`. -/
def principalAction (f φ : G → ℂ) (x : G) : ℂ := ∫ g, f g * φ (x * g) ∂dg

omit [IsUltrametricDist F] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace F] [BorelSpace F] in
theorem principal_entry {χ : PontryaginDual (diagonal F)} {φ : G → ℂ} (hφ : φ ∈ principalSections χ)
    (f : G → ℂ) (x : G) (z : D) :
    f (x * lowerIwasawaMap z) * φ (x⁻¹ * (x * lowerIwasawaMap z)) =
      rootEntry 1 f χ x z.1 z.2 * φ z.1⁻¹ := by
  rw [inv_mul_cancel_left]
  simp only [lowerIwasawaMap, hφ.2, rootEntry, Pi.one_apply, Complex.ofReal_one, mul_one,
    mul_assoc x (z.2.1.val * lowerShear z.2.2)]
  ring

namespace Uniformizer

variable (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  {χ : PontryaginDual (diagonal F)} {φ : SpecialLinearGroup (Fin 2) F → ℂ}

set_option maxHeartbeats 650000 in
include ht in
/-- The compact integral kernel of normalized induction, with absolute convergence. -/
theorem principalAction_eq (f : π.GroupSchwartz ζ) (hφ : φ ∈ principalSections χ)
    {x : G} (hx : x ∈ integral F) :
    Integrable (fun g => f g * φ (x⁻¹ * g)) dg ∧
    principalAction dg f φ x⁻¹ = ∫ y in K₀, rootKernel dt 1 f χ x y * φ y⁻¹ ∂dg := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := sigmaFinite_diagonal dt
  let H : G → ℂ := fun g => f g * φ (x⁻¹ * g)
  have hm : Continuous H := (π.continuous_groupSchwartz f).mul (hφ.1.comp (continuous_const.mul continuous_id))
  have hp := (measurePreserving_mul_left dg x).comp (measurePreserving_lowerIwasawa dg dt ht)
  have hb : ∀ q, |(1 : ℝ)| ≤ 1 + π.scaledWidth q := by
    intro q
    rw [abs_one]
    exact le_add_of_nonneg_right (π.scaledWidth_nonneg q)
  obtain ⟨B, hi, hB⟩ := π.exists_rootEntry_bound dg dt ht _ (isWeilQuotient_sliceMeasure dg dt ht)
    (b := 1) continuous_const hb f
  have hK : Integrable (fun y : G => ‖φ y⁻¹‖) (dg.restrict K₀) :=
    (hφ.1.comp continuous_inv).norm.continuousOn.integrableOn_compact isCompact_integral
  have hi' : Integrable (fun z : D => H (x * lowerIwasawaMap z)) dktn := by
    refine (hK.mul_prod hi).mono' (hm.measurable.comp hp.measurable).aestronglyMeasurable ?_
    have hk : ∀ᵐ z : D ∂dktn, z.1 ∈ K₀ :=
      quasiMeasurePreserving_fst.ae (ae_restrict_mem isCompact_integral.measurableSet)
    refine hk.mono fun z hz => ?_
    exact (congrArg norm (principal_entry hφ f x z)).le.trans
      ((norm_mul _ _).le.trans ((mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_left (hB χ x hx z.1 hz z.2) (norm_nonneg _))))
  have hg : Integrable H dg := (hp.integrable_comp hm.aestronglyMeasurable).mp hi'
  refine ⟨hg, ?_⟩
  have he : (∫ g, H g ∂dg) = ∫ z : D, H (x * lowerIwasawaMap z) ∂dktn := by
    rw [← hp.map_eq] at hg
    conv_lhs => rw [← hp.map_eq]
    exact integral_map hp.aemeasurable hg.aestronglyMeasurable
  change (∫ g, H g ∂dg) = _
  rw [he, integral_prod _ hi']
  apply integral_congr_ae
  filter_upwards with y
  rw [rootKernel, ← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => principal_entry hφ f x (y,z))

omit [MeasurableSpace F] [BorelSpace F] in
theorem integrable_principalAction (f : π.GroupSchwartz ζ) (hφ : φ ∈ principalSections χ) (x : G) :
    Integrable (fun g => f g * φ (x * g)) dg := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  obtain ⟨μ, hμ, hu, _⟩ := exists_normalized_weil dg
  obtain ⟨y, hy, t, v, rfl⟩ := exists_lowerIwasawa x
  have hi := (π.principalAction_eq dg μ hu f hφ hy).1
  refine (hi.const_mul ((normalizedAbs F (t.val.val 1 1) : ℂ) * (χ t : ℂ))).congr ?_
  filter_upwards with g
  simp only [lowerIwasawaMap, mul_assoc (t.val * lowerShear v) y⁻¹ g, hφ.2]
  ring

include ht in
theorem mulVec_rootMatrix (f : π.GroupSchwartz ζ) (hφ : φ ∈ principalSections χ)
    {U : CompactOpenSubgroup G} (hf : IsBiInvariant U.toSubgroup f)
    (hv : ∀ g, ∀ u ∈ U.toSubgroup, φ (g * u) = φ g) (i : Index compactIntegral U) :
    (rootMatrix dg dt U 1 f χ).mulVec (fun j => φ (rep j)⁻¹) i =
      principalAction dg f φ (rep i)⁻¹ := by
  have he (x y : G) (h : label U x = label U y) : φ x⁻¹ = φ y⁻¹ := by
    simpa only [inv_mul_cancel_left] using hv y⁻¹ _ ((label_eq_iff U y x).mp h.symm)
  rw [(π.principalAction_eq dg dt ht f hφ (rep_mem i)).2]
  exact mulVec_matrix dg compactIntegral U (A := rootKernel dt 1 f χ)
    (fun _ _ _ h => rootKernel_congr dt hf _ _ rfl h) he i

end Uniformizer
end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
