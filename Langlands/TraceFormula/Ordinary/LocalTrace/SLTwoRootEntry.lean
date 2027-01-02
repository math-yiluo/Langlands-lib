import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoRootMatrix

/-! # Absolute convergence of all compact matrix entries -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory Langlands.HarishChandraSchwartz
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "K₀" => (integral F : Set G)

namespace Uniformizer

variable (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}

theorem exists_cartan_max (f : π.GroupSchwartz ζ) (x : G) :
    ∃ y, π.cartanLevel y = π.cartanLevel x ∧
      ∀ z, π.cartanLevel z = π.cartanLevel x → ‖f z‖ ≤ ‖f y‖ := by
  have hc : IsCompact {y | π.cartanLevel y = π.cartanLevel x} :=
    (π.isCompact_cartanBall (π.cartanLevel x)).of_isClosed_subset
      (isClosed_eq π.continuous_cartanLevel continuous_const)
      (fun _ h => π.cartanLevel_le.mp (le_of_eq h))
  obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn ⟨x, rfl⟩ (π.continuous_groupSchwartz f).norm.continuousOn
  exact ⟨y, hy, isMaxOn_iff.mp hm⟩

/-- The maximum of the absolute value of the test on the Cartan level of `x`. -/
def cartanMax (f : π.GroupSchwartz ζ) (x : G) : ℝ :=
  ‖f (π.exists_cartan_max f x).choose‖

theorem norm_le_cartanMax (f : π.GroupSchwartz ζ) {x y : G} (h : π.cartanLevel x = π.cartanLevel y) :
    ‖f x‖ ≤ π.cartanMax f y := (π.exists_cartan_max f y).choose_spec.2 x h

theorem cartanMax_eq (f : π.GroupSchwartz ζ) {x y : G} (h : π.cartanLevel x = π.cartanLevel y) :
    π.cartanMax f x = π.cartanMax f y :=
  le_antisymm (π.norm_le_cartanMax f ((π.exists_cartan_max f x).choose_spec.1.trans h))
    (π.norm_le_cartanMax f ((π.exists_cartan_max f y).choose_spec.1.trans h.symm))

/-- A radial Schwartz majorant with trivial central character. -/
def cartanMajorant (f : π.GroupSchwartz ζ) : π.GroupSchwartz 1 := by
  refine (⟨fun x => (π.cartanMax f x : ℂ), ?_⟩ :
    CentralSchwartz.submodule π.cartanWeight π.cartanLength (Subgroup.center G) 1)
  have : Nonempty (CompactOpenSubgroup G) := ⟨compactIntegral⟩
  refine CentralSchwartz.mem_submodule_iff.mpr ⟨compactIntegral,
    CentralSchwartz.mem_levelSubmodule_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro x hx y hy g
    exact congrArg Complex.ofReal (π.cartanMax_eq f (π.cartanLevel_integral hx hy g))
  · intro r
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr (Space.nu_ne_top (CentralSchwartz.toSpace f) r))
    refine iSup_le fun x => ?_
    let y := (π.exists_cartan_max f x).choose
    have hy : π.cartanLevel y = π.cartanLevel x := (π.exists_cartan_max f x).choose_spec.1
    have hn : ‖(π.cartanMax f x : ℂ)‖ₑ = ‖f y‖ₑ :=
      enorm_eq_iff_norm_eq.mpr (by simp [cartanMax, y])
    have hw : weight π.cartanWeight π.cartanLength r y = weight π.cartanWeight π.cartanLength r x := by
      simp only [weight, cartanWeight, cartanLength, hy]
    rw [hn, ← hw]
    exact enorm_mul_weight_le_nu f y
  · intro z g
    have h := π.cartanLevel_integral (center_le_integral z.property) (integral F).one_mem g
    rw [mul_one] at h
    simp [π.cartanMax_eq f h]

theorem norm_le_cartanMajorant (f : π.GroupSchwartz ζ) {x y : G} (h : π.cartanLevel x = π.cartanLevel y) :
    ‖f x‖ ≤ ‖π.cartanMajorant f y‖ := by
  change ‖f x‖ ≤ ‖(π.cartanMax f y : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ π.cartanMax f y from norm_nonneg _)]
  exact π.norm_le_cartanMax f h

end Uniformizer

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
  [MeasurableSpace F] [BorelSpace F]

local notation "dtn" => Measure.prod dt (rootMeasure (F := F))

theorem measurable_rootEntry {b : ℝ → ℝ} (hc : Continuous b) {f : G → ℂ} (hf : Continuous f)
    (χ : PontryaginDual (diagonal F)) (x y : G) : Measurable (rootEntry b f χ x y) := by
  have h := (measurable_rootDensity hc (hf.comp ((continuous_const.mul continuous_id).mul continuous_const :
    Continuous (fun g : G => x * g * y⁻¹))) χ)
  have hm : Measurable (fun z : diagonal F × F => (z.1, (1 : G), z.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  convert h.comp hm using 1
  funext z
  simp only [Function.comp_apply, rootDensity, rootIntegrand, inv_one, mul_one, one_mul, rootEntry,
    Pi.mul_apply, id_eq]

namespace Uniformizer

variable (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  {b : ℝ → ℝ} (hc : Continuous b) (hb : ∀ q, |b (quotientWidth q)| ≤ 1 + π.scaledWidth q)

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace F] [BorelSpace F] in
theorem norm_rootEntry_le (b : ℝ → ℝ) (f : π.GroupSchwartz ζ) (χ : PontryaginDual (diagonal F))
    {x y k : G} (hx : x ∈ integral F) (hy : y ∈ integral F) (hk : k ∈ integral F) (z : diagonal F × F) :
    ‖rootEntry b f χ x y z‖ ≤ ‖rootEntry b (π.cartanMajorant f) 1 k k z‖ := by
  simp only [rootEntry, norm_mul, Circle.norm_coe, mul_one]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (π.norm_le_cartanMajorant f ?_)
    (norm_nonneg _)) (norm_nonneg _)
  rw [π.cartanLevel_integral hx ((integral F).inv_mem hy),
    π.cartanLevel_integral hk ((integral F).inv_mem hk)]

include ht hw hc hb in
/-- One integrable bound works simultaneously for all compact arguments and unitary characters. -/
theorem exists_rootEntry_bound (f : π.GroupSchwartz ζ) :
    ∃ B : diagonal F × F → ℝ, Integrable B dtn ∧ ∀ (χ : PontryaginDual (diagonal F)),
      ∀ x ∈ integral F, ∀ y ∈ integral F, ∀ z, ‖rootEntry b f χ x y z‖ ≤ B z := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := sigmaFinite_diagonal dt
  have hi := π.integrable_rootDensity dg dt ht dq hw hc hb (π.cartanMajorant f) 1
  have hp := (rootDensity_diagonal dg dt hi).1.prod_right_ae
  have hpos : 0 < dg K₀ := compactIntegral.1.isOpen.measure_pos dg ⟨1, (integral F).one_mem⟩
  obtain ⟨k, hk, hki⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' hp
  exact ⟨_, hki.norm, fun χ _ hx _ hy => π.norm_rootEntry_le b f χ hx hy hk⟩

include ht hw hc hb in
/-- Every compact matrix entry is absolutely convergent, even off the diagonal. -/
theorem integrable_rootEntry (f : π.GroupSchwartz ζ) (χ : PontryaginDual (diagonal F))
    {x y : G} (hx : x ∈ integral F) (hy : y ∈ integral F) : Integrable (rootEntry b f χ x y) dtn := by
  obtain ⟨_, hi, hB⟩ := π.exists_rootEntry_bound dg dt ht dq hw hc hb f
  exact hi.mono' (measurable_rootEntry hc (π.continuous_groupSchwartz f) χ x y).aestronglyMeasurable
    (Filter.Eventually.of_forall (hB χ x hx y hy))

include ht hw hc hb in
theorem continuous_rootKernel {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f : π.GroupSchwartz ζ) (ρ : X → PontryaginDual (diagonal F))
    (hρ : ∀ t, Continuous (fun p => ρ p t)) {x y : G} (hx : x ∈ integral F) (hy : y ∈ integral F) :
    Continuous (fun p => rootKernel dt b f (ρ p) x y) := by
  obtain ⟨_, hi, hB⟩ := π.exists_rootEntry_bound dg dt ht dq hw hc hb f
  refine continuous_of_dominated (F := fun p => rootEntry b f (ρ p) x y)
    (fun p => (measurable_rootEntry hc (π.continuous_groupSchwartz f) (ρ p) x y).aestronglyMeasurable)
    (fun p => Filter.Eventually.of_forall (hB (ρ p) x hx y hy)) hi ?_
  exact Filter.Eventually.of_forall fun z =>
    continuous_const.mul (continuous_subtype_val.comp (hρ z.1))

end Uniformizer
end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
