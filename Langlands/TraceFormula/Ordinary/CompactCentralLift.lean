import Langlands.TraceFormula.Ordinary.UnitaryClass
import Langlands.TraceFormula.Ordinary.Global
import Langlands.Analysis.Local.QuotientAverageReal
import Mathlib.Topology.UrysohnsLemma

/-! # Compact lifts of continuous central tests and their character values -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported Pointwise Topology

namespace Langlands.TraceFormula.Ordinary

namespace CentralLift

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] {Z : Subgroup H} (hZ : IsClosed (Z : Set H))
  (dz : Measure Z) [IsFiniteMeasureOnCompacts dz] (ζ : Z →* Circle)

include hZ in
theorem integrable_project (hζ : Continuous ζ) (f : C_c(H, ℂ)) (x : H) :
    Integrable (fun z : Z => f (z.val * x) * (ζ z : ℂ)) dz :=
  ((f.continuous.comp (continuous_subtype_val.mul_const x)).mul
    (continuous_subtype_val.comp hζ)).integrable_of_hasCompactSupport
      (hasCompactSupport_subgroup_mul_of_hasCompactSupport Z hZ f f.hasCompactSupport x).mul_right

/-- Central projection as a linear map to all functions. -/
def linearProject (hc : IsClosed (Z : Set H)) (hζ : Continuous ζ) : C_c(H, ℂ) →ₗ[ℂ] (H → ℂ) where
  toFun := project dz ζ
  map_add' f g := by
    ext x
    simp only [project, Pi.add_apply, CompactlySupportedContinuousMap.add_apply, add_mul]
    exact integral_add (integrable_project hc dz ζ hζ f x) (integrable_project hc dz ζ hζ g x)
  map_smul' c f := by
    ext x
    simp only [project, RingHom.id_apply, Pi.smul_apply, CompactlySupportedContinuousMap.smul_apply,
      smul_eq_mul, mul_assoc, integral_const_mul]

variable [LocallyCompactSpace H] [Measure.IsMulRightInvariant dz]

include hZ in
theorem project_mem (hζ : Continuous ζ) (f : C_c(H, ℂ)) :
    project dz ζ f ∈ continuousTestSubmodule Z ζ := by
  refine ⟨continuous_iff_continuousAt.mpr ?_, project_mul dz ζ f, tsupport f,
    f.hasCompactSupport, ?_⟩
  · intro x
    obtain ⟨U, hU, hx⟩ := exists_compact_mem_nhds x
    let K : Set Z := Subtype.val ⁻¹' (tsupport f * U⁻¹)
    have hK : IsCompact K :=
      hZ.isClosedEmbedding_subtypeVal.isCompact_preimage (f.hasCompactSupport.mul hU.inv)
    have hc : ContinuousOn (fun p : H × Z => f (p.2.val * p.1) * (ζ p.2 : ℂ)) (U ×ˢ Set.univ) :=
      ((f.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
        (continuous_subtype_val.comp (hζ.comp continuous_snd))).continuousOn
    refine (continuousOn_integral_of_compact_support (μ := dz) hK hc ?_).continuousAt hx
    intro y z hy hz
    apply mul_eq_zero_of_left
    apply image_eq_zero_of_notMem_tsupport
    exact fun hs => hz ⟨z.val * y, hs, y⁻¹, by simpa, by simp⟩
  · refine closure_minimal ?_ (hZ.mul_right_of_isCompact f.hasCompactSupport)
    intro x hx
    by_contra h
    have he (z : Z) : f (z.val * x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hs => h ⟨z.val⁻¹, Z.inv_mem z.property, z.val * x, hs, by simp⟩
    exact hx (by simp [project, he])

variable [Measure.IsOpenPosMeasure dz]

include hZ in
/-- A test with compact support modulo the subgroup is a central average
of a continuous test with compact support in the group. -/
theorem exists_project {f : H → ℂ} (hf : f ∈ continuousTestSubmodule Z ζ) :
    ∃ g : C_c(H, ℂ), project dz ζ g = f := by
  obtain ⟨hfc, hfe, C, hC, hs⟩ := mem_continuousTestSubmodule.mp hf
  obtain ⟨b, hb, _, hbc, hb'⟩ := exists_continuous_one_zero_of_isCompact hC isClosed_empty
    (Set.disjoint_empty C)
  let β : C_c(H, ℝ) := ⟨b, hbc⟩
  let u := orbitAverageReal Z dz β
  have hu : Continuous u := continuous_orbitAverageReal Z hZ dz β
  have hpos (x : H) (hx : x ∈ tsupport f) : 0 < u x := by
    obtain ⟨z, hz, y, hy, rfl⟩ := hs hx
    rw [show u (z * y) = u y from orbitAverageReal_left_mul Z dz β ⟨z, hz⟩ y]
    refine (β.continuous.comp (continuous_subtype_val.mul_const y)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hasCompactSupport_subgroup_mul Z hZ β y) (fun z => (hb' _).1) (x := (1 : Z)) ?_
    change b ((1 : Z).val * y) ≠ 0
    rw [Subgroup.coe_one, one_mul, hb hy]
    exact one_ne_zero
  let g := fun x => (β x : ℂ) * (f x / (u x : ℂ))
  have hgc : Continuous g := by
    refine (Complex.continuous_ofReal.comp β.continuous).mul (continuous_iff_continuousAt.mpr ?_)
    intro x
    by_cases hx : x ∈ tsupport f
    · exact hfc.continuousAt.div (Complex.continuous_ofReal.comp hu).continuousAt
        (Complex.ofReal_ne_zero.mpr (hpos x hx).ne')
    · apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [isClosed_tsupport f |>.isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hgs : HasCompactSupport g := (β.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  refine ⟨⟨⟨g, hgc⟩, hgs⟩, ?_⟩
  funext x
  change (∫ z : Z, g (z.val * x) * (ζ z : ℂ) ∂dz) = f x
  have he (z : Z) : g (z.val * x) * (ζ z : ℂ) =
      (β (z.val * x) : ℂ) * (f x / (u x : ℂ)) := by
    dsimp only [g, u]
    rw [orbitAverageReal_left_mul, hfe]
    field_simp
  simp_rw [he]
  rw [integral_mul_const, integral_complex_ofReal]
  change (u x : ℂ) * (f x / (u x : ℂ)) = f x
  by_cases hx : x ∈ tsupport f
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hpos x hx).ne')
  · simp [image_eq_zero_of_notMem_tsupport hx]

variable (hc : IsClosed (Z : Set H)) (hζ : Continuous ζ)

include hc hζ in
theorem le_project_range : continuousTestSubmodule Z ζ ≤ (linearProject dz ζ hc hζ).range := by
  intro f hf
  exact exists_project hc dz ζ hf

theorem range_linearProject : (linearProject dz ζ hc hζ).range = continuousTestSubmodule Z ζ := by
  refine le_antisymm ?_ (le_project_range dz ζ hc hζ)
  rintro _ ⟨f, rfl⟩
  exact project_mem hc dz ζ hζ f

/-- One linear choice of compact lift on the entire continuous test space. -/
def compactLift (hc : IsClosed (Z : Set H)) (hζ : Continuous ζ) :
    continuousTestSubmodule Z ζ →ₗ[ℂ] C_c(H, ℂ) :=
  let p := linearProject dz ζ hc hζ
  (p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict).choose.comp
    (Submodule.inclusion (le_project_range dz ζ hc hζ))

theorem project_compactLift (f : continuousTestSubmodule Z ζ) :
    project dz ζ (compactLift dz ζ hc hζ f) = f.val := by
  let p := linearProject dz ζ hc hζ
  exact congrArg Subtype.val (DFunLike.congr_fun
    (p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict).choose_spec
      (Submodule.inclusion (le_project_range dz ζ hc hζ) f))

end CentralLift

namespace UnitaryClass

variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] (π : UnitaryClass H) (dg : Measure H) [IsFiniteMeasureOnCompacts dg]

omit [SecondCountableTopology H] in
private theorem integrable_action (f : C_c(H, ℂ)) (v : π.model.P.space) :
    Integrable (fun x => f x • π.model.act x v) dg := by
  have h : Continuous (fun x => π.model.act x v) :=
    continuous_induced_rng.mpr (π.model.continuous v)
  exact (f.continuous.smul h).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right

/-- The integrated action is linear on compact tests. -/
def integratedLinear : C_c(H, ℂ) →ₗ[ℂ] (π.model.P.space →L[ℂ] π.model.P.space) where
  toFun := π.model.integrated dg
  map_add' f g := by
    ext v : 1
    simp only [add_apply, UnitaryModel.integrated_apply,
      CompactlySupportedContinuousMap.add_apply, add_smul]
    exact integral_add (π.integrable_action dg f v) (π.integrable_action dg g v)
  map_smul' c f := by
    ext v : 1
    simp only [smul_apply, UnitaryModel.integrated_apply,
      CompactlySupportedContinuousMap.smul_apply, RingHom.id_apply, smul_assoc, integral_smul]

variable [IsTopologicalGroup H] {Z : Subgroup H} (dz : Measure Z) [Measure.IsMulRightInvariant dz]
  (ζ : Z →* Circle) [MeasurableSpace (LeftQuotient Z)]
  {dq : Measure (LeftQuotient Z)}

theorem integrated_eq_of_project_eq (hZ : Z ≤ Subgroup.center H) (hπ : π.HasCharacter ζ)
    (hq : IsCompatible Z dg dz dq) {f g : C_c(H, ℂ)}
    (he : CentralLift.project dz ζ f = CentralLift.project dz ζ g) :
    π.model.integrated dg f = π.model.integrated dg g :=
  CentralLift.action_eq_of_project_eq dz ζ dg π.model.isometry π.model.continuous π.model.P.space
    hZ ((π.model.hasCharacter_iff ζ).mp hπ) hq he

variable [LocallyCompactSpace H] [IsFiniteMeasureOnCompacts dz] [Measure.IsOpenPosMeasure dz]
  (hc : IsClosed (Z : Set H)) (hζ : Continuous ζ)

/-- A linear action on continuous tests of inverse central character. -/
def centralAction : continuousTestSubmodule Z ζ →ₗ[ℂ] (π.model.P.space →L[ℂ] π.model.P.space) :=
  (π.integratedLinear dg).comp (CentralLift.compactLift dz ζ hc hζ)

theorem centralAction_eq (hZ : Z ≤ Subgroup.center H) (hπ : π.HasCharacter ζ)
    (hq : IsCompatible Z dg dz dq) (f : continuousTestSubmodule Z ζ) {g : C_c(H, ℂ)}
    (hg : CentralLift.project dz ζ g = f.val) :
    π.centralAction dg dz ζ hc hζ f = π.model.integrated dg g :=
  π.integrated_eq_of_project_eq dg dz ζ hZ hπ hq
    ((CentralLift.project_compactLift dz ζ hc hζ f).trans hg.symm)

end UnitaryClass
end Langlands.TraceFormula.Ordinary
