import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoRootDescent
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoFourierFiber

/-! # Absolute convergence of the lower root formula for split Fourier coefficients -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory Langlands.HarishChandraSchwartz
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "K₀" => (integral F : Set G)
local notation "R" => (diagonal F × G × F)
local notation "P" => (PontryaginDual (normOne F) × (Unit → Circle))

/-- Integrand on the diagonal, compact and lower root variables for a diagonal character. -/
def rootDensity (b : ℝ → ℝ) (f : G → ℂ) (χ : PontryaginDual (diagonal F)) (z : R) : ℂ :=
  (normalizedAbs F (z.1.val.val 1 1) : ℂ) * rootIntegrand b f z.1 z.2 * (χ z.1 : ℂ)

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
  [MeasurableSpace F] [BorelSpace F]

local notation "dkn" => Measure.prod (Measure.restrict dg K₀) (rootMeasure (F := F))

theorem measurable_rootDensity {b : ℝ → ℝ} (hb : Continuous b) {f : G → ℂ}
    (hf : Continuous f) (χ : PontryaginDual (diagonal F)) : Measurable (rootDensity b f χ) := by
  have := secondCountable_group (F := F)
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have hm : Continuous (fun z : R => z.2.1 * (z.1.val * lowerShear z.2.2) * z.2.1⁻¹) :=
    (continuous_snd.fst.mul (continuous_fst.subtype_val.mul
      (continuous_lowerShear.comp continuous_snd.snd))).mul continuous_snd.fst.inv
  have hs : Continuous (fun z : R => rootSlope z.1) := by
    unfold rootSlope eigenGap
    fun_prop
  have hu : Measurable (fun z : R => (rootSlope z.1)⁻¹ * z.2.2) :=
    hs.measurable.inv.mul measurable_snd.snd
  have he : Continuous (fun z : R => z.1.val.val 1 1) := by fun_prop
  exact ((Complex.continuous_ofReal.measurable.comp (measurable_normalizedAbs.comp he.measurable)).mul
    ((hf.comp hm).measurable.mul (Complex.continuous_ofReal.measurable.comp
      (hb.measurable.comp (hu.norm.max measurable_const).log)))).mul
    ((continuous_subtype_val.comp (χ.continuous.comp continuous_fst)).measurable)

omit [IsUltrametricDist F] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace F] [BorelSpace F] in
theorem norm_rootDensity (b : ℝ → ℝ) (f : G → ℂ) (χ : PontryaginDual (diagonal F)) (z : R) :
    (‖rootDensity b f χ z‖ : ℂ) = rootDensity (fun r => |b r|) (normTest f) 1 z := by
  simp [rootDensity, rootIntegrand, normTest, norm_mul, abs_of_nonneg (normalizedAbs_nonneg _)]

omit [IsUltrametricDist F] [MeasurableSpace F] [BorelSpace F] in
theorem ae_eigenGap_ne_zero : ∀ᵐ t ∂dt, eigenGap t ≠ 0 := by
  filter_upwards [ae_regularDiagonal dt] with t ht'
  intro h
  exact ht' (by rw [discriminant_eq_neg_gap_sq, h]; norm_num)

namespace Uniformizer

variable (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  {b : ℝ → ℝ} (hc : Continuous b)
  (hb : ∀ q, |b (quotientWidth q)| ≤ 1 + π.scaledWidth q)

/-- Taking the norm preserves the decay conditions and removes the central character. -/
def normGroupTest (f : π.GroupSchwartz ζ) : π.GroupSchwartz 1 := by
  refine (⟨normTest f, ?_⟩ :
    CentralSchwartz.submodule π.cartanWeight π.cartanLength (Subgroup.center G) 1)
  have : Nonempty (CompactOpenSubgroup G) := ⟨compactIntegral⟩
  obtain ⟨U, hu⟩ := CentralSchwartz.mem_submodule_iff.mp f.coe_mem
  obtain ⟨hi, hn, he⟩ := CentralSchwartz.mem_levelSubmodule_iff.mp hu
  refine CentralSchwartz.mem_submodule_iff.mpr ⟨U,
    CentralSchwartz.mem_levelSubmodule_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro x hx y hy g
    simp only [normTest, hi x hx y hy]
  · intro r
    have hnorm (x : G) : ‖normTest f x‖ₑ = ‖f x‖ₑ :=
      enorm_eq_iff_norm_eq.mpr (by simp [normTest])
    simpa only [nu, hnorm] using hn r
  · intro z g
    simp [normTest, he.norm_apply]

set_option maxHeartbeats 500000 in
include ht hw hc hb in
theorem rootDensity_section (f : π.GroupSchwartz ζ) (χ : PontryaginDual (diagonal F))
    {t : diagonal F} (hg : eigenGap t ≠ 0) :
    Integrable (fun p => rootDensity b f χ (t,p)) dkn ∧
    (∫ p, rootDensity b f χ (t,p) ∂dkn) =
      singleOrbital dq (b ∘ quotientWidth) f t * (χ t : ℂ) := by
  have h := π.integrable_orbit_integrand dg dt ht dq hw f (hc.comp continuous_quotientWidth) hb hg
  obtain ⟨hi, he⟩ := singleOrbital_eq_rootDescent dg dt dq ht hw hg (b := b) (f := f) h
  refine ⟨(hi.const_mul (normalizedAbs F (t.val.val 1 1) : ℂ)).mul_const (χ t : ℂ), ?_⟩
  simp only [rootDensity, integral_mul_const, integral_const_mul, he, rootDescent]

include ht hw hc hb in
/-- Absolute convergence on the full product, including the region near singular elements. -/
theorem integrable_rootDensity (f : π.GroupSchwartz ζ) (χ : PontryaginDual (diagonal F)) :
    Integrable (rootDensity b f χ) (dt.prod dkn) := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have hm := measurable_rootDensity hc (π.continuous_groupSchwartz f) χ
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_eigenGap_ne_zero dt] with t hg
    exact (π.rootDensity_section dg dt ht dq hw hc hb f χ hg).1
  · have ha (q) : abs |b (quotientWidth q)| ≤ 1 + π.scaledWidth q := by
      rw [abs_abs]; exact hb q
    apply (Integrable.iff_ofReal (𝕜 := ℂ)).mpr
    apply (π.integrable_singleOrbital dg dt ht dq hw (hc.abs.comp continuous_quotientWidth)
      ha (π.normGroupTest f)).congr
    filter_upwards [ae_eigenGap_ne_zero dt] with t hg
    have he := (π.rootDensity_section dg dt ht dq hw hc.abs ha (π.normGroupTest f) 1 hg).2
    refine Eq.trans ?_ (integral_complex_ofReal (f := fun y => ‖rootDensity b f χ (t,y)‖))
    simp only [norm_rootDensity]
    rw [show (π.normGroupTest f : G → ℂ) = normTest f from rfl] at he ⊢
    simpa using he.symm

include ht hw hc hb in
/-- The orbital Fourier coefficient is an absolutely convergent integral in lower coordinates. -/
theorem orbitalFourier_rootDensity (f : π.SphericalSchwartz ζ) (p : P) :
    Integrable (rootDensity b f (π.twist p.1 p.2)) (dt.prod dkn) ∧
    π.orbitalFourier dq dt (b ∘ quotientWidth) f p =
      ∫ z, rootDensity b f (π.twist p.1 p.2) z ∂dt.prod dkn := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have hi := π.integrable_rootDensity dg dt ht dq hw hc hb (π.sphericalEquiv f) (π.twist p.1 p.2)
  have := sigmaFinite_diagonal dt
  rw [show (π.sphericalEquiv f : G → ℂ) = f from funext (π.sphericalEquiv_apply f)] at hi
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, orbitalFourier, diagonalFourier]
  apply integral_congr_ae
  filter_upwards [ae_eigenGap_ne_zero dt] with t hg
  have he := (π.rootDensity_section dg dt ht dq hw hc hb (π.sphericalEquiv f)
    (π.twist p.1 p.2) hg).2.symm
  rw [show (π.sphericalEquiv f : G → ℂ) = f from funext (π.sphericalEquiv_apply f)] at he
  exact he

end Uniformizer
end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
