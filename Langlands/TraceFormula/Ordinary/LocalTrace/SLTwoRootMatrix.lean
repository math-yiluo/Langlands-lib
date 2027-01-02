import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoRootFourier
import Langlands.TraceFormula.Ordinary.LocalTrace.CompactLevelMatrix

/-! # Finite compact matrices for the lower root Fourier integrals -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory Langlands.HarishChandraSchwartz

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

open CompactLevel

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "K₀" => (integral F : Set G)
local notation "P" => (PontryaginDual (normOne F) × (Unit → Circle))

/-- The root integrand with independent compact arguments on the left and right. -/
def rootEntry (b : ℝ → ℝ) (f : G → ℂ) (χ : PontryaginDual (diagonal F))
    (x y : G) (z : diagonal F × F) : ℂ :=
  (normalizedAbs F (z.1.val.val 1 1) : ℂ) *
    (f (x * (z.1.val * lowerShear z.2) * y⁻¹) *
      (b (Real.log (max ‖(rootSlope z.1)⁻¹ * z.2‖ 1)) : ℂ)) * (χ z.1 : ℂ)

omit [IsUltrametricDist F] in
theorem rootEntry_congr {U : CompactOpenSubgroup G} {f : G → ℂ} (hf : IsBiInvariant U.toSubgroup f)
    (b : ℝ → ℝ) (χ : PontryaginDual (diagonal F)) {x x' y y' : G}
    (hx : label U x = label U x') (hy : label U y = label U y') :
    rootEntry b f χ x y = rootEntry b f χ x' y' := by
  have h (a : G) : f (x * a * y⁻¹) = f (x' * a * y'⁻¹) := by
    rw [← hf _ ((label_eq_iff _ _ _).mp hx) _ ((label_eq_iff _ _ _).mp hy.symm) (x' * a * y'⁻¹)]
    group
  funext z
  simp only [rootEntry, h]

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
  [MeasurableSpace F] [BorelSpace F]

local notation "dkn" => Measure.prod (Measure.restrict dg K₀) (rootMeasure (F := F))
local notation "dtn" => Measure.prod dt (rootMeasure (F := F))

/-- Integration over the diagonal subgroup and the lower root. -/
def rootKernel (b : ℝ → ℝ) (f : G → ℂ) (χ : PontryaginDual (diagonal F)) (x y : G) : ℂ :=
  ∫ z, rootEntry b f χ x y z ∂dtn

omit [BorelSpace G] [dt.IsHaarMeasure] in
theorem rootKernel_congr {U : CompactOpenSubgroup G} {f : G → ℂ} (hf : IsBiInvariant U.toSubgroup f)
    (b : ℝ → ℝ) (χ : PontryaginDual (diagonal F)) {x x' y y' : G}
    (hx : label U x = label U x') (hy : label U y = label U y') :
    rootKernel dt b f χ x y = rootKernel dt b f χ x' y' := by
  rw [rootKernel, rootKernel, rootEntry_congr hf b χ hx hy]

/-- Integral operator in the basis of indicators of the level cosets meeting the integral subgroup. -/
def rootMatrix (U : CompactOpenSubgroup G) (b : ℝ → ℝ) (f : G → ℂ) (χ : PontryaginDual (diagonal F)) :=
  matrix dg compactIntegral U (rootKernel dt b f χ)

omit [BorelSpace G] in
theorem rootDensity_diagonal {b : ℝ → ℝ} {f : G → ℂ} {χ : PontryaginDual (diagonal F)}
    (hi : Integrable (rootDensity b f χ) (dt.prod dkn)) :
    Integrable (fun z : G × diagonal F × F => rootEntry b f χ z.1 z.1 z.2)
      ((dg.restrict K₀).prod dtn) ∧
    (∫ z, rootDensity b f χ z ∂dt.prod dkn) = ∫ x in K₀, rootKernel dt b f χ x x ∂dg := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := sigmaFinite_diagonal dt
  have hp : MeasurePreserving (fun z : G × diagonal F × F => (z.2.1, z.1, z.2.2))
      ((dg.restrict K₀).prod dtn) (dt.prod dkn) :=
    (measurePreserving_prodAssoc dt (dg.restrict K₀) rootMeasure).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id rootMeasure)).comp
        ((measurePreserving_prodAssoc (dg.restrict K₀) dt rootMeasure).symm MeasurableEquiv.prodAssoc))
  rw [← hp.map_eq] at hi ⊢
  have h := hi.comp_measurable hp.measurable
  refine ⟨h, ?_⟩
  rw [integral_map hp.aemeasurable hi.aestronglyMeasurable]
  exact integral_prod _ h

namespace Uniformizer

variable (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  {b : ℝ → ℝ} (hc : Continuous b) (hb : ∀ q, |b (quotientWidth q)| ≤ 1 + π.scaledWidth q)

include ht hw hc hb in
theorem trace_rootMatrix (f : π.SphericalSchwartz ζ) {U : CompactOpenSubgroup G}
    (hf : IsBiInvariant U.toSubgroup f) (p : P) :
    (rootMatrix dg dt U b f (π.twist p.1 p.2)).trace = π.orbitalFourier dq dt (b ∘ quotientWidth) f p := by
  obtain ⟨hi, he⟩ := π.orbitalFourier_rootDensity dg dt ht dq hw hc hb f p
  rw [he, (rootDensity_diagonal dg dt hi).2]
  exact trace_matrix dg compactIntegral U (fun _ _ hx => rootKernel_congr dt hf b _ hx hx)

include ht hw in
/-- A single finite index set suffices for all admissible weights and all twists. -/
theorem exists_trace_rootMatrix (f : π.SphericalSchwartz ζ) :
    ∃ U : CompactOpenSubgroup G, IsBiInvariant U.toSubgroup f ∧
      ∀ b : ℝ → ℝ, Continuous b → (∀ q, |b (quotientWidth q)| ≤ 1 + π.scaledWidth q) →
      ∀ p : P, (rootMatrix dg dt U b f (π.twist p.1 p.2)).trace =
        π.orbitalFourier dq dt (b ∘ quotientWidth) f p := by
  have : Nonempty (CompactOpenSubgroup G) := ⟨compactIntegral⟩
  obtain ⟨U, hu⟩ := CentralSchwartz.mem_submodule_iff.mp f.coe_mem
  have hf := (CentralSchwartz.mem_levelSubmodule_iff.mp hu).1
  exact ⟨U, hf, fun _ hc' hb' => π.trace_rootMatrix dg dt ht dq hw hc' hb' f hf⟩

end Uniformizer
end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
