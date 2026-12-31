import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSchwartzTruncation

/-! # The volume correction on SL₂ Cartan Schwartz pairs -/

noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "S" => π.GroupSchwartz ζ × π.GroupSchwartz ζ
local notation "da" => (ENNReal.ofReal (π.step)⁻¹ • (volume : Measure ℝ))
local notation "v" => orbitalWeight (volumeWeight F da)

/-- Subtract the integrated unweighted split product from the preliminary
constant, with relative Weyl factor one half. -/
def schwartzDistribution (f : S) : ℂ :=
  π.schwartzConstant dg dt dq f - (1 / 2 : ℂ) * ∫ γ, orbitalProduct F dq f.1 f.2 γ ∂dt

include ht hw in
theorem orbitalProduct_integral (f : S) :
    Integrable (orbitalProduct F dq f.1 f.2) dt ∧
    (∫ γ, orbitalProduct F dq f.1 f.2 γ ∂dt) =
      ∫ z, splitDensity f.1 f.2 z ∂dt.prod (dq.prod dq) := by
  have := sigmaFinite_diagonal dt
  have := sigmaFinite_of_weil dg dt dq ht hw
  have hi := (π.continuousDensity_split dg dt ht dq hw π.step_pos).integrable f
  have he : (fun γ => ∫ q, splitDensity f.1 f.2 (γ,q) ∂dq.prod dq) =ᵐ[dt]
      orbitalProduct F dq f.1 f.2 := by
    filter_upwards [hi.prod_right_ae] with γ hγ
    rw [integral_prod _ hγ]
    simp only [orbitalProduct, splitDensity, orbitalDensity, integral_const_mul]
  exact ⟨hi.integral_prod_left.congr he,
    ((integral_prod _ hi).trans (integral_congr_ae he)).symm⟩

include ht hw in
theorem volumeOrbital_integral (f : S) :
    Integrable (volumeOrbital F da dq f.1 f.2) dt ∧
    (∫ γ, volumeOrbital F da dq f.1 f.2 γ ∂dt) =
      ∫ z, splitDensity f.1 f.2 z * (v z.2 : ℂ) ∂dt.prod (dq.prod dq) := by
  have := sigmaFinite_diagonal dt
  have := sigmaFinite_of_weil dg dt dq ht hw
  have hi := (π.continuousDensity_volume dg dt ht dq hw π.step_pos).integrable f
  have he : (fun γ => ∫ q, splitDensity f.1 f.2 (γ,q) * (v q : ℂ) ∂dq.prod dq) =ᵐ[dt]
      volumeOrbital F da dq f.1 f.2 := by
    filter_upwards [hi.prod_right_ae] with γ hγ
    rw [integral_prod _ hγ]
    simp only [volumeOrbital, splitDensity, orbitalDensity, orbitalWeight, mul_assoc, integral_const_mul]
  exact ⟨hi.integral_prod_left.congr he,
    ((integral_prod _ hi).trans (integral_congr_ae he)).symm⟩

include ht hw in
theorem schwartzDistribution_eq_volumeGeometricSide (f : S) :
    π.schwartzDistribution dg dt dq f = volumeGeometricSide F da dg dt dq f.1 f.2 := by
  rw [schwartzDistribution, schwartzConstant, integratedConstant, volumeGeometricSide,
    (π.orbitalProduct_integral dg dt ht dq hw f).2, (π.volumeOrbital_integral dg dt ht dq hw f).2]
  ring

include ht hw in
theorem continuous_schwartzDistribution : Continuous (π.schwartzDistribution (ζ := ζ) dg dt dq) := by
  have hc : Continuous (fun f : S => ∫ γ, orbitalProduct F dq f.1 f.2 γ ∂dt) :=
    (π.continuousDensity_split (ζ := ζ) dg dt ht dq hw π.step_pos).continuous_integral.congr
      fun f => (π.orbitalProduct_integral dg dt ht dq hw f).2.symm
  exact (π.continuous_schwartzConstant dg dt ht dq hw).sub (continuous_const.mul hc)

include ht hw in
theorem continuous_volumeGeometricSide :
    Continuous (fun f : S => volumeGeometricSide F da dg dt dq f.1 f.2) :=
  (π.continuous_schwartzDistribution dg dt ht dq hw).congr
    (π.schwartzDistribution_eq_volumeGeometricSide dg dt ht dq hw)

variable (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))

include ht hw hU in
theorem volumeDistribution_eq (f : S) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    volumeDistribution F dg dt dq δ f.1 f.2 = π.schwartzDistribution dg dt dq f := by
  simp only [volumeDistribution, π.localDistribution_eq dg dt ht dq hw hU f hδ hδ',
    schwartzDistribution]

include ht hw hU in
theorem volumeExpansion (f : S) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    volumeDistribution F dg dt dq δ f.1 f.2 = volumeGeometricSide F da dg dt dq f.1 f.2 :=
  (π.volumeDistribution_eq dg dt ht dq hw hU f hδ hδ').trans
    (π.schwartzDistribution_eq_volumeGeometricSide dg dt ht dq hw f)

section Density

attribute [local instance] locallyCompact_group totallyDisconnected_group
variable {ω : Hecke.SmoothUnitaryCharacter (Subgroup.center (SpecialLinearGroup (Fin 2) F))}
local notation "H" => NonarchimedeanHecke (Subgroup.center G) ω
local notation "W" => π.GroupSchwartz (Hecke.SmoothUnitaryCharacter.toMonoidHom ω)

include ht hw in
/-- Any continuous formula that agrees with the volume side for all central Hecke
pairs gives the corrected distribution on all pairs in the Cartan Schwartz space. -/
theorem schwartzDistribution_of_hecke {J : W × W → ℂ} (hc : Continuous J)
    (he : ∀ a b : H, J (π.groupHeckeInclusion a, π.groupHeckeInclusion b) =
      volumeGeometricSide F da dg dt dq a b) :
    J = π.schwartzDistribution dg dt dq := by
  have hd := π.groupHecke_dense (ω := ω)
  apply (hd.prodMap hd).equalizer hc (π.continuous_schwartzDistribution dg dt ht dq hw)
  funext f
  exact (he f.1 f.2).trans (π.schwartzDistribution_eq_volumeGeometricSide dg dt ht dq hw
    (π.groupHeckeInclusion f.1, π.groupHeckeInclusion f.2)).symm

include ht hw hU in
theorem volumeDistribution_of_hecke {J : W × W → ℂ} (hc : Continuous J)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2)
    (he : ∀ a b : H, J (π.groupHeckeInclusion a, π.groupHeckeInclusion b) =
      volumeDistribution F dg dt dq δ a b) (f : W × W) :
    J f = volumeDistribution F dg dt dq δ f.1 f.2 := by
  rw [π.volumeDistribution_eq dg dt ht dq hw hU f hδ hδ']
  refine congrFun (π.schwartzDistribution_of_hecke dg dt ht dq hw hc ?_) f
  intro a b
  exact (he a b).trans (π.volumeExpansion dg dt ht dq hw hU
    (π.groupHeckeInclusion a, π.groupHeckeInclusion b) hδ hδ')

end Density

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
