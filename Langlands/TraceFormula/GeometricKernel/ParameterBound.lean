import Langlands.TraceFormula.GeometricKernel.FlagLinear

/-! # A common compact support in real centralizer coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange ArthurParabolicSpaces
  AdelicSiegelFactors RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)
  (m : RegularModel θ s.val)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "Δ" => Subgroup.subgroupOf (rationalNormOneSubgroup F G) (C)
local notation "E" => centralizerParameter s m
local notation "ℓ" => centralizerLog s m
local notation "g₀" => centralizerFlagDensity D.reductive D.maximal D.reflections b D.iwasawa
  D.restriction

/-- Project rational centralizer classes to relative logarithms. -/
def rationalCentralizerLog : LeftQuotient (Δ) → (E) :=
  Quotient.lift (ℓ) (by
    intro x y hxy
    have h := centralizerLog_mul s m (y * x⁻¹) x
    rw [inv_mul_cancel_right,centralizerLog_rational s m (QuotientGroup.rightRel_apply.mp hxy),
      zero_add] at h
    exact h.symm)

theorem continuous_rationalCentralizerLog : Continuous (rationalCentralizerLog s m) :=
  Continuous.quotient_lift (continuous_centralizerLog s m) _

omit [IsAffine G.X.left] in
include hb in
set_option maxHeartbeats 800000 in
theorem norm_parameterDensity_eq (S : TorusSection (identityComponent m.Z)) (ω : A →* Circle)
    (p : V D.torus) (x : H) (v : E) :
    ‖parameterDensity D b s m S ω p x v‖ =
      ‖g₀ p (regularPoint s) 1 x (leftQuotientMap (Δ) (centralizerSection s m S v))‖ := by
  have hΓ : ∀ r ∈ Γ, (1 : (A) →* Circle) r = 1 := fun _ _ => rfl
  rw [centralizerFlagDensity_mk D.reductive D.maximal D.generic D.reflections b D.iwasawa
    D.restriction p (regularPoint s) 1 hb hΓ]
  simp only [parameterDensity,Subgroup.coe_mul,norm_mul,Circle.norm_coe,one_mul]

include hθ hb in
set_option maxHeartbeats 1800000 in
/-- The whole density has common compact support and a common pointwise bound
on compact families of outer arguments, for every section and character. -/
theorem parameterDensity_compact_bound :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ (s : Regular θ) (m : RegularModel θ s.val) (X : Set (H)), IsCompact X →
    ∃ K : Set (centralizerParameter s m), IsCompact K ∧ ∃ B : ℝ,
      ∀ (S : TorusSection (identityComponent m.Z)) (ω : A →* Circle), ∀ x ∈ X,
        Function.support (parameterDensity D b s m S ω p x) ⊆ K ∧
        ∀ v, ‖parameterDensity D b s m S ω p x v‖ ≤ B := by
  obtain ⟨C₀,T₀,hCK,hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive
    D.maximal D.generic D.K D.iwasawa D.restriction
  have hrel := (iwasawaSiegelPartitionStatement_of_reduction parabolicSpacesComparison
    iwasawaSiegelReduction F G D.torus D.i D.ν D.reductive D.maximal D.generic D.reflections
    D.K D.iwasawa D.restriction).2
  obtain ⟨c,hred⟩ := exists_flagReduction D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction C₀ hCK T₀ hθ hb hcov hrel
  refine ⟨c,?_⟩
  intro p hp t n X hX
  let d := regularPoint t
  have h : Continuous (fun x : H => x.val⁻¹ * d.val * adelicPointsIso F θ x.val) :=
    (continuous_subtype_val.inv.mul_const d.val).mul ((adelicPointsIso F θ).continuous.comp
      continuous_subtype_val)
  obtain ⟨R⟩ := hred p (fun a ha => hp ⟨a,ha⟩) _ (hX.image h)
  obtain ⟨K,hK,B,hB⟩ := FlagReduction.centralizer_compact_bound D.generic d hX R hb
  refine ⟨_,hK.image (continuous_rationalCentralizerLog t n),B,?_⟩
  intro S ω x hx
  obtain ⟨hs,hbnd⟩ := hB 1 (fun _ _ => rfl) x hx
  constructor
  · intro v hv
    have hn := norm_ne_zero_iff.mpr (Function.mem_support.mp hv)
    rw [D.norm_parameterDensity_eq b hb t n S ω p x v] at hn
    exact ⟨_,hs (norm_ne_zero_iff.mp hn),centralizerLog_section t n S v⟩
  · intro v
    rw [D.norm_parameterDensity_eq b hb t n S ω p x v]
    exact hbnd _

variable [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]

set_option maxHeartbeats 800000 in
theorem measurable_parameterDensity (S : TorusSection (identityComponent m.Z))
    {ω : A →* Circle} (hω : Continuous ω) (p : V D.torus) (x : H) :
    Measurable (parameterDensity D b s m S ω p x) := by
  have hc : Continuous (fun v : E => (centralizerSection s m S v).val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_centralizerSection s m S))
  exact (continuous_subtype_val.comp (hω.comp hc)).measurable.mul
    ((measurable_flagWeight D.reductive D.maximal D.generic D.reflections b D.iwasawa
      D.restriction p (regularPoint s).val).comp (hc.mul_const x.val).measurable)

include hθ hb in
set_option maxHeartbeats 900000 in
/-- Absolute integrability for any Borel measure finite on compact sets,
with a uniform local bound on the integral of the norm. -/
theorem parameterDensity_integrable_bound (μE : Measure (E)) [IsFiniteMeasureOnCompacts μE] :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p → ∀ X : Set (H), IsCompact X →
    ∃ B : ℝ, ∀ (S : TorusSection (identityComponent m.Z)) (ω : A →* Circle), Continuous ω →
      ∀ x ∈ X, let f := parameterDensity D b s m S ω p x;
        HasCompactSupport f ∧ Integrable f μE ∧ (∫ v, ‖f v‖ ∂μE) ≤ B := by
  obtain ⟨c,hc⟩ := D.parameterDensity_compact_bound b hθ hb
  refine ⟨c,?_⟩
  intro p hp X hX
  obtain ⟨K,hK,B,hB⟩ := hc p hp s m X hX
  have hfin : μE K < ⊤ := hK.measure_lt_top
  refine ⟨B * μE.real K,?_⟩
  intro S ω hω x hx f
  obtain ⟨hs,hbound⟩ := hB S ω x hx
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK hs,?_,?_⟩
  · have hm : Measurable f := D.measurable_parameterDensity b s m S hω p x
    let : IsFiniteMeasure (μE.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact (integrableOn_iff_integrable_of_support_subset hs).mp
      (Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound))
  · have hz (v : E) (hv : v ∉ K) : ‖f v‖ = 0 :=
      norm_eq_zero.mpr (Classical.byContradiction fun h => hv (hs h))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hfin ?_)
    intro v _
    rw [norm_norm]
    exact hbound v

end Langlands.TraceFormula.Ordinary.Truncation.Data
