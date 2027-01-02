import Langlands.TraceFormula.GeometricKernel.RegularOrbitSupport

/-! # Uniform bounds on the full orbital integral of a regular class -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open BaseChange GroupScheme Global AdelicGroupPoints RestrictionSplitCentre QuotientIntegration
  Stabilization.TwistedElliptic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {hG : IsConnectedReductive G} {θ : G ≅ G} (T : CentreMeasures hG θ)

local notation "A" => AdelicGroupPoints F G
local notation "U" => fixedPositiveCentre θ

attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

variable (θ) in
/-- Fixed central elements which move a point of the test region to
another point of the same region. -/
def fixedWindow (Ω : Set (A)) : Set (U) :=
  {u | u.val.val ∈ Ω * Ω⁻¹}

theorem isCompact_fixedWindow {Ω : Set (A)} (hΩ : IsCompact Ω) :
    IsCompact (fixedWindow θ Ω) := by
  exact (isClosed_positiveCentre.isClosedEmbedding_subtypeVal.comp
    (isClosed_fixedPositiveCentre θ).isClosedEmbedding_subtypeVal).isCompact_preimage (hΩ.mul hΩ.inv)

set_option maxHeartbeats 900000 in
/-- A translate of the fixed window suffices for the central average
at any argument. -/
theorem CentreMeasures.fixedAverage_bound {Ω : Set (A)} (hΩ : IsCompact Ω) {f : A → ℂ}
    (hs : Function.support f ⊆ Ω) {r : ℝ} (hr : 0 ≤ r) (hb : ∀ a ∈ Ω, ‖f a‖ ≤ r) (g : A) :
    ‖T.fixedAverage f g‖ ≤ r * T.fixed.real (fixedWindow θ Ω) := by
  have := T.haar
  have := fixedCentre_right θ T.fixed
  by_cases he : T.fixedAverage f g = 0
  · rw [he,norm_zero]
    exact mul_nonneg hr measureReal_nonneg
  obtain ⟨u,hu⟩ := exists_ne_zero_of_integral_ne_zero he
  have hy : u.val.val * g ∈ Ω := hs hu
  let F₀ (v : U) := f (v.val.val * g)
  have hz (v : U) (hv : v ∉ fixedWindow θ Ω) : F₀ (v * u) = 0 := by
    by_contra hne
    have h : v.val.val * (u.val.val * g) ∈ Ω := by
      simpa only [Subgroup.coe_mul,mul_assoc] using
        (show (v * u).val.val * g ∈ Ω from hs hne)
    exact hv (Set.mem_mul.mpr ⟨_,h,_,Set.inv_mem_inv.mpr hy,mul_inv_cancel_right _ _⟩)
  change ‖∫ v, F₀ v ∂T.fixed‖ ≤ _
  rw [← integral_mul_right_eq_self F₀ u,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine norm_setIntegral_le_of_norm_le_const (isCompact_fixedWindow hΩ).measure_lt_top ?_
  intro v _
  by_cases hv : F₀ (v * u) = 0
  · rwa [hv,norm_zero]
  exact hb _ (hs hv)

variable (d : AdelicGroupPoints.rationalSubgroup F G) (M : OrbitalMeasures θ d)

theorem CentreMeasures.fullOrbitMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts (T.fullOrbitMeasure M) := by
  have := T.haar
  have := fixedCentre_right θ T.fixed
  have := T.compatible.regular
  have := M.rightInvariant
  have := M.orbital_compatible.regular
  exact Measure.IsFiniteMeasureOnCompacts.map (T.moving.prod M.orbital) (fullOrbitProduct hG θ d)

end Langlands.TraceFormula.GeometricKernel.Adelic

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange PositiveRealTorus
  ArthurParabolicSpaces Stabilization.TwistedElliptic AdelicSiegelFactors RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : Data F G} {θ : G ≅ G} {b : BasedAction D.i D.ν θ}
  {hθ : FixesPair D.i D.ν θ} {hb : b.Transports} {s : Regular θ}
  {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)
  (T : CentreMeasures D.reductive θ)

attribute [local instance] Data.mono centralizerTorusAffine componentAdelicTopology
attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

local notation "A" => AdelicGroupPoints F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "Z" => canonicalSubgroup F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "j" => jacobian θ
local notation "μ" => CentreMeasures.fullOrbitMeasure T M
local notation "Φ" => FlagMeasures.fullOrbitalFunction L T
local notation "Ψ" => FlagMeasures.leviMajorant L T

variable (hr : SplitRegular θ)
include hr

set_option maxHeartbeats 1400000 in
/-- The majorant is bounded on the full quotient by a constant times
the supremum norm on the prescribed test region. -/
theorem FlagMeasures.leviMajorant_bound (p : V D.torus) {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ f : A → ℂ, Function.support f ⊆ Ω →
      ∀ r : ℝ, 0 ≤ r → (∀ a ∈ Ω, ‖f a‖ ≤ r) → ∀ q, ‖Ψ f p q‖ ≤ R * r := by
  obtain ⟨m⟩ := s.property
  obtain ⟨S⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  let : MeasurableSpace (centralizerParameter s m) := borel _
  let : BorelSpace (centralizerParameter s m) := ⟨rfl⟩
  obtain ⟨R,hR,K,hK,hsub⟩ := D.regularProductRegion_cover b hθ hb s hr p hΩ
  obtain ⟨P,hP⟩ := L.leviMass_bound m S p K hK
  let a := T.fixed.real (fixedWindow θ Ω)
  have ha : 0 ≤ a := measureReal_nonneg
  have hm : 0 ≤ max P 0 := le_max_right _ _
  refine ⟨max P 0 * a,mul_nonneg hm ha,fun f hs r hr' hb' q => ?_⟩
  by_cases hq : Ψ f p q = 0
  · rw [hq,norm_zero]; exact mul_nonneg (mul_nonneg hm ha) hr'
  have hmass : L.fullLeviMass p q ≤ max P 0 := by
    obtain ⟨⟨z,t⟩,ht,rfl⟩ := L.support_leviMajorant T hs p hq
    obtain ⟨x,hx,he⟩ := (hsub ht).2
    change leftQuotientMap (C) x = t at he
    rw [← he,L.fullLeviMass_product]
    exact (hP x hx).trans (le_max_left _ _)
  have hn : 0 ≤ L.fullLeviMass p q := L.leviMass_nonneg p _
  rw [leviMajorant,norm_mul,Real.norm_of_nonneg hn,norm_norm]
  refine (mul_le_mul hmass (T.fixedAverage_bound hΩ hs hr' hb' _) (norm_nonneg _) hm).trans ?_
  exact le_of_eq (by unfold a; ring)

set_option maxHeartbeats 1100000 in
/-- The integral of the absolute cell majorant has a common linear bound
for all continuous tests supported in the given compact region. -/
theorem FlagMeasures.integral_leviMajorant_bound (p : V D.torus) {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ f : A → ℂ, Continuous f → Function.support f ⊆ Ω →
      Integrable (Ψ f p) (μ) ∧ ∀ r : ℝ, 0 ≤ r → (∀ a ∈ Ω, ‖f a‖ ≤ r) →
        (∫ q, Ψ f p q ∂μ) ≤ R * r := by
  have := T.fullOrbitMeasure_finiteOnCompacts (regularPoint s) M
  obtain ⟨K,hK,hcov⟩ := L.leviMajorant_cover T hr p hΩ
  obtain ⟨P,hP,hbound⟩ := L.leviMajorant_bound T hr p hΩ
  have hfin : (μ) K < ⊤ := hK.measure_lt_top
  refine ⟨P * (μ).real K,mul_nonneg hP measureReal_nonneg,fun f hf hs => ?_⟩
  have hsub := (hcov f hs).1
  constructor
  · let : IsFiniteMeasure ((μ).restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    obtain ⟨r,hb'⟩ := hΩ.exists_bound_of_continuousOn hf.continuousOn
    exact (integrableOn_iff_integrable_of_support_subset hsub).mp
      (Integrable.of_bound (L.measurable_leviMajorant T hf p).aestronglyMeasurable _
        (Filter.Eventually.of_forall (hbound f hs (max r 0) (le_max_right _ _)
          (fun a ha => (hb' a ha).trans (le_max_left _ _)))))
  intro r hr' hb'
  have hz (q) (hq : q ∉ K) : Ψ f p q = 0 := Classical.byContradiction fun h => hq (hsub h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const hfin
    (fun q _ => hbound f hs r hr' hb' q)).trans (le_of_eq (by ring)))

theorem FlagMeasures.integrable_leviMajorant {f : A → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (p : V D.torus) : Integrable (Ψ f p) (μ) := by
  obtain ⟨_,_,h⟩ := L.integral_leviMajorant_bound T hr p hc
  exact (h f hf (subset_tsupport f)).1

set_option maxHeartbeats 1100000 in
/-- Uniform absolute convergence and an order-zero estimate for the
weighted orbital distribution, with the Jacobian and covolume included. -/
theorem FlagMeasures.fullOrbital_bound (p : V D.torus) {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ω : A →* Circle, Continuous ω → ∀ f : A → ℂ,
      Continuous f → Function.support f ⊆ Ω → Integrable (Φ ω f p) (μ) ∧
      ∀ r : ℝ, 0 ≤ r → (∀ a ∈ Ω, ‖f a‖ ≤ r) → ‖L.fullOrbital T ω f p‖ ≤ R * r := by
  obtain ⟨P,hP,h⟩ := L.integral_leviMajorant_bound T hr p hΩ
  refine ⟨‖(j : ℂ)‖ * (‖(L.covolume : ℂ)‖ * P),
    mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hP),fun ω hω f hf hs => ?_⟩
  obtain ⟨hi,hb'⟩ := h f hf hs
  have hu := ae_of_all (μ) (L.norm_fullOrbitalFunction_le T ω f p)
  refine ⟨hi.mono' (L.measurable_fullOrbitalFunction T hω hf p).aestronglyMeasurable hu,?_⟩
  intro r hr' hsup
  rw [fullOrbital,norm_mul,norm_mul,mul_assoc _ _ r,mul_assoc _ P r]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_integral_le_of_norm_le hi hu).trans (hb' r hr' hsup)) (norm_nonneg _)) (norm_nonneg _)

variable (D b hθ hb s) in
include hθ hb in
set_option maxHeartbeats 1000000 in
/-- Bound on the integrated regular class, uniform in the admissible character. -/
theorem integrated_regular_bound
    (p : V D.torus) {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) →
      (∀ a ∈ Z, ω a = 1) → ∀ f : tests F G, Function.support f.val ⊆ Ω →
      ∀ r : ℝ, 0 ≤ r → (∀ a ∈ Ω, ‖f.val a‖ ≤ r) →
      ‖D.integrated b ω (regularClass s).val f.val p‖ ≤ R * r := by
  obtain ⟨M⟩ := regularOrbitalMeasures s D.reductive
  obtain ⟨L⟩ := D.exists_flagMeasures b hθ hb s M
  obtain ⟨T⟩ := nonempty_centreMeasures D.reductive θ
  obtain ⟨R,hR,h⟩ := L.fullOrbital_bound T hr p hΩ
  refine ⟨R,hR,fun ω hω hΓ hZ f hs r hr' hb' => ?_⟩
  rw [(L.integrated_regularFullOrbital_all T hω hΓ hZ hr f p).2]
  exact (h ω hω f.val f.property.1.1 hs).2 r hr' hb'

end Langlands.TraceFormula.Ordinary.Truncation.Data
