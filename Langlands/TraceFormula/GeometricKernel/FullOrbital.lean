import Langlands.TraceFormula.GeometricKernel.FullOrbitalFunction

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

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
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Q" => LeftQuotient (fixedPositiveCentre θ)
local notation "τ" => adelicPointsIso F θ
local notation "d" => Subtype.val (regularPoint s)
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "B" => twistedCentralizer (τ) (d)
local notation "e" => fullOrbitProduct D.reductive θ (regularPoint s)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "j" => jacobian θ
local notation "Y" => LeftQuotient (C)

variable (D b hθ hb) in
include hθ hb in
set_option maxHeartbeats 1300000 in
/-- Absolute convergence on the norm-one orbit for continuous compactly
supported functions, including the absolute value of a test function. -/
theorem eventually_integrable_heightOrbitalFunction :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) →
    ∀ (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s))
      (L : D.FlagMeasures b hθ hb s M) (f : A → ℂ), Continuous f → HasCompactSupport f →
    Integrable (L.heightOrbitalFunction ω f p) M.orbital := by
  obtain ⟨C₀,T₀,hCK,hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive
    D.maximal D.generic D.K D.iwasawa D.restriction
  have hrel := (iwasawaSiegelPartitionStatement_of_reduction parabolicSpacesComparison
    iwasawaSiegelReduction F G D.torus D.i D.ν D.reductive D.maximal D.generic D.reflections
    D.K D.iwasawa D.restriction).2
  obtain ⟨c,hred⟩ := exists_flagReduction D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction C₀ hCK T₀ hθ hb hcov hrel
  refine ⟨c,?_⟩
  intro p hp ω hω hΓ s M L f hf hc
  obtain ⟨E⟩ := hred p (fun a ha => hp ⟨a,ha⟩) (tsupport f) hc
  have hi := (E.integrable D.generic (regularPoint s).property hb hω hΓ hf hc
    (subset_tsupport f)).2.2
  have h := (flagIntegral_eq_orbital D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction p (regularPoint s) ω f M hb hω hΓ hf hc hi).1
  rw [L.flagOrbitalFunction_eq hω hΓ] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (show (L.covolume : ℂ) ≠ 0 by exact_mod_cast L.covolume_pos.ne')) _).mp h

/-- Full regular orbital integral including the determinant and the rational
centralizer covolume in the kernel of the height map. -/
def FlagMeasures.fullOrbital (ω : A →* Circle) (f : A → ℂ) (p : V D.torus) : ℂ :=
  (j : ℂ) * ((L.covolume : ℂ) * ∫ q, L.fullOrbitalFunction T ω f p q ∂T.fullOrbitMeasure M)

variable {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)
  (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1) (hr : SplitRegular θ)
  {f : AdelicGroupPoints F G → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)

include hZ hr hf hc in
set_option maxHeartbeats 900000 in
/-- Integration along one moving central fibre with its absolute bound. -/
theorem FlagMeasures.fullOrbitalFunction_fiber (p : V D.torus) (r : Y) :
    let u := fun q : Q => L.fullOrbitalFunction T ω f p ((e) (q,r))
    Integrable u T.moving ∧
    (∫ q, u q ∂T.moving) = ((j)⁻¹ : ℝ) * L.heightOrbitalFunction ω f p r ∧
    (∫ q, ‖u q‖ ∂T.moving) ≤
      (j)⁻¹ * ‖L.heightOrbitalFunction ω (fun a => (‖f a‖ : ℂ)) p r‖ := by
  let g := r.out.val⁻¹ * (d) * (τ) r.out.val
  let k := L.heightWeight ω p r.out * (ω r.out.val : ℂ)
  intro u
  have hu : u = fun q => k * T.movingAverage f g q :=
    funext fun q => L.fullOrbitalFunction_product T hZ f p q r
  obtain ⟨hi,he⟩ := T.integral_movingAverage hf hc hr g
  rw [hu]
  refine ⟨hi.const_mul k,?_,?_⟩
  · rw [integral_const_mul,he]
    change k * _ = _ * (L.heightWeight ω p r.out *
      ((ω r.out.val : ℂ) * average D.reductive f g))
    unfold k
    ring
  · simp only [norm_mul,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (T.integral_norm_movingAverage_le hf hc hr g)
      (norm_nonneg k)).trans ?_
    unfold heightOrbitalFunction orbitSummand k g
    simp only [norm_mul]
    exact le_of_eq (by ring)

include hω hZ hr hf hc in
set_option maxHeartbeats 1400000 in
/-- The norm-one integral for the absolute value suffices for full orbital
convergence and equality of the two normalizations. -/
theorem FlagMeasures.fullOrbital_eq_of_integrable (p : V D.torus)
    (hi : Integrable (L.heightOrbitalFunction ω (fun a => (‖f a‖ : ℂ)) p) M.orbital) :
    Integrable (L.fullOrbitalFunction T ω f p) (T.fullOrbitMeasure M) ∧
    L.fullOrbital T ω f p = L.heightOrbital ω f p := by
  have := T.haar
  have := fixedCentre_right θ T.fixed
  have := T.compatible.regular
  have := M.rightInvariant
  have := M.orbital_compatible.regular
  have : SigmaCompactSpace (Q) :=
    (movingChart D.reductive θ).isClosedEmbedding.sigmaCompactSpace
  have : SigmaFinite T.moving := inferInstance
  have : SigmaFinite M.orbital := inferInstance
  let u := L.fullOrbitalFunction T ω f p ∘ (e)
  have hm : StronglyMeasurable u :=
    ((L.measurable_fullOrbitalFunction T hω hf p).comp (e).continuous.measurable).stronglyMeasurable
  have hq := L.fullOrbitalFunction_fiber T hZ hr hf hc p
  have hu : Integrable u (T.moving.prod M.orbital) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall (fun r => (hq r).1),?_⟩
    refine (hi.norm.const_mul (j)⁻¹).mono' hm.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_of_nonneg (integral_nonneg fun q => norm_nonneg _)]
    exact (hq r).2.2
  have hem : MeasurableEmbedding (e) := (e).toMeasurableEquiv.measurableEmbedding
  refine ⟨hem.integrable_map_iff.mpr hu,?_⟩
  rw [fullOrbital,CentreMeasures.fullOrbitMeasure,hem.integral_map]
  change (j : ℂ) * ((L.covolume : ℂ) * ∫ x, u x ∂T.moving.prod M.orbital) = _
  rw [integral_prod_symm u hu]
  have he : (fun r => ∫ q, u (q,r) ∂T.moving) = fun r =>
      ((j)⁻¹ : ℝ) * L.heightOrbitalFunction ω f p r := funext fun r => (hq r).2.1
  rw [he,integral_const_mul,heightOrbital,Complex.ofReal_inv]
  have hj : (j : ℂ) ≠ 0 := by exact_mod_cast (jacobian_pos θ hr).ne'
  field_simp

variable (D b hθ hb) in
include hθ hb hr in
set_option maxHeartbeats 1400000 in
/-- Uniformly deep in the chamber the regular class polynomial is the
absolutely convergent full orbital term. -/
theorem integrated_regularFullOrbital :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ Z, ω a = 1) →
    ∀ (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s))
      (L : D.FlagMeasures b hθ hb s M) (T : CentreMeasures D.reductive θ) (f : tests F G),
    Integrable (L.fullOrbitalFunction T ω f.val p) (T.fullOrbitMeasure M) ∧
    D.integrated b ω (regularClass s).val f.val p = L.fullOrbital T ω f.val p := by
  obtain ⟨c₁,h₁⟩ := D.eventually_integrable_heightOrbitalFunction b hθ hb
  obtain ⟨c₂,h₂⟩ := D.integrated_regularHeightOrbital b hθ hb
  refine ⟨max c₁ c₂,?_⟩
  intro p hp ω hω hΓ hZ s M L T f
  have hf := f.property.1.1
  have hc := f.property.2.1
  have hi := h₁ p (hp.mono (le_max_left _ _)) ω hω hΓ s M L (fun a => (‖f.val a‖ : ℂ))
    (Complex.continuous_ofReal.comp hf.norm) (hc.norm.comp_left Complex.ofReal_zero)
  obtain ⟨hu,he⟩ := L.fullOrbital_eq_of_integrable T hω hZ hr hf hc p hi
  exact ⟨hu,(h₂ p (hp.mono (le_max_right _ _)) ω hω hΓ hZ s M L f).2.2.trans he.symm⟩

include hω hΓ hZ hr in
theorem FlagMeasures.fullOrbital_continues (f : tests F G) :
    D.chamber.Continues (Nat.card (Orbit b.perm)) (L.fullOrbital T ω f.val)
      (D.integrated b ω (regularClass s).val f.val) := by
  obtain ⟨c,hc⟩ := D.integrated_regularFullOrbital b hθ hb hr
  exact ⟨(L.heightOrbital_continues hω hΓ hZ f).1,
    c,fun p hp => (hc p hp ω hω hΓ hZ s M L T f).2.symm⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
