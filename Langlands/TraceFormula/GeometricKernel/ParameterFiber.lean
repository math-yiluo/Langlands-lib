import Langlands.TraceFormula.GeometricKernel.ParameterDiagonal
import Langlands.TraceFormula.GeometricKernel.DisplacementWeight
import Langlands.TraceFormula.GeometricKernel.FiberInvariance

/-! # Separation of the change-of-parameter integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical NNReal

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
open ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal
  D.ν D.generic
local notation "j₀" => connectedIndex b
local notation "v₀" => splitHeight D b
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "Y" => Relative b.perm
private local instance : Fintype (Orbit b.perm) := orbitFintype D.reductive D.maximal b
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "μ₀" => fun J => parabolicNormOneQuotientMeasure D.i D.ν (R J) Measure.haar
local notation "W" => fun J => LeviCoordinates.weightedProfile fam₀ (j₀ J) (K := D.K)
local notation "dy" => orbitVolume D b
local notation "dB" => fun J => StandardParabolicFamily.leviCompactMeasure fam₀ (j₀ J) (K := D.K) D.iwasawa
local notation "D₀" => relativeDiagonal D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction

local notation "dr" => fiberMeasure D b
local notation "d₀" => fiberDiagonal D b
local notation "B" => SplitFiber D b
local notation "u₀" => parameterIntegrand D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "a₀" => fun J => StandardParabolicFamily.relativeSplitAdelicPoint fam₀ (j₀ J)
local notation "mG" => fun J => AdelicGroupPoints.map F (StandardParabolicFamily.M fam₀ (j₀ J)) G
  (StandardParabolicFamily.l fam₀ (j₀ J) ≫ StandardParabolicFamily.p fam₀ (j₀ J))
local notation "Γ₀" => gamma D.reductive D.maximal D.generic D.reflections b
local notation "Λ₀" => fun J => parabolicNormOneSubgroup D.i D.ν (R J)
local notation "dv" => splitFiberMeasure D b
local notation "X₀" => fun J => (StandardParabolicFamily.relativeSimpleRoots fam₀ (j₀ J) → ℝ)
local notation "dZ" => fun J => Measure.prod (volume : Measure (X₀ J)) (dB J)

/-- Quotient-to-profile normalization from the Levi coordinate formula. -/
def parameterFactor (J : Index b.perm) : ℝ≥0 :=
  (LeviCoordinates.exists_weightedProfile_comparison fam₀ (j₀ J) (K := D.K) D.iwasawa).choose

theorem parameterFactor_pos (J : Index b.perm) : 0 < D.parameterFactor b J :=
  (LeviCoordinates.exists_weightedProfile_comparison fam₀ (j₀ J) (K := D.K) D.iwasawa).choose_spec.1

/-- Gamma cutoff on the first factor after splitting the real coroot coordinates. -/
def parameterCutoff (J : Index b.perm) (t X : V D.torus) (y : Y J) : ℂ :=
  (Γ₀ (v₀ J (D.splitEquiv b J (y,0)) - t) X J Set.univ : ℂ)

local notation "g₀" => parameterCutoff D b

omit [LocallyOfFiniteType G.X.hom] in
private theorem compact_height_eq_zero (k : D.K) : ht k.val = 0 := by
  have hk : D.iwasawa.height k.val = 0 := by
    rw [D.iwasawa.height_eq (q := 1) k.property (by rw [map_one, one_mul]), characterLog_one]
  simp only [height, hk, toA0, map_zero, LinearMap.zero_comp]

theorem integral_parameterCutoff (J : Index b.perm) (t X : V D.torus) :
    Integrable (g₀ J t X) (dy J) ∧ ∫ y, g₀ J t X y ∂(dy J) = D.displacementWeight b J X := by
  have h := D.integral_displacedGamma b J t X 0 1 1
  simp only [mul_one, D.compact_height_eq_zero, sub_zero] at h
  exact h

set_option maxHeartbeats 800000 in
theorem weightedProfile_parameterIntegrand (J : Index b.perm) (t X : V D.torus)
    (ω : A →* Circle) (f : A → ℂ) (s : Set A) (y : Y J) (r : B J) :
    W J (u₀ J t X ω f s) (D.splitEquiv b J (y,r.1),r.2) = g₀ J t X y * d₀ J t ω f s y r := by
  let u := D.splitEquiv b J (y,r.1)
  let k := r.2.2
  let x := a₀ J u * (mG J r.2.1.val * k.val)
  have he : L₀ J (ht x - t) = L₀ J (v₀ J (D.splitEquiv b J (y,0)) - t) := by
    unfold x
    rw [map_sub, D.project_height_split_mul, D.compact_height_eq_zero, add_zero, map_sub]
    change D.splitProjection b J u - L₀ J t = D.splitProjection b J (D.splitEquiv b J (y,0)) - L₀ J t
    unfold u
    rw [D.splitProjection_equiv, D.splitProjection_equiv]
  have hg : Γ₀ (ht x - t) X J Set.univ = Γ₀ (v₀ J (D.splitEquiv b J (y,0)) - t) X J Set.univ := by
    apply gamma_congr _ _ _ _ _ _ he
    rw [map_sub _ _ X, map_sub _ _ X, he]
  rw [mul_comm]
  dsimp only [fiberDiagonal, LeviCoordinates.weightedProfile, LeviCoordinates.splitProfile,
    parameterIntegrand]
  rw [← smul_mul_assoc]
  exact congrArg (fun z : ℤ => d₀ J t ω f s y r * (z : ℂ)) hg

variable {ω : AdelicGroupPoints F G →* Circle} {f : AdelicGroupPoints F G → ℂ}
  {s : Set (AdelicGroupPoints F G)}
  (hb : b.Transports) (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hf : Continuous f) (hc : HasCompactSupport f)
  (hr : ∀ I : Index b.perm, ∀ p ∈ parabolic D.i D.ν (roots b.perm I), ∀ r : lattice D.i D.ν (roots b.perm I),
        p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s)
  (hs : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ∀ p ∈ AdelicGroupPoints.rationalSubgroup F G,
    a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s)

include hb hω hωΓ hωZ hf hc hr

set_option maxHeartbeats 1200000 in
theorem integral_parameterProfile (J : Index b.perm) (t X : V D.torus)
    (hint : Integrable (d₀ J t ω f s 0) (dr J)) :
    Integrable (W J (u₀ J t X ω f s)) (dZ J) ∧
    ∫ z, W J (u₀ J t X ω f s) z ∂(dZ J) = D.displacementWeight b J X *
      ∫ r, d₀ J t ω f s 0 r ∂(dr J) := by
  let : IsFiniteMeasure (dB J) := by
    let := ((fam₀).finiteMeasure_radicalLeviFundamentalDomains (j₀ J)).2
    let := compactHaarProbability_isProbabilityMeasure F G D.K D.iwasawa.isCompact
    unfold StandardParabolicFamily.leviCompactMeasure
    infer_instance
  let e := (D.splitEquiv b J).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let a : (Y J × B J) ≃ᵐ X₀ J ×
      (↥(normOneSubgroup F (StandardParabolicFamily.M fam₀ (j₀ J))) × D.K) :=
    MeasurableEquiv.prodAssoc.symm.trans (e.prodCongr (MeasurableEquiv.refl _))
  have hp : MeasurePreserving a ((dy J).prod (dr J)) (dZ J) :=
    ((D.measurePreserving_splitEquiv b J).prod (MeasurePreserving.id (dB J))).comp
      ((measurePreserving_prodAssoc (dy J) (dv J) (dB J)).symm MeasurableEquiv.prodAssoc)
  have he : (W J (u₀ J t X ω f s)) ∘ a = fun q => g₀ J t X q.1 * d₀ J t ω f s 0 q.2 := by
    funext q
    exact (D.weightedProfile_parameterIntegrand b J t X ω f s q.1 q.2).trans (congrArg
      (g₀ J t X q.1 * ·) (D.fiberDiagonal_eq_zero_coord b hb J hω hωΓ hωZ hf hc hr t q.1 q.2))
  obtain ⟨hi,hv⟩ := D.integral_parameterCutoff b J t X
  constructor
  · apply (hp.integrable_comp_emb a.measurableEmbedding).mp
    rw [he]
    exact hi.mul_prod hint
  · rw [← hp.integral_comp' (W J (u₀ J t X ω f s)), ← hv]
    change ∫ q, (W J (u₀ J t X ω f s) ∘ a) q ∂((dy J).prod (dr J)) = _
    rw [he, integral_prod_mul]

include hs in
set_option maxHeartbeats 1400000 in
/-- Absolute integrability and separation of the parabolic quotient integral
for every displacement given an integrable diagonal at the zero coordinate. -/
theorem integral_parameterIntegrand (J : Index b.perm) (t X : V D.torus)
    (hint : Integrable (d₀ J t ω f s 0) (dr J)) :
    Integrable (fun q : LeftCosetSpace (Λ₀ J) => u₀ J t X ω f s q.out.val) (μ₀ J) ∧
    ∫ q, u₀ J t X ω f s q.out.val ∂(μ₀ J) = (D.parameterFactor b J : ℂ) *
      (D.displacementWeight b J X * ∫ r, d₀ J t ω f s 0 r ∂(dr J)) := by
  have hk := parabolic_kernel_invariance D.reductive D.maximal D.generic b hb hω hωΓ hωZ hf hc hr hs
  have hm := continuous_kernel D.reductive D.maximal D.generic b hb hω hωΓ hωZ hf hc hr
  have hlevi := LeviCoordinates.integrable_iff_and_integral_eq fam₀ (j₀ J) (K := D.K) D.iwasawa
    (isDiscrete_parabolicNormOneSubgroup D.i D.ν (R J))
    (parabolicNormOne_eq D.reductive D.maximal D.generic b J)
    (measurable_parameterIntegrand D.reductive D.maximal D.generic D.reflections b D.iwasawa
      D.restriction hm J t X) (by
      intro r x
      obtain ⟨a, ha, he⟩ := r.property.2
      change a.val = r.val.val at he
      change u₀ J t X ω f s (r.val.val * x.val) = _
      rw [← he]
      exact parameterIntegrand_mul D.reductive D.maximal D.generic D.reflections b D.iwasawa
        D.restriction hk J t X ha x.val)
  have hw := (LeviCoordinates.exists_weightedProfile_comparison fam₀ (j₀ J)
    (K := D.K) D.iwasawa).choose_spec.2 (u₀ J t X ω f s) (by
    intro n x
    have he : ((fam₀).iU (j₀ J) ≫ (fam₀).p (j₀ J) : (fam₀).U (j₀ J) ⟶ G) =
        Standard.unipotentHom D.i D.ν (R J) := Standard.unipotentToParabolic_comp D.i D.ν _
    have hn : n.val ∈ unipotent D.i D.ν (R J) := by
      have h := n.property
      generalize n.val = w at h ⊢
      rw [he] at h
      exact h
    have hu := relativeDiagonal_radical_mul D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction hb hω hωΓ hωZ hf hc hr J ⟨n.val,hn⟩ t x
    have hωN := LeviCoordinates.character_radical fam₀ (j₀ J) D.reductive hω n
    have hht := Idempotence.height_radical_mul D.reductive D.maximal D.generic D.iwasawa
      D.restriction (roots_subset b.perm J) ⟨n.val,hn⟩ x
    simp only [parameterIntegrand, parameterGamma, hht, hu, hωN, Circle.coe_one, one_mul])
  have hp := D.integral_parameterProfile b hb hω hωΓ hωZ hf hc hr J t X hint
  exact ⟨hlevi.1.mpr (hw.1.mpr hp.1), hlevi.2.trans (hw.2.trans
    (congrArg (fun z => (D.parameterFactor b J : ℂ) * z) hp.2))⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
