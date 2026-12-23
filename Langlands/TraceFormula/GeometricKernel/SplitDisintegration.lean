import Langlands.TraceFormula.GeometricKernel.ConjugationWeight
import Langlands.Global.HermitianFrameProduct

/-! # Haar measure on the complementary split directions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

open scoped NNReal

private theorem exists_complement_measure {Y V X : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (e : (Y × V) ≃ₗ[ℝ] X) (dy : Measure Y) (dx : Measure X)
    [dy.IsAddHaarMeasure] [dx.IsAddHaarMeasure] :
    ∃ dv : Measure V, dv.IsAddHaarMeasure ∧ SigmaFinite dv ∧ MeasurePreserving e (dy.prod dv) dx := by
  let := FiniteDimensional.proper ℝ Y
  let := FiniteDimensional.proper ℝ V
  let := FiniteDimensional.proper ℝ X
  let c := e.toContinuousLinearEquiv
  let d := dx.map c.symm
  let : d.IsAddHaarMeasure := c.symm.isAddHaarMeasure_map dx
  obtain ⟨dv,hv,he⟩ := WeilSiegel.exists_addHaar_prod_right dy d
  refine ⟨dv,hv,inferInstance,?_⟩
  rw [he]
  have h : MeasurePreserving c.symm dx d := ⟨c.symm.continuous.measurable,rfl⟩
  exact h.symm c.symm.toHomeomorph.toMeasurableEquiv

private theorem product_comparison {Y V X B : Type}
    [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace B]
    (dy : Measure Y) (dv : Measure V) (dx : Measure X) (db : Measure B)
    [SFinite dy] [SFinite dv] [SFinite dx] [SFinite db]
    (e : (Y × V) ≃ᵐ X) (he : MeasurePreserving e (dy.prod dv) dx) (f : X × B → ℂ) :
    let g := fun q : Y × (V × B) => f (e (q.1,q.2.1),q.2.2)
    (Integrable f (dx.prod db) ↔ Integrable g (dy.prod (dv.prod db))) ∧
    ∫ u, f u ∂(dx.prod db) = ∫ q, g q ∂(dy.prod (dv.prod db)) := by
  let a : (Y × (V × B)) ≃ᵐ X × B := MeasurableEquiv.prodAssoc.symm.trans
    (e.prodCongr (MeasurableEquiv.refl B))
  have ha : MeasurePreserving a (dy.prod (dv.prod db)) (dx.prod db) :=
    (he.prod (MeasurePreserving.id db)).comp
      ((measurePreserving_prodAssoc dy dv db).symm MeasurableEquiv.prodAssoc)
  exact ⟨(ha.integrable_comp_emb a.measurableEmbedding).symm, (ha.integral_comp' f).symm⟩

private theorem finite_levi_compact {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (J : Global.StandardIndex F G fam.i fam.ν)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K) :
    IsFiniteMeasure (fam.leviCompactMeasure J hK) := by
  let := (fam.finiteMeasure_radicalLeviFundamentalDomains J).2
  let := compactHaarProbability_isProbabilityMeasure F G K hK.isCompact
  unfold StandardParabolicFamily.leviCompactMeasure
  infer_instance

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
local notation "X" => fun J => (StandardParabolicFamily.relativeSimpleRoots fam₀ (j₀ J) → ℝ)
local notation "v₀" => splitHeight D b
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "Y" => Relative b.perm
local notation "s₀" => splitSection D b
local notation "p₀" => splitProjection D b
local notation "g₀" => splitGamma D b

local instance : Fintype (Orbit b.perm) := orbitFintype D.reductive D.maximal b
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "Λ₀" => fun J => parabolicNormOneSubgroup D.i D.ν (R J)
local notation "μ₀" => fun J => parabolicNormOneQuotientMeasure D.i D.ν (R J) Measure.haar
local notation "f₀" => relativeIntegrand D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "W" => fun J => LeviCoordinates.weightedProfile fam₀ (j₀ J) (K := D.K)
local notation "M₁" => fun J => normOneSubgroup F (StandardParabolicFamily.M fam₀ (j₀ J))
local notation "dy" => orbitVolume D b
local notation "V₀" => fun J => LinearMap.ker (p₀ J)
local notation "dB" => fun J => StandardParabolicFamily.leviCompactMeasure fam₀ (j₀ J) (K := D.K) D.iwasawa
local notation "D₀" => relativeDiagonal D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction

set_option maxHeartbeats 800000 in
private theorem exists_splitFiberMeasure (J : Index b.perm) :
    ∃ dv : Measure (V₀ J), dv.IsAddHaarMeasure ∧ SigmaFinite dv ∧
      MeasurePreserving (D.splitEquiv b J) ((dy J).prod dv) (volume : Measure (X J)) :=
  exists_complement_measure (D.splitEquiv b J) (dy J) (volume : Measure (X J))

/-- The kernel Haar measure normalized by the fixed section, orbit weights
and ordinary coroot volume. -/
def splitFiberMeasure (J : Index b.perm) : Measure (V₀ J) :=
  (D.exists_splitFiberMeasure b J).choose

local notation "dv" => splitFiberMeasure D b

instance splitFiberMeasure_isAddHaarMeasure (J : Index b.perm) : (dv J).IsAddHaarMeasure :=
  (D.exists_splitFiberMeasure b J).choose_spec.1

instance splitFiberMeasure_sigmaFinite (J : Index b.perm) : SigmaFinite (dv J) :=
  (D.exists_splitFiberMeasure b J).choose_spec.2.1

theorem measurePreserving_splitEquiv (J : Index b.perm) :
    MeasurePreserving (D.splitEquiv b J) ((dy J).prod (dv J)) (volume : Measure (X J)) :=
  (D.exists_splitFiberMeasure b J).choose_spec.2.2

/-- Remaining space after isolating the fixed coordinates. -/
abbrev SplitFiber (J : Index b.perm) := V₀ J × (M₁ J × D.K)

/-- Kernel measure times the norm-one Levi fundamental domain and compact measure. -/
def fiberMeasure (J : Index b.perm) : Measure (D.SplitFiber b J) := (dv J).prod (dB J)

local notation "dr" => fiberMeasure D b

instance fiberMeasure_sigmaFinite (J : Index b.perm) : SigmaFinite (dr J) := by
  let : IsFiniteMeasure (dB J) := finite_levi_compact fam₀ (j₀ J) (K := D.K) D.iwasawa
  unfold fiberMeasure
  infer_instance

/-- Weighted relative diagonal at fixed and complementary coordinates. -/
def fiberDiagonal (J : Index b.perm) (t : V D.torus) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
    (y : Y J) (r : D.SplitFiber b J) : ℂ :=
  W J (D₀ J t ω f s) (D.splitEquiv b J (y,r.1), r.2)

local notation "d₀" => fiberDiagonal D b

/-- Integrand with the translated orbit cutoff in the first variable. -/
def fiberIntegrand (J : Index b.perm) (t : V D.torus) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
    (z : A) (q : Y J × D.SplitFiber b J) : ℂ :=
  d₀ J t ω f s q.1 q.2 * D.orbitGamma b J z (q.1 - L₀ J t) q.2.2.2

local notation "u₀" => fiberIntegrand D b

set_option maxHeartbeats 1200000 in
theorem weightedProfile_fiber (J : Index b.perm) (t : V D.torus) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) (z : A) :
    let h := W J (f₀ J t ω f s z)
    let dZ := (volume : Measure (X J)).prod (dB J)
    (Integrable h dZ ↔ Integrable (u₀ J t ω f s z) ((dy J).prod (dr J))) ∧
    ∫ p, h p ∂dZ = ∫ q, u₀ J t ω f s z q ∂((dy J).prod (dr J)) := by
  intro h dZ
  let : IsFiniteMeasure (dB J) := finite_levi_compact fam₀ (j₀ J) (K := D.K) D.iwasawa
  let e := (D.splitEquiv b J).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : u₀ J t ω f s z = fun q => h (e (q.1,q.2.1),q.2.2) := by
    funext q
    unfold fiberIntegrand fiberDiagonal orbitGamma
    rw [← D.splitGamma_equiv b J t z (q.1,q.2.1) q.2.2.2]
    exact (D.weightedProfile_eq_mul_splitGamma b J t ω f s z (D.splitEquiv b J (q.1,q.2.1))
      q.2.2.1 q.2.2.2).symm
  rw [he]
  exact product_comparison (dy J) (dv J) volume (dB J) e (D.measurePreserving_splitEquiv b J) h

set_option maxHeartbeats 1200000 in
/-- Disintegration of the relative integral with a common normalization. -/
theorem relativeIntegral_fiber (hb : b.Transports) (J : Index b.perm) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A),
      Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
      Continuous f → HasCompactSupport f →
      (∀ I : Index b.perm, ∀ p ∈ parabolic D.i D.ν (R I), ∀ r : lattice D.i D.ν (R I),
        p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s) →
      (∀ a ∈ Γ, ∀ p ∈ Γ, a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s) →
      ∀ (t : V D.torus) (z : A),
      (Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J t ω f s z q.out.val) (μ₀ J) ↔
        Integrable (u₀ J t ω f s z) ((dy J).prod (dr J))) ∧
      D.relativeIntegral b ω s f z J t = (c : ℂ) * ∫ q, u₀ J t ω f s z q ∂((dy J).prod (dr J)) := by
  obtain ⟨c,hc,h⟩ := D.relativeIntegral_weightedProfile b hb J
  refine ⟨c,hc,?_⟩
  intro ω f s hω hωΓ hωZ hf hcf hr hs t z
  have hq := h ω f s hω hωΓ hωZ hf hcf hr hs t z
  have hw := D.weightedProfile_fiber b J t ω f s z
  exact ⟨hq.1.trans hw.1, hq.2.trans (congrArg (fun a => (c : ℂ) * a) hw.2)⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
