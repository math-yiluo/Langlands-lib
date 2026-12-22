import Langlands.TraceFormula.GeometricKernel.RelativeSplit
import Langlands.TraceFormula.GeometricKernel.ProperUnfolding
import Langlands.Global.AdelicRadicalCharacterProof
import Langlands.Global.AdelicSpectralLeviTestMajorant

/-! # Absolute integrability and the weighted split profile -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical NNReal ENNReal

namespace Langlands.TraceFormula.GeometricKernel.LeviCoordinates

open GroupScheme Global AdelicGroupPoints AdelicGroupPoints.ParabolicIwasawaMeasure PositiveRealTorus

private theorem drop_probability {N B M K : Type*}
    [MeasurableSpace N] [MeasurableSpace B] [MeasurableSpace M] [MeasurableSpace K]
    (dn : Measure N) (db : Measure B) (dm : Measure M) (dk : Measure K)
    [IsProbabilityMeasure dn] [SFinite db] [SFinite dm] [SFinite dk]
    (f : (N × (B × M)) × K → ℂ) (g : B × (M × K) → ℂ)
    (hg : ∀ z, f z = g (z.1.2.1, z.1.2.2, z.2)) :
    (Integrable f ((dn.prod (db.prod dm)).prod dk) ↔ Integrable g (db.prod (dm.prod dk))) ∧
    ∫ z, f z ∂((dn.prod (db.prod dm)).prod dk) = ∫ y, g y ∂(db.prod (dm.prod dk)) := by
  let e : (N × (B × M)) × K ≃ᵐ N × (B × (M × K)) :=
    MeasurableEquiv.prodAssoc.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl N) MeasurableEquiv.prodAssoc)
  have he : MeasurePreserving e ((dn.prod (db.prod dm)).prod dk) (dn.prod (db.prod (dm.prod dk))) :=
    ((MeasurePreserving.id dn).prod (measurePreserving_prodAssoc db dm dk)).comp
      (measurePreserving_prodAssoc dn (db.prod dm) dk)
  let v : N × (B × (M × K)) → ℂ := fun y => g y.2
  have hv : f = v ∘ e := funext hg
  rw [hv, he.integrable_comp_emb e.measurableEmbedding]
  refine ⟨Integrable.comp_snd_iff (NeZero.ne dn), ?_⟩
  refine (he.integral_comp' v).trans ?_
  simp only [v, integral_fun_snd, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private theorem transport_density {B X Y : Type*}
    [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    (db : Measure B) (dx : Measure X) (dy : Measure Y) [SFinite db] [SFinite dx] [SFinite dy]
    (e : X ≃ᵐ B) {c : ℝ≥0} (hc : 0 < c) (he : MeasurePreserving e (c • dx) db)
    {δ : B → ℝ≥0∞} (hδ : Measurable δ) (hfin : ∀ b, δ b ≠ ⊤) (g : B × Y → ℂ) :
    let w := fun z : X × Y => (δ (e z.1)).toReal • g (e z.1,z.2)
    (Integrable g ((db.withDensity δ).prod dy) ↔ Integrable w (dx.prod dy)) ∧
    ∫ y, g y ∂((db.withDensity δ).prod dy) = (c : ℂ) * ∫ z, w z ∂(dx.prod dy) := by
  intro w
  let p := e.prodCongr (MeasurableEquiv.refl Y)
  let d (z : X × Y) := δ (e z.1)
  have hd : Measurable d := hδ.comp (e.measurable.comp measurable_fst)
  have hh : MeasurePreserving p (((c • dx).withDensity (δ ∘ e)).prod dy) ((db.withDensity δ).prod dy) :=
    (StandardParabolicFamily.measurePreserving_withDensity_comp he hδ).prod (MeasurePreserving.id dy)
  have hlt : ∀ᵐ z ∂((c • dx).prod dy), d z < ⊤ := ae_of_all _ fun z => (hfin (e z.1)).lt_top
  rw [← hh.integrable_comp_emb p.measurableEmbedding, ← hh.integral_comp' g,
    prod_withDensity_left (hδ.comp e.measurable)]
  change (Integrable (g ∘ p) (((c • dx).prod dy).withDensity d) ↔ _) ∧
    (∫ z, (g ∘ p) z ∂(((c • dx).prod dy).withDensity d)) = _
  rw [integrable_withDensity_iff_integrable_smul' hd hlt,
    integral_withDensity_eq_integral_toReal_smul hd hlt, Measure.prod_smul_left]
  refine ⟨integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top, ?_⟩
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rfl

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
local instance : IsAffineHom (fam.M J).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

local notation "A" => AdelicGroupPoints F G
local notation "N" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))
local notation "B" => relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)
local notation "M₁" => normOneSubgroup F (fam.M J)
local notation "X" => fam.relativeSimpleRoots J → ℝ
local notation "δ" => relativePositiveDensity (fam.p J) (fam.l J) (fam.a J)
local notation "dY" => fam.leviCompactMeasure J hK
local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G
  (SubgroupFunctor.range (fam.iU J ≫ fam.p J))
local notation "Λ" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))

/-- The inverse parabolic modulus included in the profile, so that the
coroot coordinates carry plain volume. -/
def weightedProfile (f : A → ℂ) (z : X × (M₁ × K)) : ℂ :=
  (fam.relativeSplitCoordinateDensity J z.1).toReal • splitProfile fam J f z.1 z.2

local notation "W" => weightedProfile fam J (K := K)
local notation "dZ" => Measure.prod (volume : Measure X) dY
local notation "dU" => productMeasure fam J hK

set_option maxHeartbeats 800000 in
theorem exists_weightedProfile_comparison :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : A → ℂ, (∀ (n : N) (x : A), f (n.val * x) = f x) →
      (Integrable (f ∘ point fam J hK) dU ↔ Integrable (W f) dZ) ∧
      ∫ z, f (point fam J hK z) ∂dU = (c : ℂ) * ∫ y, W f y ∂dZ := by
  obtain ⟨_, hσ, c, hc, he, _⟩ := splitMeasure_spec fam J hK
  refine ⟨c, hc, fun f hn => ?_⟩
  let db := splitMeasure fam J hK
  let dm := (Measure.haar : Measure M₁).restrict (LeftCosetSpace.fundamentalDomain
    (rationalNormOneSubgroup F (fam.M J)) (isDiscrete_rationalNormOneSubgroup F (fam.M J)))
  let dk := compactHaarProbability F G K hK.isCompact
  let du := (dn).restrict (LeftCosetSpace.fundamentalDomain Λ
    (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))))
  let : IsProbabilityMeasure du := fam.isProbabilityMeasure_restrict_fundamentalDomain J
  let : IsFiniteMeasure dm := (fam.finiteMeasure_radicalLeviFundamentalDomains J).2
  let : IsProbabilityMeasure dk := compactHaarProbability_isProbabilityMeasure F G K hK.isCompact
  let : SigmaFinite db := hσ
  let : SigmaFinite (db.withDensity δ) := SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  let g (v : B × (M₁ × K)) := f (fam.relativeSplitPoint J v.1 *
    (AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J) v.2.1.val * v.2.2.val))
  have hg (z) : (f ∘ point fam J hK) z = g (z.1.2.1,z.1.2.2,z.2) := by
    rw [Function.comp_apply, point_eq, mul_assoc, hn, mul_assoc]
    rfl
  have hu := drop_probability du (db.withDensity δ) dm dk (f ∘ point fam J hK) g hg
  have hδ : Measurable δ := ENNReal.measurable_ofReal.comp
    ((continuous_inverseModulus (fam.l J)).measurable.comp
      ((positivePointMap F (fam.M J) (fam.A J) (fam.a J)).continuous.measurable.comp measurable_subtype_coe))
  have hw := transport_density db (volume : Measure X) (dm.prod dk)
    (fam.relativeSplitCoordinatesEquiv J).symm.toMeasurableEquiv hc he hδ
    (fun _ => ENNReal.ofReal_ne_top) g
  exact ⟨hu.1.trans hw.1, hu.2.trans hw.2⟩

theorem character_radical (hG : IsConnectedReductive G) {ω : A →* Circle}
    (hω : Continuous ω) (n : N) : ω n.val = 1 := by
  obtain ⟨u, hu⟩ := n.property
  have he : AdelicGroupPoints.map F (fam.U J) G (fam.iU J ≫ fam.p J) u = n.val := hu
  rw [← he]
  exact (adelicRadicalCharacter F G _ (fam.U J) (fam.p J) (fam.iU J) ω hG
    (fam.isCompatible J).parabolic (fam.isUnipotentRadical J) hω).1 u

end Langlands.TraceFormula.GeometricKernel.LeviCoordinates

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "Λ₀" => fun J => parabolicNormOneSubgroup D.i D.ν (R J)
local notation "μ₀" => fun J => parabolicNormOneQuotientMeasure D.i D.ν (R J) Measure.haar
local notation "f₀" => relativeIntegrand D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal
  D.ν D.generic
local notation "j₀" => connectedIndex b
local notation "W" => fun J => LeviCoordinates.weightedProfile fam₀ (j₀ J) (K := D.K)
local notation "dZ" => fun J => Measure.prod
  (volume : Measure (StandardParabolicFamily.relativeSimpleRoots fam₀ (j₀ J) → ℝ))
  (StandardParabolicFamily.leviCompactMeasure fam₀ (j₀ J) (K := D.K) D.iwasawa)

set_option maxHeartbeats 1200000 in
/-- The weighted profile detects absolute integrability on the parabolic
quotient, with a uniform change of normalization for the integral. -/
theorem relativeIntegral_weightedProfile (hb : b.Transports) (J : Index b.perm) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A),
      Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
      Continuous f → HasCompactSupport f →
      (∀ I : Index b.perm, ∀ p ∈ parabolic D.i D.ν (R I), ∀ r : lattice D.i D.ν (R I),
        p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s) →
      (∀ a ∈ Γ, ∀ p ∈ Γ, a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s) →
      ∀ (t : V D.torus) (z : A),
      (Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J t ω f s z q.out.val) (μ₀ J) ↔
        Integrable (W J (f₀ J t ω f s z)) (dZ J)) ∧
      D.relativeIntegral b ω s f z J t = (c : ℂ) * ∫ y, W J (f₀ J t ω f s z) y ∂(dZ J) := by
  obtain ⟨c, hc, hcomp⟩ := LeviCoordinates.exists_weightedProfile_comparison fam₀ (j₀ J)
    (K := D.K) D.iwasawa
  refine ⟨c, hc, ?_⟩
  intro ω f s hω hωΓ hωZ hf hcf hr hs t z
  have hq := relativeIntegrand_levi D.reductive D.maximal D.generic D.reflections b D.iwasawa
    D.restriction hb hω hωΓ hωZ hf hcf hr hs J t z
  suffices hi : ∀ (n : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((fam₀).iU (j₀ J) ≫ (fam₀).p (j₀ J)))) (x : A),
      f₀ J t ω f s z (n.val * x) = f₀ J t ω f s z x by
    have hw := hcomp _ hi
    exact ⟨hq.1.trans hw.1, hq.2.trans hw.2⟩
  intro n x
  have he : ((fam₀).iU (j₀ J) ≫ (fam₀).p (j₀ J) : (fam₀).U (j₀ J) ⟶ G) =
      Standard.unipotentHom D.i D.ν (R J) := Standard.unipotentToParabolic_comp D.i D.ν _
  have hn : n.val ∈ unipotent D.i D.ν (R J) := by
    have h := n.property
    generalize n.val = w at h ⊢
    rw [he] at h
    exact h
  have hu := relativeIntegrand_radical_mul D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction hb hω hωΓ hωZ hf hcf hr J ⟨n.val,hn⟩ t z x
  have hωN := LeviCoordinates.character_radical fam₀ (j₀ J) D.reductive hω n
  simpa only [hωN, Circle.coe_one, one_mul] using hu

end Langlands.TraceFormula.Ordinary.Truncation.Data
