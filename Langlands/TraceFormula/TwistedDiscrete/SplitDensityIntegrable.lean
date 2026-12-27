import Langlands.Global.AdelicParabolicQuotientSplitIntegral

/-! # Absolute integrability in the coroot coordinates at almost every boundary point -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands Langlands.Global Langlands.GroupScheme Langlands.Global.StandardParabolicFamily
open AdelicGroupPoints AdelicGroupPoints.ParabolicIwasawaMeasure PositiveRealTorus AdelicSubgroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "Pts" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "u" => fam.iU J
local notation "a" => fam.a J
set_option quotPrecheck false in
local notation "hM" => (fam.isCompatible J).levi.isConnectedReductive
local notation "rad" => SubgroupFunctor.range (u ≫ p)
local notation "N" => AdelicSubgroupPoints.adelicPoints F G rad
local notation "ΓN" => AdelicSubgroupPoints.rationalSubgroup F G rad
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "M₁" => normOneSubgroup F M
local notation "Γ" => parabolicRationalNormOneSubgroup p
local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G rad
local notation "mG" => map F M G (l ≫ p)
local notation "eB" => fam.relativeSplitCoordinatesEquiv J
local notation "fdN" => LeftCosetSpace.fundamentalDomain ΓN
  (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G rad)
local notation "fdM" => LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F M)
  (isDiscrete_rationalNormOneSubgroup F M)

local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
local instance : IsAffineHom (fam.M J).X.hom := (hM).isAffineHom
local instance : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
  Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
    (⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩ :
      ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J)) fam.connectedReductive
    (fam.isUnipotentRadical J)
local instance : IsClosedImmersion (u ≫ p).hom.hom.left := fam.closedU J
local instance splitRadicalPointsClosed : IsClosed (N : Set Pts) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (u ≫ p)
local instance : LocallyCompactSpace N := (splitRadicalPointsClosed fam J).locallyCompactSpace
local instance : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G rad) :=
  fam.compactSpace_radicalRationalQuotient J
/-- The value on the split component, including the modular density for Lebesgue
integration in relative coroot coordinates. -/
def splitDensityProfile (f : Pts → ℂ) (y : M₁ × K) (x : fam.relativeSimpleRoots J → ℝ) : ℂ :=
  (fam.relativeSplitCoordinateDensity J x).toReal •
    f (fam.relativeSplitPoint J ((eB).symm x) * (mG y.1.val * y.2.val))

/-- Absolute integrability on the quotient descends to almost every split fiber for
functions invariant under the adelic unipotent radical. -/
theorem integrable_splitDensityProfile {f : Pts → ℂ} (hf : Measurable f)
    (hinv : ∀ g₀ ∈ rationalImage F p, ∀ x, f (g₀ * x) = f x)
    (hN : ∀ (n : N) (x : Pts), f (n.val * x) = f x)
    (hint : Integrable (fun q : LeftCosetSpace Γ => f ((q.out : normOneSubgroup F G) : Pts))
      (LeftCosetSpace.haarQuotientMeasure Γ (isDiscrete_parabolicRationalNormOneSubgroup p))) :
    ∀ᵐ y ∂(fam.leviCompactMeasure J hK), Integrable (splitDensityProfile fam J f y) := by
  obtain ⟨da, hda, hsf, ⟨c, hc, hchart⟩, hshell⟩ :=
    fam.integral_parabolicQuotient_eq_shellCoordinates J hK
  have : SigmaFinite da := hsf
  have := fam.isProbabilityMeasure_restrict_fundamentalDomain J
  have : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure (rationalNormOneSubgroup F M)
      (isDiscrete_rationalNormOneSubgroup F M)) :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F M hM
  have : IsFiniteMeasure ((Measure.haar : Measure M₁).restrict fdM) :=
    isFiniteMeasure_restrict.mpr (LeftCosetSpace.haar_fundamentalDomain_ne_top _ _)
  let f₁ : normOneSubgroup F G → ℂ := fun x => f x.val
  have hf₁ : Measurable f₁ := hf.comp measurable_subtype_coe
  have hΓ : ∀ {x : normOneSubgroup F G}, x ∈ Γ → x.val ∈ rationalImage F p := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, rfl⟩
  have hinv₁ : ∀ (r : parabolicRationalNormOneSubgroup p) (x : normOneSubgroup F G),
      f₁ ((r : normOneSubgroup F G) * x) = f₁ x := fun r x => hinv _ (hΓ r.2) _
  obtain ⟨hI, -⟩ := hshell f₁ hf₁ hinv₁ hint
  let g : B → M₁ × K → ℂ := fun b y => f (fam.relativeSplitPoint J b * (mG y.1.val * y.2.val))
  have hgz : ∀ z, f₁ (fam.shellGroupCoordinates J hK z) = g z.1.2.1 (z.1.2.2, z.2) := by
    intro z
    change f (normOneRelativeParabolicGroupCoordinates p u l (fam.isUnipotentRadical J) a hM
      (fam.isCompatible J).splitComponent hK.isCompact z).val = _
    rw [normOneRelativeParabolicGroupCoordinates_val, mul_assoc, hN, mul_assoc]
    rfl
  have hprod := (integral_eq_integral_shellReorder ((dn).restrict fdN)
    (da.withDensity (relativePositiveDensity p l a)) ((Measure.haar : Measure M₁).restrict fdM)
    (compactHaarProbability F G K hK.isCompact) hI).1
  have hδ : Measurable (relativePositiveDensity p l a) :=
    ENNReal.measurable_ofReal.comp ((continuous_inverseModulus l).measurable.comp
      ((positivePointMap F M (fam.A J) a).continuous.measurable.comp measurable_subtype_coe))
  have hW : MeasurePreserving (eB).symm.toMeasurableEquiv
      ((c • (volume : Measure (fam.relativeSimpleRoots J → ℝ))).withDensity
        (fam.relativeSplitCoordinateDensity J))
      (da.withDensity (relativePositiveDensity p l a)) :=
    measurePreserving_withDensity_comp hchart hδ
  filter_upwards [hprod.prod_right_ae] with y hy
  obtain ⟨n, hn⟩ := hy.prod_left_ae.exists
  have hgy : Integrable (fun b => g b y) (da.withDensity (relativePositiveDensity p l a)) := by
    refine hn.congr (Filter.Eventually.of_forall fun b => ?_)
    exact hgz ((n, (b, y.1)), y.2)
  have hpre := (hW.integrable_comp_emb (eB).symm.toMeasurableEquiv.measurableEmbedding).mpr hgy
  have hi := (integrable_withDensity_iff_integrable_smul'
    (fam.measurable_relativeSplitCoordinateDensity J)
    (Filter.Eventually.of_forall fun x => lt_top_iff_ne_top.mpr
      (fam.relativeSplitCoordinateDensity_ne_top J x))).mp hpre
  exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).mp hi

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
