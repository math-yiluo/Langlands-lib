import Langlands.TraceFormula.FundamentalLemmaGlobalizationReduction
import Langlands.TraceFormula.RationalAuxiliaryNeighborhoods
import Langlands.TraceFormula.FiniteBaseChangeLocalGroups
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesSelectionTestReduction
import Langlands.BaseChange.SplitCuspidalCalibration

/-! # The rational spherical comparison with two split auxiliary places -/

noncomputable section

universe u v

open MeasureTheory MeasureTheory.Measure
open scoped NumberField

namespace Langlands.TraceFormula

open Langlands.BaseChange Langlands.Global Langlands.HarmonicAnalysis
open Langlands.JacquetLanglands Langlands.QuotientIntegration Langlands.Unramified

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private local instance {S : Type} [CommRing S] [TopologicalSpace S] (rank : ℕ) :
    MeasurableSpace (GeneralLinear rank S) := borel _
private local instance {S : Type} [CommRing S] [TopologicalSpace S] (rank : ℕ) :
    BorelSpace (GeneralLinear rank S) := ⟨rfl⟩

private local instance {K L : Type} [Field K] [Field L] [NumberField K] [Algebra K L]
    (v : FinitePlace K) : Algebra (FiniteCompletion K v) (LocalBaseChangeAlgebra K L (.inr v)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)

set_option hygiene false in
local notation "A" => fun w : FinitePlace K => FiniteCompletion K w
set_option hygiene false in
local notation "B" => fun w : FinitePlace K => LocalBaseChangeAlgebra K L (Sum.inr w)
set_option hygiene false in
local notation "lowerAt" => fun (w : FinitePlace K) (x : GeneralLinear (r + 1) K) =>
  Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K w)) x
set_option hygiene false in
local notation "upperAt" => fun (w : FinitePlace K) (x : GeneralLinear (r + 1) L) =>
  Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (Sum.inr w)).toRingHom x

/-- The comparison at one rational norm pair with prescribed auxiliary
cuspidal and orbit cutoff places. The cusp factor is fixed before the rational
pair. At that pair it has value one and nonzero compatible orbital integrals. -/
def RationalSphericalConcordanceAtAuxiliaryPairStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (m r : ℕ),
    IsCyclicAlgebra σ (m + 1) →
    E.canonicalTopologicalData.ramificationIndex = F.canonicalTopologicalData.ramificationIndex →
    ∀ (b : SphericalHeckeAlgebra E r →ₐ[ℂ] SphericalHeckeAlgebra F r),
      IsUnramifiedBaseChangeHom F E (m + 1) r b → ∀ φ : SphericalHeckeAlgebra E r,
    ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
      [Algebra K L] [FiniteDimensional K L] (σK : L ≃ₐ[K] L),
      IsCyclicAlgebra σK (m + 1) →
      (∀ w : InfinitePlace K, IsCyclicShiftSplit K L w.Completion σK (m + 1)) →
      (∀ (s : Finset (FinitePlace K)) (N : ℕ),
        ∃ w : FinitePlace K, w ∉ s ∧ N ≤ Ideal.absNorm w.asIdeal ∧
          (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal).IsPrime) →
    ∀ (v₀ vCusp vEll : FinitePlace K), vCusp ≠ v₀ → vEll ≠ v₀ → vEll ≠ vCusp →
      IsCyclicShiftSplit K L (A vCusp) σK (m + 1) →
      IsCyclicShiftSplit K L (A vEll) σK (m + 1) →
    ∀ (eF : A v₀ ≃+* F.Carrier) (eE : B v₀ ≃+* E.Carrier)
      (heF : Continuous eF) (heF' : Continuous eF.symm)
      (heE : Continuous eE) (heE' : Continuous eE.symm),
      (∀ a : A v₀, eE (algebraMap (A v₀) (B v₀) a) = algebraMap F.Carrier E.Carrier (eF a)) →
      (∀ a : B v₀, eE (localGalois K L σK (.inr v₀) a) = σ (eE a)) →
    let Gc := GeneralLinear (r + 1) (A vCusp)
    let Ec := GeneralLinear (r + 1) (Fin (m + 1) → A vCusp)
    ∀ (ρF : Measure Gc) [ρF.IsHaarMeasure] (ρE : Measure Ec) [ρE.IsHaarMeasure]
      (ψ : Fin (m + 1) → SchwartzBruhat Gc),
    let cuspF := convolutionProduct ρF ψ
    let cuspE := splitTensor fun j => (ψ j : Gc → ℂ)
    AreConcordant (splitCyclicShift (A vCusp) (m + 1)) (m + 1) ρF ρE cuspE cuspF →
    HasVanishingConstantTerms (ψ 0 : Gc → ℂ) →
    HasVanishingConstantTerms (cuspF : Gc → ℂ) →
    ∀ (δ : GeneralLinear (r + 1) L) (γ : GeneralLinear (r + 1) K),
      IsNormAssociated σK (m + 1) δ γ → IsRegularSemisimple γ →
      IsRegularElliptic (lowerAt v₀ γ) →
      IsRegularElliptic (lowerAt vCusp γ) →
      IsRegularElliptic (lowerAt vEll γ) →
      cuspF (lowerAt vCusp γ) = 1 →
      (∀ (ambient : Measure Gc) [ambient.IsHaarMeasure]
        (centralizer : Measure (glCentralizer (lowerAt vCusp γ))) [centralizer.IsHaarMeasure]
        [centralizer.IsMulRightInvariant] (quotient : Measure (LeftQuotient (glCentralizer (lowerAt vCusp γ)))),
        IsCompatible (glCentralizer (lowerAt vCusp γ)) ambient centralizer quotient →
        orbitalIntegral (lowerAt vCusp γ) quotient cuspF ≠ 0) →
      ConcordAt σ (m + 1) (sphericalHaar F r) (sphericalHaar E r) ⇑φ ⇑(b φ)
        (generalLinearRingEquiv eE heE heE' (upperAt v₀ δ))
        (generalLinearRingEquiv eF heF heF' (lowerAt v₀ γ))

private theorem cuspOrbitalNonvanishing_anyHaar
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (γ : G) (ρ ρ' : Measure G) [ρ.IsHaarMeasure] [ρ'.IsHaarMeasure] (f : G → ℂ) :
    let C := twistedCentralizer (MonoidHom.id G) γ
    ∀ (_h : ∀ (η : Measure C) [η.IsHaarMeasure] [η.IsMulRightInvariant]
      (ν : Measure (LeftQuotient C)), IsCompatible C ρ η ν → orbitalIntegral γ ν f ≠ 0)
    (η : Measure C) [η.IsHaarMeasure] [η.IsMulRightInvariant]
      (ν : Measure (LeftQuotient C)), IsCompatible C ρ' η ν → orbitalIntegral γ ν f ≠ 0 := by
  intro C h η _ _ ν hν
  let c := haarScalarFactor ρ ρ'
  have hc : c ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure ρ ρ').ne'
  have hScale : ρ = c • ρ' := isMulLeftInvariant_eq_smul ρ ρ'
  have hν' : IsCompatible C ρ η (c • ν) := hScale ▸ DiscreteSeriesSelection.isCompatible_nnreal_smul hν hc
  intro hz
  apply h η (c • ν) hν'
  rw [DiscreteSeriesSelection.orbitalIntegral_nnreal_smul, hz, mul_zero]

/-- Choose split cuspidal and cutoff places by avoidance, then use the open
selection set of the split cusp test as the auxiliary neighborhood. -/
theorem rationalSphericalConcordanceNearElliptic_of_auxiliaryPairs
    (hComparison : RationalSphericalConcordanceAtAuxiliaryPairStatement.{u, v}) :
    RationalSphericalConcordanceNearEllipticStatement.{u, v} := by
  classical
  intro p _ F E _ _ σ l r hσ hUnram b hb φ K L _ _ _ _ _ _ σK hσK hArch hAvailable hInert
    v₀ eF eE heF heF' heE heE' hScalar hTwist δ₀ γ₀ hAssoc₀ hEll₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hσ.pos)
  obtain ⟨vCusp, hCusp₀, _, hSplitCusp⟩ := hAvailable {v₀} 0
  obtain ⟨vEll, hDist, _, hSplitEll⟩ := hAvailable {v₀, vCusp} 0
  have hCusp₀' : vCusp ≠ v₀ := by simpa using hCusp₀
  have hEll₀' : vEll ≠ v₀ := fun hv => hDist (by simp [hv])
  have hEllCusp : vEll ≠ vCusp := fun hv => hDist (by simp [hv])
  let A₁ := FiniteCompletion K vCusp
  let : ValuativeRel A₁ := (CompletionPadic.topologicalData vCusp).valuativeRel
  let : IsNonarchimedeanLocalField A₁ := (CompletionPadic.topologicalData vCusp).localField
  let : CharZero A₁ := charZero_of_injective_algebraMap (algebraMap K A₁).injective
  let G₁ := GeneralLinear (r + 1) A₁
  let : T2Space G₁ := LocalFieldTopology.generalLinear_t2Space A₁ (r + 1)
  let : LocallyCompactSpace G₁ := LocalFieldTopology.generalLinear_locallyCompactSpace A₁ (r + 1)
  let : SecondCountableTopology G₁ :=
    LocalFieldTopology.generalLinear_secondCountableTopology A₁ (r + 1)
  let ρF : Measure G₁ := Measure.haar
  obtain ⟨ρE, ψ, V₁, hρE, _, hMatch, _, hUpper, hLower, hOpen, hNonempty, hV₁⟩ :=
    splitCuspidalCalibration A₁ r m ρF
  let := hρE
  obtain ⟨s, hv₀, hvCusp, hvEll, δs, γs, U, V, hδ, hγ, hAssoc, hReg, hU, hV, hCusp,
    hDistEll, hCutoff⟩ :=
    rationalAuxiliaryNeighborhoods K L σK m r v₀ vCusp vEll hCusp₀' hEll₀' hEllCusp
      hSplitCusp hSplitEll δ₀ γ₀ hAssoc₀ hEll₀ V₁ hOpen hNonempty (fun g hg => (hV₁ g hg).1)
  refine ⟨s, hv₀, δs, γs, U, V, hδ, hγ, hAssoc, fun w => (hReg w).1, hU, hV, ?_⟩
  intro δ γ hAssocR hRegR hNeigh
  have hCus := (hNeigh ⟨vCusp, hvCusp⟩).2
  rw [hCusp] at hCus
  obtain ⟨hEllCuspR, hValue, hOrbital⟩ := hV₁ (lowerAt vCusp γ) hCus
  refine hComparison p F E σ m r hσ hUnram b hb φ K L σK hσK hArch hInert
    v₀ vCusp vEll hCusp₀' hEll₀' hEllCusp hSplitCusp hSplitEll
    eF eE heF heF' heE heE' hScalar hTwist ρF ρE ψ hMatch hUpper hLower
    δ γ hAssocR hRegR (hDistEll _ (hNeigh ⟨v₀, hv₀⟩).2) hEllCuspR
    (hCutoff _ (hNeigh ⟨vEll, hvEll⟩).2) hValue ?_
  intro ambient _ centralizer _ _ quotient hQuotient
  exact cuspOrbitalNonvanishing_anyHaar _ ρF ambient _ hOrbital centralizer quotient hQuotient

end Langlands.TraceFormula
