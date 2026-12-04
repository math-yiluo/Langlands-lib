import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftAtPlaceSplitCentre
import Langlands.TraceFormula.CyclicScalarLiftFibre
import Langlands.TraceFormula.CyclicScalarFactoredSpectralComparisonAtLevel
import Langlands.TraceFormula.CyclicScalarLowerArchimedeanPositivity
import Langlands.TraceFormula.CyclicScalarLowerSummandSelection
import Langlands.TraceFormula.CyclicScalarUpperCuspidalPresentation
import Langlands.TraceFormula.CyclicScalarUpperSphericalAtPlace
import Langlands.TraceFormula.CuspidalLocalSphericalTrace
import Langlands.TraceFormula.CyclicScalarSplitComponentRecovery
import Langlands.TraceFormula.CyclicShiftSplitUnramifiedAtInfinity
import Langlands.TraceFormula.SplitPlaceSphericalTransport
import Langlands.BaseChange.SplitPlaceSupercuspidalComponent
import Langlands.TraceFormula.GeneralLinearBaseChangeBasePlaceTraceComparisonProof
import Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationProof
import Langlands.TraceFormula.GeneralLinearIntegralFamilyTopologyProof

/-! # The σ-stable weak lift at one finite place -/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField IsDedekindDomain
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke Langlands.Unramified
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj BigOperators TensorProduct
  Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uV uW


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance onePlaceLiftBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance onePlaceLiftBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance onePlaceLiftMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance onePlaceLiftMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "zF" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
set_option hygiene false in
local notation "zE" => weilGeneralLinearScalarMap K L r
set_option hygiene false in
local notation "hGF" => isConnectedReductive_generalLinear K (Fin (r + 1))
set_option hygiene false in
local notation "hGE" => cyclicWeilGroup_isConnectedReductive K L r

private local instance onePlaceLiftBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance onePlaceLiftWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance onePlaceLiftWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance onePlaceLiftWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance onePlaceLiftBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance onePlaceLiftWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace


set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K
set_option hygiene false in
local notation "UF" => baseSpectralIntegralSubgroup K n
set_option hygiene false in
local notation "μF" => baseSpectralFiniteHaar K n
set_option hygiene false in
local notation "μE" => weilSpectralFiniteHaar K L n

private local instance onePlaceLiftMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance onePlaceLiftMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance onePlaceLiftBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance onePlaceLiftBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance onePlaceLiftWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := by
  let Fv := v.adicCompletion K
  let Ev := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (generalLinear_locallyCompactSpace_of_finite Fv Ev n)

private local instance onePlaceLiftWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let Fv := v.adicCompletion K
  let Ev := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev) :=
    generalLinear_totallyDisconnectedSpace_of_finite Fv Ev n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance onePlaceLiftBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance onePlaceLiftWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

private local instance onePlaceLiftArchimedeanLC (F : Type u) [Field F] [NumberField F] (k : ℕ)
    (a : InfinitePlace F) : LocallyCompactSpace (GeneralLinear k a.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin k) (Fin k) a.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → a.Completion))
  infer_instance

attribute [local instance] liftComparisonRationalAddCommGroup liftComparisonContinuousAddCommGroup
  liftComparisonSmoothAddCommGroup liftComparisonFormsAddCommGroup liftComparisonLocalSpaceAddCommGroup

private local instance (F : Type u) [Field F] [NumberField F] (k : ℕ) (p : Langlands.Global.FinitePlace F) :
    T2Space (FiniteLocalGL F (k + 1) p) := (FiniteAdelicGL.localGL_flathTopology p k).1
private local instance (F : Type u) [Field F] [NumberField F] (k : ℕ) (p : Langlands.Global.FinitePlace F) :
    LocallyCompactSpace (FiniteLocalGL F (k + 1) p) := (FiniteAdelicGL.localGL_flathTopology p k).2.1
private local instance (F : Type u) [Field F] [NumberField F] (k : ℕ) (p : Langlands.Global.FinitePlace F) :
    TotallyDisconnectedSpace (FiniteLocalGL F (k + 1) p) := (FiniteAdelicGL.localGL_flathTopology p k).2.2.1

section Level

variable {K L r} [CompactSpace (AdeleQuotient K)] {S : CuspidalOperatorRealization K r} (D : CuspidalSpectralPresentation.{u,uV} S)
  (σ : L ≃ₐ[K] L) (l : ℕ) (v₁ v₂ v : Vf)

set_option hygiene false in
local notation "Unram[" p "]" => ∀ w : FinitePlacesAbove (K := K) L p,
  w.1.asIdeal.ramificationIdx (𝓞 K) = 1

set_option hygiene false in
local notation "Spherical[" p "]" => ∃ a : Eigenvalues n, (D.localComponent p).HasSphericalHeckeSpectrum a

omit [FiniteDimensional K L] in
/-- The level contains both auxiliaries and all places needed for the nonzero unit traces.
A nonsplit unramified target with an actual spherical spectrum is left in the spherical tail. -/
private theorem exists_lift_level
    (hs₁ : IsCyclicShiftSplit K L (v₁.adicCompletion K) σ l) (hs₂ : IsCyclicShiftSplit K L (v₂.adicCompletion K) σ l) :
    ∃ s : Finset Vf, v₁ ∈ s ∧ v₂ ∈ s ∧ (IsCyclicShiftSplit K L (v.adicCompletion K) σ l → v ∈ s) ∧
      (∀ p : Vf, p ∉ s → Unram[p]) ∧ (∀ p : Vf, p ∉ s → Spherical[p]) ∧
      (¬IsCyclicShiftSplit K L (v.adicCompletion K) σ l → Unram[v] → Spherical[v] → v ∉ s) := by
  classical
  let e := insert v₁ (insert v₂ D.spectralSystem.exceptional)
  let t := e ∪ ramifiedFinitePlaces K L
  let good := ¬IsCyclicShiftSplit K L (v.adicCompletion K) σ l ∧ Unram[v] ∧ Spherical[v]
  let s := if good then t.erase v else insert v t
  have h₁ : v₁ ∈ t := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have h₂ : v₂ ∈ t := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hgood (hv : v ∉ s) : good := by
    by_contra h
    exact hv (by simp [s, h])
  have hout (p : Vf) (hp : p ∉ s) (hn : p ≠ v) : p ∉ t := by
    intro h
    by_cases hg : good
    · exact hp (by simp [s, hg, hn, h])
    · exact hp (by simp [s, hg, h])
  refine ⟨s, ?_, ?_, fun h => by
    by_contra hv
    exact (hgood hv).1 h, ?_, ?_, ?_⟩
  · by_cases hg : good
    · have hne : v₁ ≠ v := fun h => hg.1 (h ▸ hs₁)
      simp [s, hg, hne, h₁]
    · simp [s, hg, h₁]
  · by_cases hg : good
    · have hne : v₂ ≠ v := fun h => hg.1 (h ▸ hs₂)
      simp [s, hg, hne, h₂]
    · simp [s, hg, h₂]
  · intro p hp w
    by_cases h : p = v
    · subst p
      exact (hgood hp).2.1 w
    · exact ramificationIdx_eq_one_of_notMem_union_ramified K L e p (hout p hp h) w
  · intro p hp
    by_cases h : p = v
    · subst p
      exact (hgood hp).2.2
    · have he : p ∉ D.spectralSystem.exceptional := fun hp' => hout p hp h
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp')))
      exact ⟨D.spectralSystem.eigenvalues p he, D.hasSpectrum p he⟩
  · intro hs hv ha
    have hg : good := ⟨hs, hv, ha⟩
    simp [s, hg]

end Level

section FiniteProduct

variable (σ : L ≃ₐ[K] L)
  (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ) (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  (l : ℕ) (hUF : ∀ p : Vf, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
  (H : CyclicLocalHaarData K L n) (s : Finset Vf) (Q₀ : D.ordinary)

private local instance (Q : D.ordinary) : CompleteSpace Q.val := D.ordinary_complete Q
private local instance (Q : D.twisted) : CompleteSpace Q.val := D.twisted_complete Q

/-- Nonzero traces of the supplied factors and of the padding units imply a nonzero
finite product at the selected lower index. -/
private theorem lowerFiniteProduct_ne_zero (T : CyclicMatchedFiniteTests K L r σ l H s)
    (hunit : Q₀ ∈ cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s)
    (ht : ∀ p : s, Character.distribution (μF p.1) ((C.lower Q₀).ρ p.1) ((C.lower Q₀).admissible p.1)
      (baseSpectralFiniteTest K n p.1 (T.lower p)) ≠ 0) :
    cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H s T Q₀ ≠ 0 := by
  classical
  unfold cyclicScalarLowerFiniteProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  by_cases hp : p.1 ∈ s
  · simpa only [padRestrictedFiniteTests, hp, ↓reduceDIte] using ht ⟨p.1, hp⟩
  · simpa only [padRestrictedFiniteTests, hp, ↓reduceDIte] using hunit p.1 hp

end FiniteProduct

private theorem prop_at_level_place {PlaceType : Type*} (s : Finset PlaceType) (F : PlaceType → Prop)
    (v : s) (p₁ p₂ : s) (h₁ : F p₁.1) (h₂ : F p₂.1)
    (h : v ≠ p₁ → v ≠ p₂ → F v.1) : F v.1 := by
  classical
  by_cases he₁ : v = p₁
  · exact Eq.mp (congrArg (F ∘ Subtype.val) he₁.symm) h₁
  by_cases he₂ : v = p₂
  · exact Eq.mp (congrArg (F ∘ Subtype.val) he₂.symm) h₂
  exact h he₁ he₂

section Consequences

variable {K L r} [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  {S : CuspidalOperatorRealization K r} (D : CuspidalSpectralPresentation.{u,uV} S)
  {R : CuspidalOperatorRealization L r} (P : CuspidalSpectralPresentation.{u,uW} R)
  (σ : L ≃ₐ[K] L) (l : ℕ) (v₁ v₂ v : Vf) (s : Finset Vf)

omit [FiniteDimensional K L] in
private def SplitComponentEquivalencesAtPlace (p : Vf) : Prop :=
  ∀ w : FinitePlacesAbove (K := K) L p,
    Nonempty ((completionPlaceAboveRepresentation p w (P.localComponent w.1).representation).Equiv
      (D.localComponent p).representation)

omit [FiniteDimensional K L] in
private def SphericalPowerAtPlace (p : Vf) : Prop :=
  ∀ a : Eigenvalues n, (D.localComponent p).HasSphericalHeckeSpectrum a →
    ∀ w : FinitePlacesAbove (K := K) L p,
      (P.localComponent w.1).HasSphericalHeckeSpectrum (a.power (w.1.asIdeal.inertiaDeg (𝓞 K)))

set_option hygiene false in
local notation "EquivAt[" p "]" => SplitComponentEquivalencesAtPlace D P p

set_option hygiene false in
local notation "Unram[" p "]" => ∀ w : FinitePlacesAbove (K := K) L p,
  w.1.asIdeal.ramificationIdx (𝓞 K) = 1

omit [FiniteDimensional K L] in
private def LiftAtLevel : Prop :=
  ∃ (R : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u,uW} R),
    ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter R ∧
    R.isoClass.IsGaloisStable σ ∧
    (∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible) ∧
    (∀ p : Vf, p ∉ s → SphericalPowerAtPlace D P p) ∧
    ∀ p : Vf, p ∈ s → IsCyclicShiftSplit K L (p.adicCompletion K) σ l → EquivAt[p]

omit [FiniteDimensional K L] in
private def LiftConclusionAtPlace : Prop :=
  ∃ (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u,uW} T),
    ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T ∧
    P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem ∧
    (Unram[v] → ∀ a : Eigenvalues n, (D.localComponent v).HasSphericalHeckeSpectrum a →
      ∀ w : FinitePlacesAbove (K := K) L v,
        (P.localComponent w.1).HasSphericalHeckeSpectrum (a.power (w.1.asIdeal.inertiaDeg (𝓞 K)))) ∧
    (IsCyclicShiftSplit K L (v.adicCompletion K) σ l → ∀ w : FinitePlacesAbove (K := K) L v,
      Nonempty ((completionPlaceAboveRepresentation v w (P.localComponent w.1).representation).Equiv
        (D.localComponent v).representation)) ∧
    (∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible) ∧
    T.isoClass.IsGaloisStable σ ∧
    (∀ w : FinitePlacesAbove (K := K) L v₁, (P.localComponent w.1).IsSupercuspidal) ∧
    (∀ w : FinitePlacesAbove (K := K) L v₂, (P.localComponent w.1).IsSupercuspidal)

omit [FiniteDimensional K L] in
/-- The pointwise spherical comparison off the level and the split local equivalences
supply the arithmetic and exact-place conclusions for the same upper presentation. -/
private theorem assemble_lift_conclusion
    (hR : ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter R)
    (hStable : R.isoClass.IsGaloisStable σ)
    (hP : ∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible)
    (hs₁ : IsCyclicShiftSplit K L (v₁.adicCompletion K) σ l)
    (hs₂ : IsCyclicShiftSplit K L (v₂.adicCompletion K) σ l)
    (hsc₁ : (D.localComponent v₁).IsSupercuspidal)
    (hsc₂ : (D.localComponent v₂).IsSupercuspidal)
    (hram : ∀ p : Vf, p ∉ s → Unram[p])
    (hvOmit : ¬IsCyclicShiftSplit K L (v.adicCompletion K) σ l → Unram[v] →
      (∃ a : Eigenvalues n, (D.localComponent v).HasSphericalHeckeSpectrum a) → v ∉ s)
    (hTail : ∀ (p : Vf), p ∉ s → SphericalPowerAtPlace D P p)
    (hAt₁ : EquivAt[v₁]) (hAt₂ : EquivAt[v₂])
    (hAtV : IsCyclicShiftSplit K L (v.adicCompletion K) σ l → EquivAt[v]) :
    LiftConclusionAtPlace.{u,uV,uW} D σ l v₁ v₂ v := by
  unfold LiftConclusionAtPlace
  unfold SphericalPowerAtPlace at hTail
  unfold SplitComponentEquivalencesAtPlace at hAtV
  have hWeak : P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem := by
    filter_upwards [s.eventually_cofinite_notMem, D.spectralSystem.exceptional.eventually_cofinite_notMem,
      SpectralSystem.eventually_avoidsAbove (F := K) P.spectralSystem.exceptional] with p hp hd hu
    refine ⟨hd, hu, hram p hp, fun w => ?_⟩
    exact (P.localComponent w.1).eq_of_hasSphericalHeckeSpectrum (hP w.1).1 (hP w.1).2
      (P.hasSpectrum w.1 (hu w)) (hTail p hp _ (D.hasSpectrum p hd) w)
  have hSuper (p : Vf) (hs : IsCyclicShiftSplit K L (p.adicCompletion K) σ l)
      (hsc : (D.localComponent p).IsSupercuspidal) (he : EquivAt[p])
      (w : FinitePlacesAbove (K := K) L p) : (P.localComponent w.1).IsSupercuspidal := by
    unfold SplitComponentEquivalencesAtPlace at he
    obtain ⟨e⟩ := he w
    exact isSupercuspidal_of_cyclicShiftSplit p w σ l hs r (P.localComponent w.1) (hP w.1).1
      (GeneralLinear.isSupercuspidal_of_equiv e.symm
        ((LocalRealization.isSupercuspidal_iff_representation (D.localComponent p)).mp hsc).2)
  refine ⟨R, P, hR, hWeak, ?_, hAtV, hP, hStable, hSuper v₁ hs₁ hsc₁ hAt₁, hSuper v₂ hs₂ hsc₂ hAt₂⟩
  intro hv a ha w
  by_cases hs : IsCyclicShiftSplit K L (v.adicCompletion K) σ l
  · obtain ⟨e⟩ := hAtV hs w
    exact SplitSphericalTransport.hasSphericalHeckeSpectrum_power_of_completionPlaceAbove_equiv v w
      (completionMap_bijective_of_cyclicShiftSplit v σ l hs w)
      (P.localComponent w.1) (D.localComponent v) e a ha
  · exact hTail v (hvOmit hs hv ⟨a, ha⟩) a ha w

set_option backward.isDefEq.respectTransparency true in
omit [FiniteDimensional K L] in
/-- Use the split comparisons at the two auxiliaries and at the target when split. -/
private theorem finish_lift_at_level
    (hs₁ : IsCyclicShiftSplit K L (v₁.adicCompletion K) σ l)
    (hs₂ : IsCyclicShiftSplit K L (v₂.adicCompletion K) σ l)
    (hsc₁ : (D.localComponent v₁).IsSupercuspidal)
    (hsc₂ : (D.localComponent v₂).IsSupercuspidal)
    (hs₁mem : v₁ ∈ s) (hs₂mem : v₂ ∈ s)
    (hvSplit : IsCyclicShiftSplit K L (v.adicCompletion K) σ l → v ∈ s)
    (hram : ∀ p : Vf, p ∉ s → Unram[p])
    (hvOmit : ¬IsCyclicShiftSplit K L (v.adicCompletion K) σ l → Unram[v] →
      (∃ a : Eigenvalues n, (D.localComponent v).HasSphericalHeckeSpectrum a) → v ∉ s)
    (hLift : LiftAtLevel.{u,uV,uW} D σ l s) :
    LiftConclusionAtPlace.{u,uV,uW} D σ l v₁ v₂ v := by
  unfold LiftAtLevel at hLift
  obtain ⟨R, P, h⟩ := hLift
  have hAtLevel := h.2.2.2.2
  have hAt₁ : EquivAt[v₁] := hAtLevel v₁ hs₁mem hs₁
  have hAt₂ : EquivAt[v₂] := hAtLevel v₂ hs₂mem hs₂
  have hAtV (hs : IsCyclicShiftSplit K L (v.adicCompletion K) σ l) : EquivAt[v] :=
    hAtLevel v (hvSplit hs) hs
  exact assemble_lift_conclusion D P σ l v₁ v₂ v s h.1 h.2.1 h.2.2.1 hs₁ hs₂ hsc₁ hsc₂
    hram hvOmit h.2.2.2.1 hAt₁ hAt₂ hAtV

end Consequences

/-- The lower spherical unit is the padding test in the trace comparison. -/
private theorem lower_spherical_unit
    (hUF : ∀ p : Vf, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p)))) (p : Vf) :
    TestFunction.characteristic (UF p).isClopen (hUF p) =
      baseSpectralFiniteTest K n p (finiteSphericalTest p r 1) := by
  rw [← baseSpectralSphericalTest_eq_baseSpectralFiniteTest, baseSpectralSphericalTest_one]

omit [NumberField L] in
private theorem liftWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE
  (weilScalarCharacter_injective K L r) PUnit (splitTorus.gmIso (Spec (CommRingCat.of K))) (liftWeilCentral K L r)

section LocalComparison

attribute [local instance] Classical.decEq

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  (σ : L ≃ₐ[K] L)
  (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D₀ : CyclicScalarCuspidalSpectra K L r σ) (C : CyclicScalarFactoredSpectra K L r σ mF mL D₀)
  (s : Finset Vf) (Q₀ : D₀.ordinary)
  {S : CuspidalOperatorRealization K r} (D : CuspidalSpectralPresentation.{u,uV} S)
  (hDIA : ∀ p, (D.localComponent p).IsIrreducible ∧ (D.localComponent p).IsAdmissible)

private local instance (Q : D₀.ordinary) : CompleteSpace Q.val := D₀.ordinary_complete Q
private local instance (Q : D₀.twisted) : CompleteSpace Q.val := D₀.twisted_complete Q

set_option hygiene false in
local notation "Fixed" => {Q : D₀.twisted // D₀.perm Q = Q}
set_option hygiene false in
local notation "Tail" => {p : Vf // p ∉ s}
set_option hygiene false in
local notation "EquivAt[" p "]" => SplitComponentEquivalencesAtPlace D P p
set_option hygiene false in
local notation "LowerTrace" => fun (p : Vf) (f : SchwartzBruhat (FiniteLocalGL K n p)) =>
  Character.distribution (finiteIntegralHaar K n p) (D.localComponent p).representation (hDIA p).2 f
set_option hygiene false in
local notation "FactoredTrace" => fun (p : Vf) (f : SchwartzBruhat (PlaceGroupPoints K G (.inr p))) =>
  Character.distribution (μF p) ((C.lower Q₀).ρ p) ((C.lower Q₀).admissible p) f
set_option hygiene false in
local notation "TracesAgree" => ∀ (p : Vf) (f : SchwartzBruhat (FiniteLocalGL K n p)),
  (FactoredTrace) p (baseSpectralFiniteTest K n p f) = (LowerTrace) p f

set_option hygiene false in
local notation "TailCharacters" => ∀ p : Tail, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ
set_option hygiene false in
local notation "BaseChangeMaps" => ∀ (p : Tail) (w : FinitePlacesAbove (K := K) L p.1),
  SphericalHeckeAlgebra (towerPadicField p.1 w.1) r →ₐ[ℂ] SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r
set_option hygiene false in
local notation "BaseChangeProperty" => ∀ (p : Tail) (w : FinitePlacesAbove (K := K) L p.1),
  IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1) (towerPadicField p.1 w.1)
    (w.1.asIdeal.inertiaDeg (𝓞 K)) r (b p w)
set_option hygiene false in
local notation "LowerTraceRatio" => ∀ (p : Tail) (f : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
  (FactoredTrace) p.1 (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r f)) =
    (FactoredTrace) p.1 (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) * χ p f
set_option hygiene false in
local notation "ComposedCharacters" => ∀ p : Tail, IsUpperTwistedSphericalCharacter K L r σ mF mL D₀ C Q p.1
  (fun w => (χ p).comp (b p w))
set_option hygiene false in
local notation "UpperLocalFactors" => ∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible
set_option hygiene false in
local notation "UpperFormClasses" => ∀ f, IsWeilFormClass K L r Z zE (Ψ f).val (R.realization.toContinuous f)

/-- The composed spherical characters give the residue-degree powers outside the level. -/
private theorem spherical_power_off_level
    (hUF : ∀ p : Vf, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
    (Q : Fixed) (R : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u,uW} R)
    (Ψ : R.Space →ₗ[ℂ] SE) (hΨ : UpperFormClasses) (hΨRange : LinearMap.range Ψ ≤ Q.1.val)
    (hP : UpperLocalFactors) (hTr : TracesAgree)
    (χ : TailCharacters) (b : BaseChangeMaps)
    (hb : BaseChangeProperty) (hχ : LowerTraceRatio) (hTw : ComposedCharacters) :
    ∀ p : Vf, p ∉ s → SphericalPowerAtPlace D P p := by
  intro p hp
  unfold SphericalPowerAtPlace
  intro a ha w
  let t : Tail := ⟨p, hp⟩
  have hSatF := cuspidalLocalSphericalTrace p r (D.localComponent p) a (hDIA p).1 (hDIA p).2 ha (χ t) (by
    intro f
    have he := hχ t f
    change (FactoredTrace) p (baseSpectralFiniteTest K n p (finiteSphericalTest p r f)) =
      (FactoredTrace) p (TestFunction.characteristic (UF p).isClopen (hUF p)) * (χ t) f at he
    rw [lower_spherical_unit K r hUF] at he
    exact (hTr p (finiteSphericalTest p r f)).symm.trans
      (he.trans (congrArg (· * (χ t) f) (hTr p (finiteSphericalTest p r 1)))))
  obtain ⟨d, hd, hSatE⟩ := cyclicScalarUpperSphericalAtPlace K L r p σ mF mL D₀ C Q R P
    Ψ hΨ hΨRange (fun w => (hP w.1).1) (fun w => (hP w.1).2)
    (fun w => (χ t).comp (b t w)) (hTw t) w
  have he := ((hb t w).comp_satake_eq_iff hSatF hSatE).mp rfl
  exact he ▸ hd

section Weights

variable (m : ℕ) (A : MatchedAdelicArchimedeanConvolution K L n σ (m + 1) mF mL)
  (hUF : ∀ p : Vf, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
  (hUE : ∀ p : Vf, IsCompact (weilSpectralIntegralSubgroup K L n p : Set (PlaceGroupPoints K W (.inr p))))

set_option hygiene false in
local notation "dF" => GeneralLinearGroupPoints.infiniteHomeomorph K n
set_option hygiene false in
local notation "dE" => cyclicWeilInfiniteHomeomorph K L r
set_option hygiene false in
local notation "μ∞F" => (infiniteAdelicProductHaar K n mF).map (dF).symm
set_option hygiene false in
local notation "μ∞E" => (infiniteAdelicProductHaar L n mL).map (dE).symm
set_option hygiene false in
local notation "bF" => archimedeanConvolutionValue K n mF A.lower
set_option hygiene false in
local notation "bE" => archimedeanConvolutionValue L n mL A.upper

variable (hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F)
  (hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E)
  (H : CyclicLocalHaarData K L n)

set_option hygiene false in
local notation "HaarAtLevel" => ∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
  H.upper (.inr p) = finiteWeilProductHaar K L n p
set_option hygiene false in
local notation "Arrays" => CyclicMatchedFiniteTests K L r σ (m + 1) H s
set_option hygiene false in
local notation "LowerWeight" => fun T : Arrays =>
  cyclicScalarLowerWeight K L r σ mF mL D₀ C (m + 1) A hUF hbF H s T Q₀
set_option hygiene false in
local notation "UpperWeight" => fun T : Arrays =>
  cyclicScalarUpperWeight K L r σ mF mL D₀ C (m + 1) A hUE hbE H s T Q
set_option hygiene false in
local notation "NonzeroLowerWeight" => ∀ T : Arrays, (∀ p : s, (LowerTrace) p.1 (T.lower p) ≠ 0) →
  (LowerWeight) T ≠ 0
set_option hygiene false in
local notation "ProportionalWeights" => ∀ T : Arrays, (∀ p : s, CyclicNormSupported K L r p.1 (T.lower p)) →
  (UpperWeight) T = k * (LowerWeight) T
/-- Use the same weight identity with reference tests in either auxiliary arrangement. -/
private theorem split_equivalences_at_level
    (Q : Fixed) (R : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u,uW} R)
    (Ψ : R.Space →ₗ[ℂ] SE) (hΨ : UpperFormClasses) (hΨRange : LinearMap.range Ψ ≤ Q.1.val)
    (hStable : R.isoClass.IsGaloisStable σ) (hP : UpperLocalFactors)
    (hσ : IsCyclicAlgebra σ (m + 1)) (hH : HaarAtLevel) (hTr : TracesAgree)
    (hWgt : NonzeroLowerWeight) (k : ℂ) (hk : k ≠ 0) (hWt : ProportionalWeights)
    (p₁ p₂ : s) (h12 : p₁ ≠ p₂)
    (hs₁ : IsCyclicShiftSplit K L (p₁.1.adicCompletion K) σ (m + 1))
    (hs₂ : IsCyclicShiftSplit K L (p₂.1.adicCompletion K) σ (m + 1))
    (hsc₁ : (D.localComponent p₁.1).IsSupercuspidal) (hsc₂ : (D.localComponent p₂.1).IsSupercuspidal) :
    ∀ p : Vf, p ∈ s → IsCyclicShiftSplit K L (p.adicCompletion K) σ (m + 1) → EquivAt[p] := by
  classical
  have hRecover (p : s) (hs : IsCyclicShiftSplit K L (p.1.adicCompletion K) σ (m + 1))
      (T₀ : Arrays) (q : FinitePlacesAbove (K := K) L T₀.lowerCuspidalPlace.1)
      (hq : T₀.upperCuspidalPlace = finitePreimagePlace K L s T₀.lowerCuspidalPlace q)
      (hp : p ≠ T₀.lowerCuspidalPlace) (hsc : p = T₀.ellipticPlace → (D.localComponent p.1).IsSupercuspidal)
      (hNorm : ∀ p : s, CyclicNormSupported K L r p.1 (T₀.lower p))
      (hTrace : ∀ p : s, (LowerTrace) p.1 (T₀.lower p) ≠ 0) : EquivAt[p.1] := by
    unfold SplitComponentEquivalencesAtPlace
    exact cyclicScalarSplitComponentRecovery K L r σ mF mL D₀ C m A hUF hUE hbF hbE H s p Q₀ Q R P Ψ
      (D.localComponent p.1) hΨ hΨRange hStable (fun w => (hP w.1).1) (fun w => (hP w.1).2)
      hH hs (hDIA p.1).1 (hDIA p.1).2 (hTr p.1) k hk hWt T₀ q hq hp hsc hNorm (hWgt T₀ hTrace)
  have hChoose := cyclicLiftMatchedFiniteTests K L r σ m H s hσ hH
  obtain ⟨T₁₂, q₁₂, hE₁₂, hC₁₂, hQ₁₂, hN₁₂, htr₁₂⟩ :=
    hChoose p₁ p₂ h12 hs₁ hs₂ D.localComponent hDIA hsc₁ hsc₂
  obtain ⟨T₂₁, q₂₁, _, hC₂₁, hQ₂₁, hN₂₁, htr₂₁⟩ :=
    hChoose p₂ p₁ h12.symm hs₂ hs₁ D.localComponent hDIA hsc₂ hsc₁
  obtain ⟨q'₁₂, hq'₁₂⟩ : ∃ q : FinitePlacesAbove L T₁₂.lowerCuspidalPlace.1,
      T₁₂.upperCuspidalPlace = finitePreimagePlace K L s T₁₂.lowerCuspidalPlace q := by
    rw [hC₁₂]
    exact ⟨q₁₂, hQ₁₂⟩
  obtain ⟨q'₂₁, hq'₂₁⟩ : ∃ q : FinitePlacesAbove L T₂₁.lowerCuspidalPlace.1,
      T₂₁.upperCuspidalPlace = finitePreimagePlace K L s T₂₁.lowerCuspidalPlace q := by
    rw [hC₂₁]
    exact ⟨q₂₁, hQ₂₁⟩
  have hAt₁ : EquivAt[p₁.1] :=
    hRecover p₁ hs₁ T₂₁ q'₂₁ hq'₂₁ (fun he => h12 (he.trans hC₂₁)) (fun _ => hsc₁) hN₂₁ htr₂₁
  have hAt₂ : EquivAt[p₂.1] :=
    hRecover p₂ hs₂ T₁₂ q'₁₂ hq'₁₂ (fun he => h12.symm (he.trans hC₁₂)) (fun _ => hsc₂) hN₁₂ htr₁₂
  intro v hv hs
  let p : s := ⟨v, hv⟩
  change EquivAt[p.1]
  exact @prop_at_level_place Vf s (fun a => EquivAt[a]) p p₁ p₂ hAt₁ hAt₂
    (fun h₁ h₂ => hRecover p hs T₁₂ q'₁₂ hq'₁₂
      (fun he => h₁ (he.trans hC₁₂)) (fun he => (h₂ (he.trans hE₁₂)).elim) hN₁₂ htr₁₂)

/-- Realize the fixed upper summand and recover the local properties of its presentation. -/
private theorem realize_matching_summand
    (Q : Fixed) (hσ : IsCyclicAlgebra σ (m + 1)) (hH : HaarAtLevel) (hTr : TracesAgree)
    (hWgt : NonzeroLowerWeight) (k : ℂ) (hk : k ≠ 0) (hWt : ProportionalWeights)
    (χ : TailCharacters) (b : BaseChangeMaps)
    (hb : BaseChangeProperty) (hχ : LowerTraceRatio) (hTw : ComposedCharacters)
    (p₁ p₂ : s) (h12 : p₁ ≠ p₂)
    (hs₁ : IsCyclicShiftSplit K L (p₁.1.adicCompletion K) σ (m + 1))
    (hs₂ : IsCyclicShiftSplit K L (p₂.1.adicCompletion K) σ (m + 1))
    (hsc₁ : (D.localComponent p₁.1).IsSupercuspidal) (hsc₂ : (D.localComponent p₂.1).IsSupercuspidal) :
    LiftAtLevel.{u,uV,uW} D σ (m + 1) s := by
  unfold LiftAtLevel
  obtain ⟨R, P, Ψ, hΨ, hΨcl, hR, hStable, hP⟩ := cyclicScalarUpperCuspidalPresentation.{u,uW} K L r σ D₀ Q
  have hΨRange : LinearMap.range Ψ ≤ Q.1.val := hΨcl ▸ Submodule.le_topologicalClosure _
  exact ⟨R, P, hR, hStable, hP,
    spherical_power_off_level K L r σ mF mL D₀ C s Q₀ D hDIA hUF Q R P Ψ hΨ hΨRange hP hTr χ b hb hχ hTw,
    split_equivalences_at_level K L r σ mF mL D₀ C s Q₀ D hDIA m A hUF hUE hbF hbE H Q R P Ψ hΨ hΨRange
      hStable hP hσ hH hTr hWgt k hk hWt p₁ p₂ h12 hs₁ hs₂ hsc₁ hsc₂⟩

set_option hygiene false in
local notation "ArchTrace[" Q "]" => operatorTrace (E := (C.lower Q).H)
  (integratedIsometricAction μ∞F (C.lower Q).σ (C.lower Q).archNorm (C.lower Q).archMeas _ hbF)

/-- Apply fibre separation to a matched array with nonzero lower finite product. -/
private theorem lift_from_factored_comparison
    (hσ : IsCyclicAlgebra σ (m + 1)) (hH : HaarAtLevel) (c : ℝ) (hc : 0 < c)
    (hram : ∀ p : Vf, p ∉ s → ∀ w : FinitePlacesAbove (K := K) L p, w.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hComp : ∀ t : Finset Vf, s ⊆ t → ∀ T : CyclicMatchedFiniteTests K L r σ (m + 1) H t,
      ∃ X Y : ℂ, HasSum (cyclicScalarLowerWeight K L r σ mF mL D₀ C (m + 1) A hUF hbF H t T) X ∧
        HasSum (cyclicScalarUpperWeight K L r σ mF mL D₀ C (m + 1) A hUE hbE H t T) Y ∧ Y = (c : ℂ) * X)
    (hArch : ∀ Q : D₀.ordinary, ∃ y : ℝ, 0 ≤ y ∧ ArchTrace[Q] = y) (hArch₀ : ArchTrace[Q₀] ≠ 0)
    (hTr : TracesAgree) (hspec : ∀ p : Vf, p ∉ s → ∃ a : Eigenvalues n, (D.localComponent p).HasSphericalHeckeSpectrum a)
    (p₁ p₂ : s) (h12 : p₁ ≠ p₂)
    (hs₁ : IsCyclicShiftSplit K L (p₁.1.adicCompletion K) σ (m + 1))
    (hs₂ : IsCyclicShiftSplit K L (p₂.1.adicCompletion K) σ (m + 1))
    (hsc₁ : (D.localComponent p₁.1).IsSupercuspidal) (hsc₂ : (D.localComponent p₂.1).IsSupercuspidal) :
    LiftAtLevel.{u,uV,uW} D σ (m + 1) s := by
  classical
  have hVol : CyclicFiniteHaarNormalization K L r H := by
    intro p
    rw [(hH p).1, (hH p).2]
    exact ⟨finiteIntegralHaar_self K n p, finiteWeilProductHaar_self K L n p⟩
  have hUnit : Q₀ ∈ cyclicScalarLowerUnitSupport K L r σ mF mL D₀ C hUF s := by
    intro p hp
    obtain ⟨a, ha⟩ := hspec p hp
    rw [lower_spherical_unit K r hUF]
    intro h
    exact localSpherical_unitTrace_ne_zero p r (D.localComponent p) a (hDIA p).2 ha
      ((hTr p (finiteSphericalTest p r 1)).symm.trans h)
  have hFin (T : Arrays) (h : ∀ p : s, (LowerTrace) p.1 (T.lower p) ≠ 0) :
      cyclicScalarLowerFiniteProduct K L r σ mF mL D₀ C (m + 1) hUF H s T Q₀ ≠ 0 :=
    lowerFiniteProduct_ne_zero K L r σ mF mL D₀ C (m + 1) hUF H s Q₀ T hUnit
      (fun p hzero => h p ((hTr p.1 (T.lower p)).symm.trans hzero))
  have hWgt : NonzeroLowerWeight := by
    intro T h
    change cyclicScalarLowerWeight K L r σ mF mL D₀ C (m + 1) A hUF hbF H s T Q₀ ≠ 0
    rw [cyclicScalarLowerWeight_eq]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (C.lower Q₀).scale_pos.ne') hArch₀) (hFin T h)
  obtain ⟨T₀, _, _, _, _, hN₀, ht₀⟩ :=
    cyclicLiftMatchedFiniteTests K L r σ m H s hσ hH p₁ p₂ h12 hs₁ hs₂ D.localComponent hDIA hsc₁ hsc₂
  obtain ⟨Q, χ, b, hb, hχ, hTw, k, hk, hWt⟩ :=
    cyclicScalarLiftFibre K L r σ mF mL D₀ C (m + 1) A hUF hUE hbF hbE H s c Q₀ hσ hVol hc
      (fun p => hram p.1 p.2) hComp hUnit hArch hArch₀ T₀ hN₀ (hFin T₀ ht₀)
  exact realize_matching_summand K L r σ mF mL D₀ C s Q₀ D hDIA m A hUF hUE hbF hbE H
    Q hσ hH hTr hWgt k hk hWt χ b hb hχ hTw p₁ p₂ h12 hs₁ hs₂ hsc₁ hsc₂

end Weights

/-- Choose the positive archimedean factors and normalize the comparison for the selected lower summand. -/
private theorem lift_from_lower_summand
    (m : ℕ) (hσ : IsCyclicAlgebra σ (m + 1)) (hl : 2 ≤ m + 1)
    (hinf : ∀ a : InfinitePlace K, IsCyclicShiftSplit K L a.Completion σ (m + 1))
    (hmF : ∀ a, (mF a).IsHaarMeasure) (hmL : ∀ a, (mL a).IsHaarMeasure)
    (hTr : TracesAgree)
    (hram : ∀ p : Vf, p ∉ s → ∀ w : FinitePlacesAbove (K := K) L p, w.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hspec : ∀ p : Vf, p ∉ s → ∃ a : Eigenvalues n, (D.localComponent p).HasSphericalHeckeSpectrum a)
    (p₁ p₂ : s) (h12 : p₁ ≠ p₂)
    (hs₁ : IsCyclicShiftSplit K L (p₁.1.adicCompletion K) σ (m + 1))
    (hs₂ : IsCyclicShiftSplit K L (p₂.1.adicCompletion K) σ (m + 1))
    (hsc₁ : (D.localComponent p₁.1).IsSupercuspidal) (hsc₂ : (D.localComponent p₂.1).IsSupercuspidal) :
    LiftAtLevel.{u,uV,uW} D σ (m + 1) s := by
  have hun := cyclicShiftSplitUnramifiedAtInfinity K L σ (m + 1) hinf
  obtain ⟨A, _, hArch, hArch₀⟩ := cyclicScalarLowerArchimedeanPositivity K L r σ mF mL D₀ C (m + 1)
    hun hσ hl hmF hmL Q₀
  obtain ⟨hUF, hUE, hbF, hbE, H, hH, _, c, hc, hComp⟩ :=
    cyclicScalarFactoredSpectralComparisonAtLevel K L r σ mF mL D₀ C s (m + 1) A
      generalLinearBaseChangeGlobalMatching generalLinearBaseChangeBasePlaceTraceComparison hσ hmF hmL hram
  exact lift_from_factored_comparison K L r σ mF mL D₀ C s Q₀ D hDIA m A hUF hUE hbF hbE H
    hσ hH c hc hram hComp hArch hArch₀ hTr hspec p₁ p₂ h12 hs₁ hs₂ hsc₁ hsc₂

include hDIA in
/-- Put the lower cusp into the ordinary spectrum and identify its local trace factors. -/
private theorem lift_at_level
    (m : ℕ) (hσ : IsCyclicAlgebra σ (m + 1)) (hl : 2 ≤ m + 1)
    (hinf : ∀ a : InfinitePlace K, IsCyclicShiftSplit K L a.Completion σ (m + 1))
    (hSplitCentre : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hram : ∀ p : Vf, p ∉ s → ∀ w : FinitePlacesAbove (K := K) L p, w.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hspec : ∀ p : Vf, p ∉ s → ∃ a : Eigenvalues n, (D.localComponent p).HasSphericalHeckeSpectrum a)
    (p₁ p₂ : s) (h12 : p₁ ≠ p₂)
    (hs₁ : IsCyclicShiftSplit K L (p₁.1.adicCompletion K) σ (m + 1))
    (hs₂ : IsCyclicShiftSplit K L (p₂.1.adicCompletion K) σ (m + 1))
    (hsc₁ : (D.localComponent p₁.1).IsSupercuspidal) (hsc₂ : (D.localComponent p₂.1).IsSupercuspidal) :
    LiftAtLevel.{u,uV,uW} D σ (m + 1) s := by
  obtain ⟨D₀⟩ := nonempty_cyclicScalarCuspidalSpectra K L r σ
  obtain ⟨mF, hmF⟩ : ∃ mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion),
      ∀ a, (mF a).IsHaarMeasure := ⟨fun _ => Measure.haar, fun _ => inferInstance⟩
  obtain ⟨mL, hmL⟩ : ∃ mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion),
      ∀ a, (mL a).IsHaarMeasure := ⟨fun _ => Measure.haar, fun _ => inferInstance⟩
  obtain ⟨C⟩ := nonempty_cyclicScalarFactoredSpectra K L r σ mF mL D₀
    generalLinearIntegralFamilyTopology groupSchemeCuspidalRestrictedTraceFactorization hmF hmL
  let : ∀ Q : D₀.ordinary, CompleteSpace Q.val := D₀.ordinary_complete
  obtain ⟨Q₀, Φ, hΦ, hΦcl⟩ := (cyclicScalarLowerSummandSelection K L r σ D₀ S hSplitCentre).exists
  have hΦRange : LinearMap.range Φ ≤ Q₀.val := hΦcl ▸ Submodule.le_topologicalClosure _
  have hTr : TracesAgree := fun p f =>
    cyclicScalarLowerPresentationFactor K L r σ mF mL D₀ C Q₀ S D Φ p hΦ hΦRange (hDIA p).1 (hDIA p).2 f
  exact lift_from_lower_summand K L r σ mF mL D₀ C s Q₀ D hDIA m hσ hl hinf hmF hmL hTr
    hram hspec p₁ p₂ h12 hs₁ hs₂ hsc₁ hsc₂

end LocalComparison

section SplitCentre

variable {K L r} [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  {S : CuspidalOperatorRealization K r}

/-- Choose the level for the specified place and collect the resulting comparisons. -/
private theorem lift_at_place_split_centre_succ
    (D : CuspidalSpectralPresentation.{u,uV} S) (σ : L ≃ₐ[K] L) (m : ℕ)
    (hσ : IsCyclicAlgebra σ (m + 1)) (hl : 2 ≤ m + 1)
    (hinf : ∀ a : InfinitePlace K, IsCyclicShiftSplit K L a.Completion σ (m + 1))
    (hSplitCentre : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hDIA : ∀ p, (D.localComponent p).IsIrreducible ∧ (D.localComponent p).IsAdmissible)
    (v₁ v₂ : Vf) (h12 : v₁ ≠ v₂)
    (hs₁ : IsCyclicShiftSplit K L (v₁.adicCompletion K) σ (m + 1))
    (hs₂ : IsCyclicShiftSplit K L (v₂.adicCompletion K) σ (m + 1))
    (hsc₁ : (D.localComponent v₁).IsSupercuspidal) (hsc₂ : (D.localComponent v₂).IsSupercuspidal) (v : Vf) :
    LiftConclusionAtPlace.{u,uV,uW} D σ (m + 1) v₁ v₂ v := by
  obtain ⟨s, hLevel⟩ := exists_lift_level D σ (m + 1) v₁ v₂ v hs₁ hs₂
  have hs₁mem := hLevel.1
  have hs₂mem := hLevel.2.1
  let p₁ : s := ⟨v₁, hs₁mem⟩
  let p₂ : s := ⟨v₂, hs₂mem⟩
  have hp₁₂ : p₁ ≠ p₂ := fun h => h12 (congrArg Subtype.val h)
  have hram := hLevel.2.2.2.1
  have hLift : LiftAtLevel.{u,uV,uW} D σ (m + 1) s :=
    lift_at_level K L r σ s D hDIA m hσ hl hinf hSplitCentre hram hLevel.2.2.2.2.1
      p₁ p₂ hp₁₂ hs₁ hs₂ hsc₁ hsc₂
  exact finish_lift_at_level D σ (m + 1) v₁ v₂ v s hs₁ hs₂ hsc₁ hsc₂ hs₁mem hs₂mem
    hLevel.2.2.1 hram hLevel.2.2.2.2.2 hLift

end SplitCentre

/-- On the split centre, the character fibre of the input cusp selects the upper cusp.
Varying the test at the indicated place gives its local conclusion. -/
theorem cuspidalCyclicStableWeakLiftAtPlaceOnSplitCentre :
    CuspidalCyclicStableWeakLiftAtPlaceOnSplitCentre.{u,uV,uW} := by
  intro K L _ _ _ _ _ _ _ σ l hσ hl hinf r _ S D _ hSplitCentre hDIA v₁ v₂ h12 hs₁ hs₂ hsc₁ hsc₂ v
  let : FiniteDimensional K L := hσ.1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hσ.pos.ne'
  change LiftConclusionAtPlace.{u,uV,uW} D σ (m + 1) v₁ v₂ v
  exact lift_at_place_split_centre_succ D σ m hσ (by omega) hinf hSplitCentre hDIA v₁ v₂ h12 hs₁ hs₂ hsc₁ hsc₂ v

/-- The σ-stable weak lift with the required local property at a prescribed finite place. -/
theorem cuspidalCyclicStableWeakLiftAtPlace : CuspidalCyclicStableWeakLiftAtPlaceStatement.{u,uV,uW} :=
  cuspidalCyclicStableWeakLiftAtPlace_of_onSplitCentre cuspidalCyclicStableWeakLiftAtPlaceOnSplitCentre

end Langlands.TraceFormula
