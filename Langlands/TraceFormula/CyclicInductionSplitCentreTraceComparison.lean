import Langlands.TraceFormula.CyclicInductionCuspidalOrbitSelection
import Langlands.TraceFormula.CyclicInductionCuspidalTraceAssembly
import Langlands.TraceFormula.CyclicInductionFixedFiniteOrbitTests
import Langlands.TraceFormula.CyclicInductionHeckeComparisonFromOrbitAverage
import Langlands.TraceFormula.CyclicInductionHeckeComparisonMeasureChange
import Langlands.TraceFormula.CyclicInductionSmoothFactoredSpectralComparison
import Langlands.TraceFormula.CyclicInductionSmoothGeometricComparisonAtLevels
import Langlands.TraceFormula.CyclicInductionSpectralOrbitData
import Langlands.TraceFormula.CyclicInductionSphericalData
import Langlands.TraceFormula.CyclicInductionSphericalOrbitCharacters
import Langlands.TraceFormula.CyclicInductionSphericalTail
import Langlands.TraceFormula.CyclicInductionTraceParameters
import Langlands.TraceFormula.GeneralLinearCuspidalFormDescent
import Langlands.TraceFormula.UnramifiedInfiniteCyclicSplit
import Langlands.Automorphic.GeneralLinearFormClassUnitaryCentralCharacter
import Langlands.Automorphic.OperatorDeterminantUnitary

/-! # Split-centre cyclic induction trace comparison -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions Langlands.BaseChange
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.Hecke
open Langlands.HarmonicAnalysis Langlands.Unramified
open Langlands.JacquetLanglands
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open NumberField (InfinitePlace)
open scoped CategoryTheory.MonObj CompactlySupported Langlands.TraceFormula.PlaceCompletion
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

open CyclicInductionFactored WeilGeneralLinearCuspidalTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

attribute [local instance] factoredSpectralAffine factoredSpectralSmooth factoredSpectralMeasurable
  factoredSpectralBorel factoredSpectralLocallyCompact factoredSpectralTotallyDisconnected
  factoredSpectralHaar factoredSpectralMatrixMeasurable factoredSpectralMatrixBorel
  generalLinearInductionMatchingPlaceMeasurable generalLinearInductionMatchingPlaceBorel
  generalLinearInductionMatchingLocalMeasurable generalLinearInductionMatchingLocalBorel
  ArchimedeanGL.borelMeasurableSpace

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    BorelSpace (InfiniteAdelicGL F n) := ArchimedeanGL.borelMeasurableSpace_borelSpace F n
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance {F : Type u} [Field F] [NumberField F] {n : ℕ} {p : FinitePlace F}
    (A : LocalRealization F n p) : AddCommGroup A.Space := Submodule.addCommGroup _

private local instance {F : Type u} [Field F] [NumberField F] (p : FinitePlace F) (r : ℕ) :
    LocallyCompactSpace (FiniteLocalGL F (r + 1) p) :=
  (FiniteAdelicGL.localGL_flathTopology p r).2.1
private local instance {F : Type u} [Field F] [NumberField F] (p : FinitePlace F) (r : ℕ) :
    TotallyDisconnectedSpace (FiniteLocalGL F (r + 1) p) :=
  (FiniteAdelicGL.localGL_flathTopology p r).2.2.1
private local instance {F : Type u} [Field F] [NumberField F] (p : FinitePlace F) (r : ℕ) :
    T2Space (FiniteLocalGL F (r + 1) p) :=
  (FiniteAdelicGL.localGL_flathTopology p r).1

private local instance {F : Type u} [Field F] (p : InfinitePlace F) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n p.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) p.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → p.Completion))
  infer_instance

private local instance {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] (p : InfinitePlace F) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n (LocalBaseChangeAlgebra F E (.inl p))) :=
  (infiniteWeilMatrixCoordinates F E p n).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance

private theorem kappaIntertwiner_of_localCoordinates
    {K : Type*} [Field K] {n : ℕ} {S : Type*} [Group S]
    (d : S ≃* GeneralLinear n K)
    {V : Type*} {W : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GeneralLinear n K) V} {τ : Representation ℂ S W}
    (e : Representation.Equiv (π.comp d.toMonoidHom) τ) (A : W ≃ₗ[ℂ] W)
    (κ : Kˣ →* Circle) (weight : S → Circle)
    (hWeight : ∀ g, weight g = κ (GeneralLinear.determinant (d g)))
    (hCov : ∀ g x, τ g (A x) = (weight g : ℂ) • A (τ g x)) :
    IsKappaIntertwiner κ π (e.toLinearEquiv.symm.conj A.toLinearMap) := by
  let E := e.toLinearEquiv
  have hA_ne : A.toLinearMap ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := exists_ne (0 : V)
    apply hz
    apply E.injective
    apply A.injective
    change A.toLinearMap (E z) = A.toLinearMap (E 0)
    rw [h]
    rfl
  refine ⟨fun h => hA_ne (E.symm.conj.injective (h.trans (map_zero _).symm)), fun g => ?_⟩
  let g₀ := d.symm g
  have hChart : d g₀ = g := d.apply_symm_apply g
  have hEquiv (z : V) : E (π g z) = τ g₀ (E z) := by
    have he := e.toIntertwiningMap.isIntertwining _ _ g₀ z
    change E (π (d g₀) z) = τ g₀ (E z) at he
    rwa [hChart] at he
  ext z
  apply E.injective
  change E (π g (E.symm (A (E z)))) =
    E ((κ (GeneralLinear.determinant g) : ℂ) • E.symm (A (E (π g z))))
  simp only [hEquiv, map_smul, LinearEquiv.apply_symm_apply]
  simpa only [hWeight, hChart] using hCov g₀ (E z)

private theorem kappaDistribution_of_localCoordinates
    {S : Type*} {M : Type*} [Group S] [Group M] [TopologicalSpace S] [TopologicalSpace M]
    [IsTopologicalGroup S] [IsTopologicalGroup M] [MeasurableSpace S] [MeasurableSpace M]
    [BorelSpace S] [BorelSpace M] [T2Space S] [T2Space M] [LocallyCompactSpace S]
    [LocallyCompactSpace M] [TotallyDisconnectedSpace S] [TotallyDisconnectedSpace M]
    {V : Type*} {W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : S ≃ₜ* M) (m₀ : Measure M) [m₀.IsHaarMeasure]
    {π : Representation ℂ M V} {τ : Representation ℂ S W}
    (hπ : IsAdmissible π) (hτ : IsAdmissible τ)
    (e : Representation.Equiv (π.comp d.toMonoidHom) τ)
    (A : Module.End ℂ W) (f : SchwartzBruhat M) :
    letI := d.symm.isHaarMeasure_map m₀
    twistedDistribution (m₀.map d.symm) τ hτ A (TestFunction.pullback d.toHomeomorph f) =
      twistedDistribution m₀ π hπ (e.toLinearEquiv.symm.conj A) f := by
  let localHaar := m₀.map d.symm
  let : localHaar.IsHaarMeasure := d.symm.isHaarMeasure_map m₀
  let B := e.toLinearEquiv.symm.conj A
  have hConj : e.toLinearEquiv.conj B = A := by
    ext z
    change e.toLinearEquiv (e.toLinearEquiv.symm (A (e.toLinearEquiv (e.toLinearEquiv.symm z)))) =
      A z
    simp only [LinearEquiv.apply_symm_apply]
  let h := isAdmissible_comp_continuousMulEquiv π d hπ
  have hEquiv := twistedDistribution_eq_of_equivalent localHaar h hτ e B
  rw [hConj] at hEquiv
  let f₀ := TestFunction.pullback d.toHomeomorph f
  have hTest : TestFunction.pullback d.symm.toHomeomorph f₀ = f := by
    ext g
    exact congrArg f (d.apply_symm_apply g)
  have hMap (m' : Measure M) [m'.IsHaarMeasure] (hm : localHaar.map d = m') :
      twistedDistribution localHaar (π.comp d.toMonoidHom) h B f₀ =
        twistedDistribution m' π hπ B f := by
    subst m'
    let : (localHaar.map d).IsHaarMeasure := d.isHaarMeasure_map localHaar
    simpa only [hTest] using twistedDistribution_comp_equiv d localHaar π hπ h B f₀
  exact (DFunLike.congr_fun hEquiv f₀).trans
    (hMap m₀ (MeasurableEquiv.map_map_symm d.toHomeomorph.toMeasurableEquiv))

private theorem finiteRealizationDistribution_coordinates
    (K : Type u) [Field K] [NumberField K] (m : ℕ) (p : FinitePlace K)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (PlaceGroupPoints K (cyclicBaseGroup K (m + 1)) (.inr p)) W)
    (hτ : IsAdmissible τ) (P : LocalRealization K (m + 1) p) (hP : P.IsAdmissible)
    (e : Representation.Equiv (localRealizationPlaceRepresentation P) τ)
    (f : SchwartzBruhat (FiniteLocalGL K (m + 1) p)) :
    Character.distribution (baseSpectralFiniteHaar K (m + 1) p) τ hτ
        (baseSpectralFiniteTest K (m + 1) p f) =
      Character.distribution (finiteIntegralHaar K (m + 1) p) P.representation hP f := by
  let chart : PlaceGroupPoints K (cyclicBaseGroup K (m + 1)) (.inr p) ≃ₜ*
      FiniteLocalGL K (m + 1) p := localGLHomeomorph K (m + 1) (.inr p)
  let m₀ := finiteIntegralHaar K (m + 1) p
  let : m₀.IsHaarMeasure := finiteIntegralHaar_isHaar K (m + 1) p
  exact localFactor_distribution_eq chart m₀ τ hτ P.representation hP e f

private theorem fixedUpperFactor_trace
    (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] (m : ℕ) (s : Finset (FinitePlace F))
    (f : ∀ p : s, ∀ q : FinitePlacesAbove E p.1, SchwartzBruhat (FiniteLocalGL E (m + 1) q.1))
    (p : s) (q : FinitePlacesAbove E p.1) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (PlaceGroupPoints E (cyclicBaseGroup E (m + 1)) (.inr q.1)) W)
    (hτ : IsAdmissible τ) (P : LocalRealization E (m + 1) q.1) (hP : P.IsAdmissible)
    (e : Representation.Equiv (localRealizationPlaceRepresentation P) τ) (z : ℂ)
    (hTrace : ∃ t : ℝ, 0 < t ∧
      Character.distribution (finiteIntegralHaar E (m + 1) q.1) P.representation hP (f p q) =
        z * (t : ℂ)) :
    ∃ t : ℝ, 0 < t ∧ Character.distribution (baseSpectralFiniteHaar E (m + 1) q.1) τ hτ
      (baseSpectralFiniteTest E (m + 1) q.1
        (upperFiniteTestFamily F E (m + 1) s f (finitePreimagePlace F E s p q))) =
        z * (t : ℂ) := by
  rw [upperFiniteTestFamily_apply]
  obtain ⟨t, ht, hTrace⟩ := hTrace
  exact ⟨t, ht, (finiteRealizationDistribution_coordinates E m q.1 τ hτ P hP e (f p q)).trans
    hTrace⟩

private theorem splitFiniteProduct {τ : Type*} [DecidableEq τ]
    (s : Finset τ) (i : τ) (hi : i ∈ s) (f g : τ → ℂ) (a : ℂ)
    (h : ∀ j ∈ s.erase i, f j = g j) :
    a * (∏ j ∈ s, f j) = (a * ∏ j ∈ s.erase i, g j) * f i := by
  rw [← Finset.prod_erase_mul s f hi, Finset.prod_congr rfl h, mul_assoc]

private theorem comp_eq_of_eq_id {M N : Type*} [MulOne M] [MulOne N]
    (π : M →* N) (ρ : M →* M) (hρ : ρ = MonoidHom.id M) : π.comp ρ = π :=
  hρ.symm ▸ MonoidHom.comp_id π

private theorem twistedDistribution_congr_rep
    {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ν : Measure M) [ν.IsHaarMeasure] {π π' : Representation ℂ M W} (h : π = π')
    (hπ : IsAdmissible π) (hπ' : IsAdmissible π') (A : Module.End ℂ W)
    (f : SchwartzBruhat M) :
    twistedDistribution ν π hπ A f = twistedDistribution ν π' hπ' A f := by
  subst π'
  rfl

/- The trace comparison uses a common universe for the two number fields. The
representation universes remain independent. -/
abbrev CyclicInductionSplitCentreTraceComparisonStatement : Prop :=
  CyclicRegularInductionAtNonsplitPlacesSplitCentreTraceIdentityStatement.{u,u,v,w}

set_option maxHeartbeats 36000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem cyclicRegularInductionSplitCentreTraceIdentity_sameFieldUniverse :
    CyclicInductionSplitCentreTraceComparisonStatement.{u,v,w} := by
  classical
  intro hFL hSC hLift F E _ _ _ _ _ _ _ _ σ d hPrime hcyc v₀ w₀ hw₀ v₁ w₁ hv hw₁
    m T P₀ hT hP₀ hDistinct r hr P₁ hI₁ hA₁
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hPrime.ne_zero
  let : Module.Finite F E := hcyc.1
  let : IsGalois F E := hcyc.isGalois_and_zpowers.1
  let : IsCyclic (E ≃ₐ[F] E) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨σ, eq_top_iff.mpr fun τ _ => hcyc.isGalois_and_zpowers.2 τ⟩
  let rG := (m + 1) * l + m
  let nG := (m + 1) * l + m + 1
  let nH := m + 1
  have hRank : nG = nH * (l + 1) := by dsimp [nG, nH]; ring
  have hrG : r = rG := Nat.add_right_cancel (hr.trans hRank.symm)
  subst r
  let G := cyclicBaseGroup F nG
  let H := cyclicBaseGroup E nH
  let ZG := Gm (Spec (CommRingCat.of F))
  let ZH := Gm (Spec (CommRingCat.of E))
  let zG := GroupScheme.GeneralLinear.scalarTorus (Fin nG) (CommRingCat.of F)
  let zH := GroupScheme.GeneralLinear.scalarTorus (Fin nH) (CommRingCat.of E)
  let : (characterRestrict zG).range.FiniteIndex := scalarCharacter_finiteIndex F rG
  let : (characterRestrict zH).range.FiniteIndex := scalarCharacter_finiteIndex E m
  let : (Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant :=
    normOneHaarRightInvariant F G (isConnectedReductive_generalLinear F (Fin nG)).smooth
      (isConnectedReductive_generalLinear F (Fin nG)).connectedSpace
  let : (Measure.haar : Measure (normOneSubgroup E H)).IsMulRightInvariant :=
    normOneHaarRightInvariant E H (isConnectedReductive_generalLinear E (Fin nH)).smooth
      (isConnectedReductive_generalLinear E (Fin nH)).connectedSpace
  have hParams := cyclicInductionTraceParameters σ (l + 1) nH hcyc
  obtain ⟨χ, hNorm, b, e₀, S, hχInf, hχS, he₀, hSign, hLocalSign⟩ := hParams
  have hχ : χ.IsUnitary := hNorm.hasFiniteOrder.isUnitary
  have hSplitInf := unramifiedInfiniteCyclicSplit F E σ (l + 1) hcyc
  have hOrbit := cyclicInductionOrbitPresentations.{u,u,w} E σ (l + 1) m T hT
  obtain ⟨R, P, hConj, hCentre, hIA⟩ := hOrbit
  have hHaarG := cyclicTraceLocalHaar F E nG (fun _ => Measure.haar) (fun _ => Measure.haar)
    (fun _ => inferInstance) (fun _ => inferInstance)
  have hHaarH := cyclicTraceLocalHaar F E nH (fun _ => Measure.haar) (fun _ => Measure.haar)
    (fun _ => inferInstance) (fun _ => inferInstance)
  obtain ⟨MG, hMGInf, hMGFin⟩ := hHaarG
  obtain ⟨MH, hMHInf, hMHFin⟩ := hHaarH
  have hGeom := cyclicInductionSmoothGeometricComparisonAtLevels F E l m σ b e₀
    ZH zH (scalarCharacter_injective E m) PUnit (splitTorus.gmIso (Spec (CommRingCat.of E)))
    (scalar_isCentral E m)
    ZG zG (scalarCharacter_injective F rG) PUnit (splitTorus.gmIso (Spec (CommRingCat.of F)))
    (scalar_isCentral F rG) χ hχ hNorm MG.base MH.upper hFL hPrime hcyc he₀ hSign
    (fun p => ⟨MG.base_haar p, MH.upper_haar p⟩) (fun p => ⟨(hMGFin p).1, (hMHFin p).2⟩)
    {v₀, v₁} (Finset.univ.biUnion fun j => (P j).exceptional)
  obtain ⟨s, cGeom, hPlaces, hExcept, hcGeom, hTail, hCompare⟩ := hGeom
  rw [cyclicInductionUpperLevel_eq_exceptionalPreimage] at hExcept
  let sE := numberFieldExceptionalPreimage (L := E) s
  have hPE (j : Fin (l + 1)) : (P j).exceptional ⊆ sE := by
    intro p hp
    exact hExcept (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp⟩)
  let νG := ArchimedeanGL.leftHaarMeasure F nG
  let νH := ArchimedeanGL.leftHaarMeasure E nH
  let mInfG := νG.map (GeneralLinearGroupPoints.infiniteHomeomorph F nG).symm
  let mInfH := νH.map (GeneralLinearGroupPoints.infiniteHomeomorph E nH).symm
  have hInfG : mInfG.IsHaarMeasure :=
    (GeneralLinearGroupPoints.infiniteHomeomorph F nG).symm.isHaarMeasure_map νG
  have hInfH : mInfH.IsHaarMeasure :=
    (GeneralLinearGroupPoints.infiniteHomeomorph E nH).symm.isHaarMeasure_map νH
  have hH := splitCentreCuspidalSphericalData.{u,w} E m mInfH Measure.haar sE hInfH
  obtain ⟨DH, completeH, CH, upperChar, hIrrH, hHilbertH, hOrdH, hbH, hsH, hSumH, hPresH⟩ := hH
  let := completeH
  obtain ⟨RH, PH, aH, hInjH, hLocH, hSpecH, hSatH, hEulerH⟩ := hPresH
  have hG := splitCentreDeterminantSphericalData.{u,v} F rG mInfG Measure.haar s χ
    hNorm.hasFiniteOrder hInfG hχInf (fun p hp => (hTail p hp).1)
  obtain ⟨DG, CG, bad, A, c, ξ, hBad, hCov, hA, hOrdG, hbG, hsG, hSumG, hPresG⟩ := hG
  let := DG.complete
  obtain ⟨RG, PG, aG, hInjG, hLocG, hSpecG, hSatG, hEulerG⟩ := hPresG
  have hSelect := cyclicInductionSelectSphericalOrbit.{u,u,w} E σ (l + 1) m mInfH
    Measure.haar T R P hConj hCentre hIA sE hPE DH completeH CH hIrrH hHilbertH RH PH hLocH
  obtain ⟨o, hSelected, hOLoc⟩ := hSelect
  let : w₁.1.asIdeal.LiesOver v₁.asIdeal := w₁.2
  let κ : (FiniteCompletion F v₁)ˣ →* Circle := cyclicInductionPlaceCharacter χ hχ (.inr v₁)
  let b₁ := inductionBasisAtUniquePlace w₁ hw₁ b
  let e₁ := algebraMap E (FiniteCompletion E w₁.1) e₀
  let μG₁ := finiteIntegralHaar F nG v₁
  let μH₁ := finiteIntegralHaar E nH w₁.1
  let : μG₁.IsHaarMeasure := finiteIntegralHaar_isHaar F nG v₁
  let : μH₁.IsHaarMeasure := finiteIntegralHaar_isHaar E nH w₁.1
  let X := CyclicInductionRegularMatchingPair (m := m) w₁ b₁ κ
    (uniquePlaceCompletionAutEquiv w₁ hw₁ σ) e₁ μG₁ μH₁
  have hκ : Continuous κ := continuous_cyclicInductionPlaceCharacter_finite v₁ χ hχ
  have hKer : κ.ker = LocalClassField.normSubgroup (FiniteCompletion F v₁)
      (FiniteCompletion E w₁.1) :=
    cyclicInductionPlaceCharacter_ker_finite v₁ w₁ χ hχ hNorm
  obtain ⟨he₁, hSign₁⟩ := hLocalSign v₁ w₁ hw₁
  let trace (x : X) :=
    Character.distribution μH₁ (P₁.localComponent w₁.1).representation hA₁ x.1.2
  have hSelectedTrace (j : Fin (l + 1)) (x : X) :
      Character.distribution μH₁ ((PH (o j).1).localComponent w₁.1).representation
        (hLocH (o j).1 w₁.1).2.1 x.1.2 = trace x := by
    have h := cyclicInduction_commonLocalTraceOnOrbit
      (F := F) (E := E) (v₁ := v₁) (m := m) (l := l + 1) w₁ hw₁ σ hcyc
      P₁ (PH (o j).1) j (hSelected j) hI₁ (hLocH (o j).1 w₁.1).1
      hA₁ (hLocH (o j).1 w₁.1).2.1 κ b₁ e₁ hκ hKer he₁ hSign₁ μG₁ μH₁
    exact h x
  have hSph := cyclicInductionSphericalTail (m := m) σ b e₀ χ hχ s hcyc
    (fun p => (hTail p.1 p.2).2.1) (fun p => (hTail p.1 p.2).2.2)
    _ _ aH aG upperChar ξ hSatH hSatG hsH hsG
    (fun p h => ⟨_, fun Q => hbH Q p h⟩) (fun p h => ⟨_, fun Q => hbG Q p h⟩)
  obtain ⟨a, ω, upper, hSat, hInd, hBase, hBound, hStar, hξ, hOrb, hVal⟩ := hSph
  have hFree : ∀ i : ℕ, 0 < i → i < l + 1 →
      ∃ (U : CuspidalOperatorRealization E m) (Q : CuspidalSpectralPresentation.{u,w} U),
        T.isoClass.IsGaloisConjugate (σ ^ i) U.isoClass ∧
        (Q.localComponent w₀.1).IsIrreducible ∧
        (Q.localComponent w₀.1).isoClass ≠ (P₀.localComponent w₀.1).isoClass := by
    intro i hi hlt
    obtain ⟨U, Q, hU, hQ, hne⟩ := hDistinct i hi hlt
    exact ⟨U, Q, hU, hQ.elim fun hI _ => hI, hne⟩
  have hOrbitCharacters := cyclicInductionSphericalOrbitCharacters (r := rG)
    σ T w₀ P₀ P₁ s hcyc (hP₀.elim fun hI _ => hI) hFree
    _ (fun Q => RH Q.1) (fun Q => PH Q.1)
    (fun Q => SpectralSystem.mk sE fun q hq => aH Q ⟨q, hq⟩)
    (fun Q => a (.inl Q)) (fun Q => ω (.inl Q))
    (fun Q p => hSat (.inl Q) p) hInd R P o hConj hSelected
    (fun j p q hq => (tailPlaceAbove F E p q).2 (hPE j hq))
    (by
      intro j p q hq hq'
      let w := tailPlaceAbove F E p q
      exact congrArg Eigenvalues.eulerPolynomial
        (factoredCuspidalLocalSatakeLabel_eq_spectrum q.1 ((P j).localComponent q.1)
          ((CH (o j).1).ρ q.1) ((CH (o j).1).admissible q.1)
          (hIA j q.1).1 (hIA j q.1).2 (hOLoc j q.1) (upperChar (o j) w)
          (hOrdH (o j) w) (hSatH (o j) w) ((P j).hasSpectrum q.1 hq')))
  obtain ⟨i₀, ho, hmem, hRef⟩ := hOrbitCharacters
  let μGInf (p : InfinitePlace F) := MG.base (.inl p)
  let μHInf (p : InfinitePlace F) := MH.upper (.inl p)
  let : ∀ p, (μGInf p).IsHaarMeasure := fun p => MG.base_haar (.inl p)
  let : ∀ p, (μHInf p).IsHaarMeasure := fun p => MH.upper_haar (.inl p)
  let : νH.IsHaarMeasure := ArchimedeanGL.leftHaarMeasure_isHaarMeasure E nH
  have hArch := cyclicInductionSpectralOrbitData (K := F) (L := E) (l + 1) m
    parabolicDynamic ZH zH (scalarCharacter_injective E m) PUnit
    (splitTorus.gmIso (Spec (CommRingCat.of E))) (scalar_isCentral E m) νH
    CH (fun j => (o j).1) b χ hχ hNorm.hasFiniteOrder σ e₀
    hcyc hχInf hSplitInf he₀ hSign μGInf μHInf
  obtain ⟨φInf, fInf, aInf, haInf, hSmoothInf, hMatchInf, hTensorInf, hTraceInf⟩ := hArch
  have hUnitary : HasUnitaryCentralCharacter T :=
    generalLinearFormClassUnitaryCentralCharacter E m T
      (generalLinearCuspidalForm_descends_of_splitCentre E m T hT)
  have hPresent : ∃ Q : CuspidalSpectralPresentation.{u,w} T,
      HasIrreducibleAdmissibleComponents Q := by
    have h := cuspidalIrreducibleAdmissibleFiniteSliceExistence E m T
    obtain ⟨A, hA⟩ := h
    have h := T.exists_presentation_of_finiteSlice A hA.1 hA.2
    obtain ⟨Q, hQ⟩ := h
    exact CuspidalSpectralPresentation.exists_small.{u,u,w} Q hQ
  have hFixed (p : s) := cyclicInductionFixedFiniteOrbitTests σ b χ hχ e₀
    w₀ T P₀ R P hIA p.1 hSC hLift hPrime hcyc hNorm he₀ hSign hw₀ hP₀
    hDistinct hUnitary hPresent hConj
  choose φFixed fFixed cFixed zFixed hcFixed hzFixed hMatchFixed hCTFixed hTraceFixed using hFixed
  have hv₀s : v₀ ∈ s := hPlaces (by simp)
  have hv₁s : v₁ ∈ s := hPlaces (by simp)
  let s₀ : s := ⟨v₀, hv₀s⟩
  let s₁ : s := ⟨v₁, hv₁s⟩
  let q₀ : sE := finitePreimagePlace F E s s₀ w₀
  let q₁ : sE := finitePreimagePlace F E s s₁ w₁
  have hSingle (x : X) := cyclicInductionSinglePlaceFiniteTests v₁ w₁ hw₁ b σ χ hχ e₀
    x.1.1 x.1.2 x.2.2.2
  choose f₁ hf₁ hProd₁ hMatch₁ using hSingle
  let φFin (x : X) (p : s) : SchwartzBruhat (FiniteLocalGL F nG p.1) :=
    if hp : v₁ = p.1 then hp ▸ x.1.1 else φFixed p
  let fFin (x : X) (p : s) : ∀ q : FinitePlacesAbove E p.1, SchwartzBruhat (FiniteLocalGL E nH q.1) :=
    if hp : v₁ = p.1 then hp ▸ f₁ x else fFixed p
  let cFin (p : s) : ℝ := if v₁ = p.1 then 1 else cFixed p
  let cUpper : ℂ := ∏ p : s, (cFin p : ℂ)
  let fUpper (x : X) := upperFiniteTestFamily F E nH s (fFin x)
  let fGrouped (x : X) (p : s) :=
    (cFin p : ℂ) • finiteWeilProductTest F E nH p.1 (fFin x p)
  let detWeight := (adelicUnitaryDeterminant F nG χ hNorm.hasFiniteOrder).toMonoidHom
  let localDetWeight (p : FinitePlace F) :=
    detWeight.comp ((AdelicGroupPoints.ofPlace F G (.inr p)).comp
      (localGLEquiv F nG (.inr p)).symm.toMonoidHom)
  have hWeight (p : FinitePlace F) : localDetWeight p =
      (cyclicInductionPlaceCharacter χ hχ (.inr p)).comp GeneralLinear.determinant :=
    MonoidHom.ext fun g => cyclicInductionAdelicDetCharacter_ofPlace F nG χ hχ (.inr p) g
  have hTest₁ (x : X) : fUpper x q₁ = x.1.2 := by
    rw [show fUpper x q₁ = fFin x s₁ w₁ from upperFiniteTestFamily_apply F E nH s _ s₁ w₁]
    simpa only [fFin, s₁, dite_true] using hf₁ x
  have hTest₀ (x : X) : fUpper x q₀ = fFixed s₀ w₀ := by
    rw [show fUpper x q₀ = fFin x s₀ w₀ from upperFiniteTestFamily_apply F E nH s _ s₀ w₀]
    simp only [fFin, s₀, dite_eq_right hv]
  have hGrouped₁ (x : X) (g : GeneralLinear nH (LocalBaseChangeAlgebra F E (.inr v₁))) :
      fGrouped x s₁ g = x.1.2 (finiteTensorUniqueMatrixEquiv v₁ w₁ hw₁ nH g) := by
    simpa only [fGrouped, cFin, fFin, s₁, ite_true, dite_true, Complex.ofReal_one, one_smul]
      using hProd₁ x g
  let embedFin (p : FinitePlace F) := algebraRestrictionEmbedding
    (F := placeCompletion F (.inr p)) (E := LocalBaseChangeAlgebra F E (.inr p))
    (show Module.Basis (Fin (l + 1)) (placeCompletion F (.inr p)) (LocalBaseChangeAlgebra F E (.inr p))
      from b.baseChange (placeCompletion F (.inr p))) nH
  have hMatchFin (x : X) (p : s) :
      AreWeightedTransferMatching (embedFin p.1)
        (localDetWeight p.1) (cyclicInductionPlaceFactor (m := nH) b χ hχ σ e₀ (.inr p.1))
        (MG.base (.inr p.1)) (MH.upper (.inr p.1)) (φFin x p) (fGrouped x p) := by
    rw [hWeight, (hMGFin p.1).1, (hMHFin p.1).2]
    rcases p with ⟨p, hp⟩
    by_cases h : v₁ = p
    · subst p
      simpa only [embedFin, φFin, fGrouped, cFin, fFin, dite_true, ite_true, Complex.ofReal_one, one_smul]
        using! hMatch₁ x
    · simpa only [embedFin, φFin, fGrouped, cFin, fFin, dite_eq_right h, ite_eq_right h] using!
        hMatchFixed ⟨p, hp⟩
  let : νG.IsHaarMeasure := ArchimedeanGL.leftHaarMeasure_isHaarMeasure F nG
  let : mInfG.IsHaarMeasure := hInfG
  let BInf := archimedeanTensorTest F nG φInf
  let dG := GeneralLinearGroupPoints.infiniteHomeomorph F nG
  have hBInf : Integrable ((BInf : InfiniteAdelicGL F nG → ℂ) ∘ dG) mInfG :=
    (BInf.continuous.comp dG.continuous).integrable_of_hasCompactSupport
      (BInf.hasCompactSupport.comp_homeomorph dG.toHomeomorph)
  let V := {p : FinitePlace F // p ∉ s}
  let HeckeAt (p : V) := SphericalHeckeAlgebra (CompletionPadic.padicField p.1) rG
  let I := {Q : DH // ∀ w : {w : FinitePlace E // w ∉ sE},
    fixedVectors ((CH Q).ρ w.1) (baseSpectralIntegralSubgroup E nH w.1).toSubgroup ≠ ⊥}
  let J := {Q : {Q : DG.summands // DG.perm Q = Q} // ∀ p : V,
    fixedVectors ((CG Q).ρ p.1) (baseSpectralIntegralSubgroup F nG p.1).toSubgroup ≠ ⊥}
  let fixedUpper := upperFiniteTestFamily F E nH s fFixed
  let testH (f : ∀ w : sE, SchwartzBruhat (FiniteLocalGL E nH w.1)) (w : FinitePlace E) :=
    if hw : w ∈ sE then baseSpectralFiniteTest E nH w (f ⟨w, hw⟩) else
      TestFunction.characteristic (baseSpectralIntegralSubgroup E nH w).isClopen
        (isCompact_glIntegralSubgroup E nH w)
  let localH (Q : I) (w : FinitePlace E) :=
    Character.distribution (baseSpectralFiniteHaar E nH w) ((CH Q.1).ρ w) ((CH Q.1).admissible w)
  let padH (Q : I) (f : ∀ w : sE, SchwartzBruhat (FiniteLocalGL E nH w.1)) (w : FinitePlace E) :=
    localH Q w (testH f w)
  let archH (Q : I) := archimedeanFactorTrace (C := CH Q.1) (hb := haInf)
  let awayH (Q : I) := cUpper * (((CH Q.1).scale : ℂ) * archH Q *
    ∏ w ∈ sE.erase w₁.1, padH Q fixedUpper w)
  let ordinary (Q : I) (x : X) :=
    Character.distribution μH₁ ((PH Q.1).localComponent w₁.1).representation
      (hLocH Q.1 w₁.1).2.1 x.1.2
  have hFixedAt (x : X) (w : sE) (hw : w.1 ≠ w₁.1) : fUpper x w = fixedUpper w := by
    let p : s := ⟨w.1.under (𝓞 F), (mem_numberFieldExceptionalPreimage s w.1).mp w.2⟩
    let q : FinitePlacesAbove E p.1 := ⟨w.1, liesOver_under w.1⟩
    have hp : v₁ ≠ p.1 := by
      intro he
      have hLie : w.1.asIdeal.LiesOver v₁.asIdeal := he.symm ▸ q.2
      exact hw (congrArg Subtype.val (hw₁ ⟨w.1, hLie⟩))
    have hq : finitePreimagePlace F E s p q = w := Subtype.ext rfl
    rw [← hq]
    change upperFiniteTestFamily F E nH s (fFin x) (finitePreimagePlace F E s p q) =
      upperFiniteTestFamily F E nH s fFixed (finitePreimagePlace F E s p q)
    rw [upperFiniteTestFamily_apply, upperFiniteTestFamily_apply]
    simp only [fFin, dite_eq_right hp]
  have hStripH (Q : I) (x : X) :
      (∏ w ∈ sE ∪ (CH Q.1).exceptional, padH Q (fUpper x) w) =
        ∏ w ∈ sE, padH Q (fUpper x) w := by
    symm
    refine Finset.prod_subset Finset.subset_union_left (fun w _ hw => ?_)
    have ht : testH (fUpper x) w = baseSpectralSphericalTest E m w 1 :=
      (dite_eq_right hw).trans (baseSpectralSphericalTest_one E m w).symm
    exact (congrArg (localH Q w) ht).trans ((hOrdH Q ⟨w, hw⟩ 1).trans (map_one _))
  have hAtH (Q : I) (x : X) : padH Q (fUpper x) w₁.1 = ordinary Q x := by
    obtain ⟨e⟩ := (hLocH Q.1 w₁.1).2.2
    have ht : testH (fUpper x) w₁.1 = baseSpectralFiniteTest E nH w₁.1 x.1.2 :=
      (dite_eq_left q₁.2).trans (congrArg (baseSpectralFiniteTest E nH w₁.1) (hTest₁ x))
    exact (congrArg (localH Q w₁.1) ht).trans
      (finiteRealizationDistribution_coordinates E m w₁.1 ((CH Q.1).ρ w₁.1)
        ((CH Q.1).admissible w₁.1) ((PH Q.1).localComponent w₁.1)
        (hLocH Q.1 w₁.1).2.1 e x.1.2)
  have hUpperProduct (Q : I) (x : X) :
      cUpper * (((CH Q.1).scale : ℂ) * archH Q *
        ∏ w ∈ sE ∪ (CH Q.1).exceptional, padH Q (fUpper x) w) = awayH Q * ordinary Q x := by
    let b := ((CH Q.1).scale : ℂ) * archH Q
    have hAway (w : FinitePlace E) (hw : w ∈ sE.erase w₁.1) :
        padH Q (fUpper x) w = padH Q fixedUpper w := by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
      apply congrArg (localH Q w)
      simp only [testH, dite_eq_left hmem, hFixedAt x ⟨w, hmem⟩ hne]
    calc
      _ = cUpper * (b * ∏ w ∈ sE, padH Q (fUpper x) w) :=
        congrArg (fun z => cUpper * (b * z)) (hStripH Q x)
      _ = (cUpper * b) * ∏ w ∈ sE, padH Q (fUpper x) w := (mul_assoc _ _ _).symm
      _ = ((cUpper * b) * ∏ w ∈ sE.erase w₁.1, padH Q fixedUpper w) *
          padH Q (fUpper x) w₁.1 :=
        splitFiniteProduct sE w₁.1 q₁.2 _ _ _ hAway
      _ = awayH Q * ordinary Q x :=
        congrArg₂ (· * ·) (mul_assoc cUpper b _) (hAtH Q x)
  let testG (f : ∀ p : s, SchwartzBruhat (FiniteLocalGL F nG p.1)) (p : FinitePlace F) :=
    if hp : p ∈ s then baseSpectralFiniteTest F nG p (f ⟨p, hp⟩) else
      TestFunction.characteristic (baseSpectralIntegralSubgroup F nG p).isClopen
        (isCompact_glIntegralSubgroup F nG p)
  let localG (Q : J) (p : FinitePlace F) :=
    twistedDistribution (baseSpectralFiniteHaar F nG p) ((CG Q.1).ρ p) ((CG Q.1).admissible p)
      (A Q.1 p).toLinearMap
  let padG (Q : J) (f : ∀ p : s, SchwartzBruhat (FiniteLocalGL F nG p.1)) (p : FinitePlace F) :=
    localG Q p (testG f p)
  let archG (Q : J) := archimedeanFactorTrace (C := CG Q.1) (hb := hBInf)
  let awayG (Q : J) := c Q.1 * archG Q * ∏ p ∈ (s ∪ bad Q.1).erase v₁, padG Q φFixed p
  let twisted (Q : J) (x : X) := padG Q (φFin x) v₁
  have hLowerProduct (Q : J) (x : X) :
      c Q.1 * archG Q * (∏ p ∈ s ∪ bad Q.1, padG Q (φFin x) p) = awayG Q * twisted Q x := by
    refine splitFiniteProduct (s ∪ bad Q.1) v₁ (Finset.mem_union_left _ hv₁s)
      (padG Q (φFin x)) (padG Q φFixed) (c Q.1 * archG Q) fun p hp => ?_
    have hne := (Finset.mem_erase.mp hp).1
    apply congrArg (localG Q p)
    by_cases hs : p ∈ s
    · simp only [testG, dite_eq_left hs, φFin, dite_eq_right (Ne.symm hne)]
    · simp only [testG, dite_eq_right hs]
  let awayPlaces := sE.erase w₁.1
  have hAwayMem (w : awayPlaces) : w.1 ∈ sE := (Finset.mem_erase.mp w.2).2
  let pBelow (w : awayPlaces) : s :=
    ⟨w.1.under (𝓞 F), (mem_numberFieldExceptionalPreimage s w.1).mp (hAwayMem w)⟩
  let qAbove (w : awayPlaces) : FinitePlacesAbove E (pBelow w).1 := ⟨w.1, liesOver_under w.1⟩
  have hAwayTrace (w : awayPlaces) (j : Fin (l + 1)) :
      ∃ t : ℝ, 0 < t ∧ padH (o j) fixedUpper w.1 = zFixed (pBelow w) * (t : ℂ) := by
    dsimp only [padH, localH, testH]
    rw [dite_eq_left (hAwayMem w)]
    let q := qAbove w
    obtain ⟨e⟩ := hOLoc j q.1
    refine fixedUpperFactor_trace F E m s fFixed (pBelow w) q ((CH (o j).1).ρ q.1)
      ((CH (o j).1).admissible q.1) ((P j).localComponent q.1) (hIA j q.1).2 e
      (zFixed (pBelow w)) ?_
    exact hTraceFixed (pBelow w) q j
  choose t ht htTrace using hAwayTrace
  choose aArch haArch haArchTrace using hTraceInf
  let cReal : ℝ := ∏ p : s, cFin p
  have hcReal : 0 < cReal := Finset.prod_pos fun p _ => by
    by_cases h : v₁ = p.1
    · simpa only [cFin, ite_eq_left h] using zero_lt_one' ℝ
    · simpa only [cFin, ite_eq_right h] using hcFixed p
  let zAway : ℂ := ∏ w : awayPlaces, zFixed (pBelow w)
  have hzAway : zAway ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => hzFixed (pBelow w)
  let weight (j : Fin (l + 1)) : ℝ :=
    cReal * ((CH (o j).1).scale * aArch j * ∏ w : awayPlaces, t w j)
  have hWeightPos (j : Fin (l + 1)) : 0 < weight j :=
    mul_pos hcReal (mul_pos (mul_pos (CH (o j).1).scale_pos (haArch j))
      (Finset.prod_pos fun w _ => ht w j))
  have hWeightAway (j : Fin (l + 1)) : awayH (o j) = zAway * (weight j : ℂ) := by
    have hProd : (∏ w ∈ sE.erase w₁.1, padH (o j) fixedUpper w) =
        zAway * ((∏ w : awayPlaces, t w j : ℝ) : ℂ) := by
      rw [← Finset.prod_coe_sort, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w _ => htTrace w j
    have hArch : archH (o j) = (aArch j : ℂ) := haArchTrace j
    simp only [awayH, hProd, hArch, weight, Complex.ofReal_mul, cReal,
      Complex.ofReal_prod, cUpper]
    ring
  have hAwayNonzero : (∑ j, awayH (o j)) ≠ 0 := by
    simp only [hWeightAway, ← Finset.mul_sum, ← Complex.ofReal_sum]
    exact mul_ne_zero hzAway (Complex.ofReal_ne_zero.mpr
      (Finset.sum_pos (fun j _ => hWeightPos j) ⟨0, Finset.mem_univ _⟩).ne')
  have hLocalTrace (j : Fin (l + 1)) (x : X) : ordinary (o j) x = trace x :=
    hSelectedTrace j x
  let chartG : PlaceGroupPoints F G (.inr v₁) ≃ₜ* FiniteLocalGL F (rG + 1) v₁ :=
    localGLHomeomorph F nG (.inr v₁)
  let πG (Q : J) : Representation ℂ (FiniteLocalGL F nG v₁) ((PG Q.1).localComponent v₁).Space :=
    ((PG Q.1).localComponent v₁).representation
  let eqG (Q : J) : Representation.Equiv ((πG Q).comp chartG.toMonoidHom) ((CG Q.1).ρ v₁) :=
    Classical.choice (show Nonempty
      (Representation.Equiv (localRealizationPlaceRepresentation ((PG Q.1).localComponent v₁))
        ((CG Q.1).ρ v₁)) from (hLocG Q.1 v₁).2.2)
  let twistG (Q : J) := (eqG Q).toLinearEquiv.symm.conj (A Q.1 v₁).toLinearMap
  have hCovWeight (g : PlaceGroupPoints F G (.inr v₁)) :
      detWeight (ofPlace F G (.inr v₁) g) = κ (GeneralLinear.determinant (chartG g)) := by
    have h := DFunLike.congr_fun (hWeight v₁) (chartG g)
    change detWeight (ofPlace F G (.inr v₁) (chartG.symm (chartG g))) =
      κ (GeneralLinear.determinant (chartG g)) at h
    rwa [chartG.symm_apply_apply] at h
  have hKappa (Q : J) : IsKappaIntertwiner κ (πG Q) (twistG Q) := by
    let : Nontrivial ((PG Q.1).localComponent v₁).Space :=
      Langlands.CharacterSeparation.nontrivial_of_isIrreducible (hLocG Q.1 v₁).1
    exact kappaIntertwiner_of_localCoordinates chartG.toMulEquiv (eqG Q) (A Q.1 v₁)
      κ (fun g => detWeight (ofPlace F G (.inr v₁) g)) hCovWeight (hCov Q.1 v₁)
  have hAdmG (Q : J) : IsAdmissible (πG Q) := (hLocG Q.1 v₁).2.1
  have hTraceG (Q : J) (x : X) : twisted Q x =
      twistedDistribution μG₁ (πG Q) (hAdmG Q) (twistG Q) x.1.1 := by
    have ht : testG (φFin x) v₁ = baseSpectralFiniteTest F nG v₁ x.1.1 :=
      (dite_eq_left hv₁s).trans (congrArg (baseSpectralFiniteTest F nG v₁) (dite_eq_left rfl))
    exact (congrArg (localG Q v₁) ht).trans
      (kappaDistribution_of_localCoordinates chartG μG₁ (hAdmG Q)
        ((CG Q.1).admissible v₁) (eqG Q) (A Q.1 v₁).toLinearMap x.1.1)
  let ρ : FiniteLocalGL F nG v₁ →* FiniteLocalGL F nG v₁ :=
    (GeneralLinear.reindex (R := FiniteCompletion F v₁) (finCongr hRank)).symm.toMonoidHom
  have hρ : ρ = MonoidHom.id _ := by
    change (GeneralLinear.reindex (R := FiniteCompletion F v₁)
      (finCongr (rfl : nG = nG))).symm.toMonoidHom = _
    exact congrArg (fun e : FiniteLocalGL F nG v₁ ≃* FiniteLocalGL F nG v₁ =>
      e.symm.toMonoidHom) GeneralLinear.reindex_finCongr_rfl
  have hπRank (Q : J) : (πG Q).comp ρ = πG Q :=
    comp_eq_of_eq_id (πG Q) ρ hρ
  have hAdmRank (Q : J) : IsAdmissible ((πG Q).comp ρ) :=
    (congrArg IsAdmissible (hπRank Q)).mpr (hAdmG Q)
  have hKappaRank (Q : J) : IsKappaIntertwiner κ ((πG Q).comp ρ) (twistG Q) :=
    (congrArg (fun π => IsKappaIntertwiner κ π (twistG Q)) (hπRank Q)).mpr (hKappa Q)
  have hTraceRank (Q : J) (x : X) :
      twisted Q x = twistedDistribution μG₁ ((πG Q).comp ρ) (hAdmRank Q) (twistG Q) x.1.1 :=
    (hTraceG Q x).trans (twistedDistribution_congr_rep μG₁ (hπRank Q).symm
      (hAdmG Q) (hAdmRank Q) (twistG Q) x.1.1)
  suffices hComparison : ∀ (x : X) (T' : Finset V) (h : ∀ p : V, HeckeAt p),
      ∃ U D : ℂ,
        HasSum (fun Q : I => (awayH Q * ordinary Q x) * ∏ p ∈ T', ω (.inl Q) p (h p)) U ∧
        HasSum (fun Q : J => (awayG Q * twisted Q x) * ∏ p ∈ T', ω (.inr Q) p (h p)) D ∧
        U = ((l + 1 : ℕ) : ℂ) * (cGeom : ℂ) * D by
    have hNumerical := cyclicInductionHeckeComparisonFromNumericalSpectra.{u,u,v,w}
      (F := F) (E := E) (v₁ := v₁) (m := m) (r := rG) (l := l + 1)
      w₁ hw₁ σ hRank P₁ κ b₁ e₁ μG₁ μH₁
    have hHecke := hNumerical hcyc s I J (fun Q => RH Q.1) (fun Q => PH Q.1)
      (fun Q => RG Q.1) (fun Q => PG Q.1)
      (fun Q => SpectralSystem.mk sE fun q hq => aH Q ⟨q, hq⟩)
      (fun Q => SpectralSystem.mk s fun p hp => aG Q ⟨p, hp⟩) hEulerH hEulerG
      ω a awayH awayG ordinary twisted (((l + 1 : ℕ) : ℂ) * (cGeom : ℂ))
      hSat hInd hBase hBound hStar hComparison
      (fun _ _ h => Subtype.ext (hInjH h)) (fun _ _ h => Subtype.ext (hInjG h))
      i₀ o (fun j => awayH (o j)) ho hAwayNonzero hmem hRef
      (fun j => ⟨hSelected j, (hLocH (o j).1 w₁.1).1⟩) (fun j => (hLocH (o j).1 w₁.1).2.1)
      trace hLocalTrace (fun j x => congrArg (awayH (o j) * ·) (hLocalTrace j x))
      hAdmRank twistG hKappaRank hTraceRank
    refine cyclicInductionCuspidalTraceAssembly.{u,u,v,w} F E σ (l + 1) hcyc v₀ w₀ v₁ w₁ hw₁
      m rG hRank T P₀ P₁ (hP₀.elim fun hI _ => hI) hFree hI₁
      ⟨κ, b₁, e₁, hκ, hKer, he₁, hSign₁, ?_⟩
    intro μG _ μH _
    exact cyclicInductionHeckeComparisonMeasureChange.{u,u,v,w}
      (F := F) (E := E) (v := v₁) (m := m) (r := rG) (l := l + 1)
      w₁ hw₁ σ hRank P₁ κ b₁ e₁ μG₁ μH₁ μG μH hHecke
  have hLowerHeckeProduct (Q : J) (T' : Finset V) (h : ∀ p : V, HeckeAt p) :
      (∏ p ∈ T', ω (.inr Q) p (h p)) = ∏ p ∈ T', ξ Q p (h p) :=
    Finset.prod_congr rfl fun p _ =>
      congrArg (fun a : HeckeAt p →ₐ[ℂ] ℂ => a (h p)) (hξ Q p)
  have hSpectral := cyclicInductionSmoothFactoredSpectralComparison.{u,0} F E l b m
    parabolicDynamic parabolicDynamic ZH zH (scalarCharacter_injective E m) PUnit
    (splitTorus.gmIso (Spec (CommRingCat.of E))) (scalar_isCentral E m)
    ZG zG (scalarCharacter_injective F rG) PUnit
    (splitTorus.gmIso (Spec (CommRingCat.of F))) (scalar_isCentral F rG)
    χ hNorm.hasFiniteOrder MG.base MH.upper (cyclicInductionPlaceFactor (m := nH) b χ hχ σ e₀)
    νG νH s cGeom DH CH upperChar hSumH DG CG bad A c ξ hSumG hCompare
    (show νG.IsHaarMeasure from inferInstance) (show νH.IsHaarMeasure from inferInstance)
    φInf fInf hSmoothInf aInf hTensorInf hMatchInf
  have hSpectralAt (x : X) := hSpectral (φFin x) (Idx := PUnit) (fun _ => cUpper)
    (fun _ => fUpper x) (fGrouped x)
    (by
      intro g
      simp only [Fintype.sum_unique, fUpper]
      have hEval (p : s) :
          finiteWeilLocalTensorTest F E nH s (fUpper x) p (g p) =
            finiteWeilProductTest F E nH p.1 (fFin x p) (g p) :=
        congrArg (fun test => test (g p))
          (finiteWeilLocalTensorTest_upperFiniteTestFamily F E nH s (fFin x) p)
      change cUpper * (∏ p : s, finiteWeilLocalTensorTest F E nH s (fUpper x) p (g p)) =
        ∏ p : s, (cFin p : ℂ) * finiteWeilProductTest F E nH p.1 (fFin x p) (g p)
      rw [show (∏ p : s, finiteWeilLocalTensorTest F E nH s (fUpper x) p (g p)) =
        ∏ p : s, finiteWeilProductTest F E nH p.1 (fFin x p) (g p) from
        Finset.prod_congr rfl (fun p _ => hEval p)]
      exact Finset.prod_mul_distrib.symm)
    (hMatchFin x)
    ⟨s₁, (by
      intro g hg
      exact (x.2.1 g (by simpa only [φFin, s₁, dite_true] using hg)).isRegularSemisimple), (by
      intro g hg
      rw [hGrouped₁] at hg
      change IsRegularSemisimple (embedFin v₁ g)
      have he :
          restrictionEmbedding b₁ nH (finiteTensorUniqueMatrixEquiv v₁ w₁ hw₁ nH g) =
            embedFin v₁ g :=
        restrictionEmbedding_finiteTensorUniqueMatrixEquiv v₁ w₁ hw₁ b g
      rw [← he]
      exact (x.2.2.1 _ hg).isRegularSemisimple)⟩
    ⟨s₀, by simpa only [φFin, s₀, dite_eq_right hv] using (hCTFixed s₀ rfl).1⟩
    ⟨q₀, fun _ => by rw [hTest₀]; exact (hCTFixed s₀ rfl).2 w₀⟩
    ⟨s₁, by
      intro g hg
      exact x.2.1 g (by simpa only [φFin, s₁, dite_true] using! hg)⟩
    ⟨q₁, fun _ g hg => by
      rw [hTest₁] at hg
      exact isRegularElliptic_of_uniquePlaceRestriction w₁ hw₁ σ b hcyc (x.2.2.1 g hg)⟩
    hBInf haInf
  have hSums (x : X) (T' : Finset V) (h : ∀ p : V, HeckeAt p) :=
    hSpectralAt x T' h (fun p => upper p (h p)) (by
      intro p _
      change AreWeightedTransferMatching (embedFin p.1) (localDetWeight p.1)
        (cyclicInductionPlaceFactor (m := nH) b χ hχ σ e₀ (.inr p.1))
        (MG.base (.inr p.1)) (MH.upper (.inr p.1)) _ _
      rw [hWeight, (hMGFin p.1).1, (hMHFin p.1).2]
      exact hOrb p (h p))
  intro x T' h
  have hs := hSums x T' h
  obtain ⟨U, D, hU, hD, hUD⟩ := hs
  have hD' : HasSum (fun Q : J => (c Q.1 * archG Q * ∏ p ∈ s ∪ bad Q.1, padG Q (φFin x) p) *
      ∏ p ∈ T', ξ Q p (h p)) D := hD
  refine ⟨U, D, hU.congr_fun ?_, hD'.congr_fun ?_, hUD⟩
  · intro Q
    simp only [Fintype.sum_unique]
    exact congrArg₂ (· * ·) (hUpperProduct Q x).symm
      (Finset.prod_congr rfl fun p _ => hVal p (h p) Q)
  · intro Q
    exact congrArg₂ (· * ·) (hLowerProduct Q x).symm (hLowerHeckeProduct Q T' h)

end Langlands.TraceFormula
