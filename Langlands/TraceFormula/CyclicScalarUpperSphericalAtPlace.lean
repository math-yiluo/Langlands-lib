import Langlands.TraceFormula.CyclicScalarUpperTwistedSatakeLabel
import Langlands.Automorphic.PresentedUnramifiedConstruction
import Langlands.TraceFormula.CyclicScalarSphericalInsertion

/-! # Spherical spectra of the upper components at a specified place -/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Unramified
open Langlands.Correspondence
open scoped CategoryTheory.MonObj Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

open WeilGeneralLinearCuspidalTransport

universe u uW
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ) (p : Langlands.Global.FinitePlace K)

omit [FiniteDimensional K L] in
/-- The unit of the spherical Hecke algebra acts through the characteristic function of the
integral subgroup in the actual upper completion coordinates. -/
theorem finiteTowerSphericalTest_one (q : FinitePlacesAbove L p) :
    finiteTowerSphericalTest q r 1 = TestFunction.characteristic
      (FiniteAdelicGL.localIntegral L (r + 1) q.1).isClopen
      (FiniteAdelicGL.isCompact_localIntegral L (r + 1) q.1) := by
  ext g
  rw [finiteTowerSphericalTest_apply, ← weilSpectralTowerCorner_apply K L r p q 1 g, map_one]
  change HeckeAlgebra.normalizedIndicator (finiteIntegralHaar L (r + 1) q.1)
    (FiniteAdelicGL.localIntegral L (r + 1) q.1) (FiniteAdelicGL.isCompact_localIntegral L (r + 1) q.1)
    g = _
  have hmass : finiteIntegralHaar L (r + 1) q.1
      (FiniteAdelicGL.localIntegral L (r + 1) q.1 : Set (FiniteLocalGL L (r + 1) q.1)) = 1 :=
    finiteIntegralHaar_self L (r + 1) q.1
  rw [HeckeAlgebra.normalizedIndicator_apply, TestFunction.characteristic_apply, measureReal_def, hmass]
  simp

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "zE" => weilGeneralLinearScalarMap K L r
set_option hygiene false in
local notation "hGE" => cyclicWeilGroup_isConnectedReductive K L r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of K))

private local instance : (characterRestrict zE).range.FiniteIndex := weilScalarCharacter_finiteIndex K L r
private local instance : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem upperSphericalWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hcE" => upperSphericalWeilCentral K L r
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

private local instance factorLC (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) : LocallyCompactSpace (FiniteLocalGL F n w) := by
  let := FiniteCompletion.valuativeRel w
  let := FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion F) n
private local instance factorTD (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) : TotallyDisconnectedSpace (FiniteLocalGL F n w) := by
  let := FiniteCompletion.valuativeRel w
  let := FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion F) n
private local instance factorT2 (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) : T2Space (FiniteLocalGL F n w) := by
  let := FiniteCompletion.valuativeRel w
  let := FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_t2Space (w.adicCompletion F) n

private local instance weilT2 : T2Space (PlaceGroupPoints K W (.inr p)) :=
  (weilSpectralProductCoordinates K L r p).toHomeomorph.symm.t2Space
private local instance weilLC : LocallyCompactSpace (PlaceGroupPoints K W (.inr p)) :=
  (weilSpectralProductCoordinates K L r p).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
private local instance weilTD : TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr p)) :=
  (weilSpectralProductCoordinates K L r p).toHomeomorph.symm.totallyDisconnectedSpace
private local instance weilHaar : (weilSpectralFiniteHaar K L (r + 1) p).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L (r + 1) p

private local instance (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) _
private local instance (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin n) _

variable (σ : L ≃ₐ[K] L)
  (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear (r + 1) a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ) (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  [CompactSpace (AdeleQuotient L)]

private local instance : (characterRestrict (GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1))
    (CommRingCat.of K))).range.FiniteIndex := scalarCharacter_finiteIndex K r
private local instance : (Measure.haar : Measure (normOneSubgroup K (cyclicBaseGroup K (r + 1)))).IsMulRightInvariant :=
  let hG := isConnectedReductive_generalLinear K (Fin (r + 1))
  normOneHaarRightInvariant K (cyclicBaseGroup K (r + 1)) hG.smooth hG.connectedSpace

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance {F : Type u} [Field F] [NumberField F] {n : ℕ}
    {v : Langlands.Global.FinitePlace F} (R : LocalRealization F n v) : AddCommGroup R.Space :=
  Submodule.addCommGroup _

variable (Q : {Q : D.twisted // D.perm Q = Q}) (R : CuspidalOperatorRealization L r)
  (P : CuspidalSpectralPresentation.{u,uW} R)

/-- A nonzero upper twisted spherical character at `p` gives the Satake parameters of
actual spherical components at every place above `p`. -/
def CyclicScalarUpperSphericalAtPlaceStatement : Prop :=
  ∀ (Φ : R.Space →ₗ[ℂ] SE),
    (∀ f, IsWeilFormClass K L r Z zE (Φ f).val (R.realization.toContinuous f)) →
    LinearMap.range Φ ≤ Q.1.val →
    (∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsIrreducible) →
    (∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsAdmissible) →
    ∀ χ : ∀ q : FinitePlacesAbove L p, SphericalHeckeAlgebra (towerPadicField p q.1) r →ₐ[ℂ] ℂ,
      IsUpperTwistedSphericalCharacter K L r σ mF mL D C Q p χ →
      ∀ q : FinitePlacesAbove L p, ∃ s : Eigenvalues (r + 1),
        (P.localComponent q.1).HasSphericalHeckeSpectrum s ∧
          IsSatakeCharacter (towerPadicField p q.1) r s (χ q)

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
set_option maxHeartbeats 12000000 in
theorem cyclicScalarUpperSphericalAtPlace :
    CyclicScalarUpperSphericalAtPlaceStatement K L r p σ mF mL D C Q R P := by
  classical
  intro Φ hΦ hRange hI hA χ hχ
  let : IsAffine (W).X.left := by
    let : IsAffineHom (W).X.hom := (hGE).isAffineHom
    exact isAffine_of_isAffineHom (W).X.hom
  let : LocallyOfFiniteType (W).X.hom := by
    let : Smooth (W).X.hom := (hGE).smooth
    infer_instance
  let : (characterRestrict zE).range.FiniteIndex := weilScalarCharacter_finiteIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace
  let : ∀ v : Langlands.Global.FinitePlace K, TotallyDisconnectedSpace
      (PlaceGroupPoints K W (.inr v)) := fun v =>
    (weilSpectralProductCoordinates K L r v).toHomeomorph.symm.totallyDisconnectedSpace
  let : ∀ v : Langlands.Global.FinitePlace K, LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
    fun v => (weilSpectralProductCoordinates K L r v).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : ∀ v : Langlands.Global.FinitePlace K, T2Space (PlaceGroupPoints K W (.inr v)) :=
    fun v => (weilSpectralProductCoordinates K L r v).toHomeomorph.symm.t2Space
  let : ∀ v : Langlands.Global.FinitePlace K, (weilSpectralFiniteHaar K L (r + 1) v).IsHaarMeasure :=
    fun v => weilSpectralFiniteHaar_isHaar K L (r + 1) v
  let : ∀ i : D.twisted, CompleteSpace i.val := D.twisted_complete
  let π := fun q : FinitePlacesAbove L p => (P.localComponent q.1).representation
  obtain ⟨e⟩ := cyclicScalarUpperExternalEquiv K L r σ mF mL D C Q R P p Φ hΦ hRange hI hA
  have hord := cyclicScalarUpperTwistedCharacterOrdinary K L r σ mF mL D C Q p χ hχ
  have hone := (distribution_weilSpectralSphericalTest_of_external K L r p π hA
    ((C.upper Q).ρ p) ((C.upper Q).admissible p) e (fun _ => 1)).symm.trans (hord (fun _ => 1))
  simp only [map_one, Finset.prod_const_one] at hone
  have hfix (q : FinitePlacesAbove L p) : (P.localComponent q.1).SphericalVectors ≠ ⊥ := by
    change fixedVectors (π q) (sphericalSubgroup (CompletionPadic.padicField q.1) r) ≠ ⊥
    rw [← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup L q.1 r]
    intro hz
    have ht : Character.distribution (finiteIntegralHaar L (r + 1) q.1) (π q) (hA q)
        (finiteTowerSphericalTest q r 1) = 0 := by
      rw [finiteTowerSphericalTest_one K L r p q, distribution_characteristic_of_mass_one
        _ _ _ _ _ (finiteIntegralHaar_self L (r + 1) q.1), hz, finrank_bot, Nat.cast_zero]
    exact zero_ne_one ((Finset.prod_eq_zero (Finset.mem_univ q) ht).symm.trans hone)
  choose a ha using fun q : FinitePlacesAbove L p =>
    (P.localComponent q.1).exists_sphericalHeckeSpectrum (hI q) (hA q) (hfix q)
  choose χ' hs _ hsc using fun q : FinitePlacesAbove L p =>
    localTowerSphericalCharacter p q.1 (P.localComponent q.1) (hI q) (hA q) (a q) (ha q)
      False False.elim
  have hEq := eq_of_external_hasSphericalScalar K L r p π hA ((C.upper Q).ρ p)
    ((C.upper Q).admissible p) e χ' hsc χ hord
  intro q
  exact ⟨a q, ha q, hEq.symm ▸ hs q⟩

end Langlands.TraceFormula
