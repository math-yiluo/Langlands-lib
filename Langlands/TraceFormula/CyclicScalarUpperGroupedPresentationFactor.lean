import Langlands.TraceFormula.CyclicScalarPresentationFactors
import Langlands.TraceFormula.WeilCuspidalGroupedFactorIdentification

/-! # The grouped trace factor of a fixed Weil summand at an arbitrary finite place -/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uV
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance groupedFactorBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance groupedFactorBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance groupedFactorMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance groupedFactorMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "zF" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
set_option hygiene false in
local notation "zE" => weilGeneralLinearScalarMap K L r
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "hGF" => isConnectedReductive_generalLinear K (Fin (r + 1))
set_option hygiene false in
local notation "hGE" => cyclicWeilGroup_isConnectedReductive K L r

private local instance groupedFactorBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance groupedFactorWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance groupedFactorWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance groupedFactorWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance groupedFactorBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance groupedFactorWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem groupedFactorWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => groupedFactorWeilCentral K L r
set_option hygiene false in
local notation "SF" => fullAEL2CuspidalSubmodule K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE
set_option hygiene false in
local notation "πE" => fullAEL2CuspidalBoundedRightAction K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

variable (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "α" => unitGaloisAut K L G σ
set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K
set_option hygiene false in
local notation "Fv[" v "]" => (v : Vf).adicCompletion K
set_option hygiene false in
local notation "Ev[" v "]" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in
local notation "μF" => baseSpectralFiniteHaar K n
set_option hygiene false in
local notation "μE" => weilSpectralFiniteHaar K L n
set_option hygiene false in
local notation "dE" => cyclicWeilInfiniteHomeomorph K L r
set_option hygiene false in
local notation "θ" => fun v : Vf => placeAut K α (.inr v)

private local instance groupedFactorMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance groupedFactorMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance groupedFactorBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance groupedFactorBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance groupedFactorUpperAlgebra (v : Vf) : Algebra Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance groupedFactorUpperModuleTopology (v : Vf) : IsModuleTopology Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance groupedFactorUpperModuleFinite (v : Vf) : Module.Finite Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance groupedFactorUpperMatrixT2 (v : Vf) : T2Space (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_t2Space_of_finite Fv[v] Ev[v] n
private local instance groupedFactorUpperMatrixLC (v : Vf) : LocallyCompactSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n
private local instance groupedFactorUpperMatrixTD (v : Vf) : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n

private local instance groupedFactorWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
  (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (groupedFactorUpperMatrixLC K L r v)

private local instance groupedFactorWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev[v] :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := groupedFactorUpperMatrixTD K L r v
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance groupedFactorBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance groupedFactorWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "m∞E" => infiniteAdelicProductHaar L n mL
set_option hygiene false in
local notation "μ∞E" => (m∞E).map (dE).symm
set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance groupedFactorBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance groupedFactorWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance groupedFactorRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance groupedFactorContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance groupedFactorSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance groupedFactorFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance groupedFactorRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance groupedFactorLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)

section Upper

variable [CompactSpace (AdeleQuotient L)] (Q : Fixed) (R : CuspidalOperatorRealization L r)
  (P : CuspidalSpectralPresentation.{u, uV} R) (Φ : R.Space →ₗ[ℂ] SE) (v : Vf)

set_option hygiene false in
local notation "Ev" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in
local notation "Mv" => GeneralLinear n Ev
set_option hygiene false in
local notation "αv" => localGalois K L σ (.inr v)
set_option hygiene false in
local notation "τv" => tensorPullbackRepresentation n (finiteWeilCoefficient K L v)
  (fun w : FinitePlacesAbove L v => (P.localComponent w.1).representation)
set_option hygiene false in
local notation "fρ" => (C.upper Q).ρ v

/-- At any finite place of the base field, the twisted factor on a fixed Weil
summand containing the form classes of a presented cuspidal realization supplies
a matrix intertwiner on the tensor product of the presented components at the
places above. Their twisted traces agree for every test, with the prescribed
finite Haar measures. -/
def CyclicScalarUpperGroupedPresentationFactorStatement : Prop :=
  (∀ f : R.Space, IsWeilFormClass K L r Z zE (Φ f).val (R.realization.toContinuous f)) →
  LinearMap.range Φ ≤ Q.1.val →
  (∀ w : FinitePlacesAbove L v, (P.localComponent w.1).IsIrreducible) →
  (∀ w : FinitePlacesAbove L v, (P.localComponent w.1).IsAdmissible) →
  ∃ (hτ : IsAdmissible (τv)) (B : SigmaIntertwiner (αv) n (τv)),
    ∀ φ : SchwartzBruhat Mv,
      twistedDistribution (μE v) fρ ((C.upper Q).admissible v) ((C.twist Q).A v).toLinearMap
        (weilSpectralFiniteTest K L r v φ) =
      twistedDistribution (finiteWeilProductHaar K L n v) (τv) hτ B.toLinearMap φ

set_option maxHeartbeats 45000000 in
/-- The tensor product of the presented components above `v` occurs in the summand, so
local uniqueness identifies it with the selected local factor, and the change of
coordinates to the matrix group transports the twist factor and the twisted trace. -/
theorem cyclicScalarUpperGroupedPresentationFactor :
    CyclicScalarUpperGroupedPresentationFactorStatement K L r σ mF mL D C Q R P Φ v := by
  intro hΦ hQ hρI hρA
  let : IsAffine (W).X.left := groupedFactorWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := groupedFactorWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := groupedFactorWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    groupedFactorWeilUnimodular K L r
  let : ∀ v : Vf, LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
    groupedFactorWeilLC K L r
  let : ∀ v : Vf, TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) :=
    groupedFactorWeilTD K L r
  let : ∀ p : Vf, (μE p).IsHaarMeasure := groupedFactorWeilFiniteHaar K L r
  let : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  let d : PlaceGroupPoints K W (.inr v) ≃ₜ* Mv := localPointsHomeomorph K L n (.inr v)
  let m := finiteWeilProductHaar K L n v
  let : m.IsHaarMeasure := finiteWeilProductHaar_isHaar K L n v
  have hτ : IsAdmissible (τv) ∧ (τv).IsIrreducible := by
    let : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
      LocalBaseChangeAlgebra.topologicalSpace K L (.inr v)
    have : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) :=
      LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
    exact weilLocalTensor_admissible_irreducible v n
      (fun w : FinitePlacesAbove L v => (P.localComponent w.1).representation) hρA hρI
  have hClosed : IsClosed (Q.1.val : Set SE) := (D.twisted_irreducible Q.1.val Q.1.2).2.1
  have hCl : (LinearMap.range Φ).topologicalClosure ≤ Q.1.val :=
    Submodule.topologicalClosure_minimal _ hQ hClosed
  have hIso : ∀ (V' : Type u) [AddCommGroup V'] [Module ℂ V']
      (ρ' : Representation ℂ (PlaceGroupPoints K W (.inr v)) V'),
      IsSmooth ρ' → ρ'.IsIrreducible →
      ∀ j : V' →ₗ[ℂ] SE, j ≠ 0 → LinearMap.range j ≤ (LinearMap.range Φ).topologicalClosure →
        (∀ y x, j (ρ' y x) = πE (ofPlace K W (.inr v) y) (j x)) →
        ∃ E : V' ≃ₗ[ℂ] (C.upper Q).V v, ∀ y x, E (ρ' y x) = fρ y (E x) := by
    intro V' _ _ ρ' hS hI j hj hjP hjCov
    obtain ⟨E⟩ := (C.upper Q).localUniqueness v V' ρ' hS hI j hj (hjP.trans hCl) hjCov
    exact ⟨E.toLinearEquiv, fun y x => E.toIntertwiningMap.isIntertwining _ _ y x⟩
  have h₀ := weilCuspidalGroupedFactorEquiv.{u, uV, u} K L r v parabolicDynamic hGE Z zE hiE
    PUnit zIso hcE
  have h₁ := h₀ R Φ hΦ
  have h₂ := h₁ _ rfl P hρA hρI
  have hEq₀ := h₂ _ fρ hIso
  have hEq : Nonempty (Representation.Equiv ((τv).comp d.toMonoidHom) fρ) := by
    rw [show (τv) = _ from tensorPullbackRepresentation_eq_external K L r v _]
    exact hEq₀
  have hd (x : PlaceGroupPoints K W (.inr v)) : d (θ v x) = entrywiseAut (αv) n (d x) :=
    localPointsEquiv_twist K L σ n (.inr v) x
  obtain ⟨B, hB⟩ := localFactorTwistedTraceCoordinates d m fρ ((C.upper Q).admissible v)
    (τv) hτ.1 hEq (θ v).toMulEquiv (entrywiseAut (αv) n) hd ((C.twist Q).A v)
  exact ⟨hτ.1, B, hB⟩

end Upper

end Langlands.TraceFormula
