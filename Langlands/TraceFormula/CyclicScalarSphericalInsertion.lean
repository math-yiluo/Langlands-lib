import Langlands.TraceFormula.CyclicScalarFactoredSpectra
import Langlands.TraceFormula.CyclicMatchedFiniteSphericalVariation
import Langlands.TraceFormula.PaddedSphericalTraceWeights
import Langlands.BaseChange.TwistedCharacter.LinearIndependence

/-! # Spherical insertion in the factored cyclic trace comparison

The local twisted trace of the indicator of a compact open subgroup of mass one is the
dimension of the fixed vectors when the twisting operator fixes them. Inserting spherical
tests at places outside the level of a family of matched finite tests multiplies the
factored weights of the trace comparison by the spherical eigenvalues.
-/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke Langlands.Unramified
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj BigOperators

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uG uV

section UnitTrace

variable {Gp : Type uG} [Group Gp] [TopologicalSpace Gp] [IsTopologicalGroup Gp]
  [T2Space Gp] [LocallyCompactSpace Gp] [TotallyDisconnectedSpace Gp]
  [MeasurableSpace Gp] [BorelSpace Gp] (ν : Measure Gp) [ν.IsHaarMeasure]
  (U : OpenSubgroup Gp) (hU : IsCompact (U : Set Gp))
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gp V) (hρ : IsAdmissible ρ)

/-- For a compact open subgroup `U` of mass one and an operator fixing every `U`-fixed
vector, the twisted trace of the indicator of `U` is the dimension of the `U`-fixed
vectors. -/
theorem twistedDistribution_characteristic_of_fixes (hν : ν (U : Set Gp) = 1)
    (A : Module.End ℂ V) (hA : ∀ x ∈ fixedVectors ρ U.toSubgroup, A x = x) :
    twistedDistribution ν ρ hρ A (TestFunction.characteristic U.isClopen hU) =
      Module.finrank ℂ (fixedVectors ρ U.toSubgroup) := by
  have : FiniteDimensional ℂ (fixedVectors ρ U.toSubgroup) := hρ.2 U
  have hTK : ∀ x ∈ fixedVectors ρ U.toSubgroup, A x ∈ fixedVectors ρ U.toSubgroup :=
    fun x hx => (hA x hx).symm ▸ hx
  have hreal : ν.real (U : Set Gp) = 1 := by
    rw [Measure.real, hν, ENNReal.toReal_one]
  have htest : HeckeAlgebra.toTestFunction ν (HeckeAlgebra.Corner.toHeckeAlgebra ν U hU 1) =
      TestFunction.characteristic U.isClopen hU := by
    apply Langlands.Hecke.TestFunction.ext
    intro x
    change HeckeAlgebra.normalizedIndicator ν U hU x = _
    rw [HeckeAlgebra.normalizedIndicator_apply, hreal, TestFunction.characteristic_apply]
    simp
  have hres : A.restrict hTK = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (hA x.1 x.2)
  rw [← htest, twistedDistribution_corner_of_preserves_fixedVectors ν ρ hρ A U hU hTK 1, map_one,
    hres, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.trace_id]

/-- For a compact open subgroup `U` of mass one, the trace of the indicator of `U` is the
dimension of the `U`-fixed vectors. -/
theorem distribution_characteristic_of_mass_one (hν : ν (U : Set Gp) = 1) :
    Character.distribution ν ρ hρ (TestFunction.characteristic U.isClopen hU) =
      Module.finrank ℂ (fixedVectors ρ U.toSubgroup) := by
  rw [← twistedDistribution_one]
  exact twistedDistribution_characteristic_of_fixes ν U hU ρ hρ hν 1 fun _ _ => rfl

end UnitTrace

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance sphericalInsertionBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance sphericalInsertionBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance sphericalInsertionMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance sphericalInsertionMatrixBorel {R : Type*} [CommRing R]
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

private local instance sphericalInsertionBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance sphericalInsertionWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance sphericalInsertionWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance sphericalInsertionWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance sphericalInsertionBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance sphericalInsertionWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem sphericalInsertionWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => sphericalInsertionWeilCentral K L r

variable (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K
set_option hygiene false in
local notation "UF" => baseSpectralIntegralSubgroup K n
set_option hygiene false in
local notation "UE" => weilSpectralIntegralSubgroup K L n
set_option hygiene false in
local notation "μF" => baseSpectralFiniteHaar K n
set_option hygiene false in
local notation "μE" => weilSpectralFiniteHaar K L n
set_option hygiene false in
local notation "dF" => GeneralLinearGroupPoints.infiniteHomeomorph K n
set_option hygiene false in
local notation "dE" => cyclicWeilInfiniteHomeomorph K L r

private local instance sphericalInsertionMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance sphericalInsertionMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance sphericalInsertionBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance sphericalInsertionBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance sphericalInsertionWeilLC (v : Vf) :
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

private local instance sphericalInsertionWeilTD (v : Vf) :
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

private local instance sphericalInsertionBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance sphericalInsertionWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "m∞F" => infiniteAdelicProductHaar K n mF
set_option hygiene false in
local notation "m∞E" => infiniteAdelicProductHaar L n mL
set_option hygiene false in
local notation "μ∞F" => (m∞F).map (dF).symm
set_option hygiene false in
local notation "μ∞E" => (m∞E).map (dE).symm
set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance sphericalInsertionBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance sphericalInsertionWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

section Insertion

attribute [local instance] Classical.decEq

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  (l : ℕ) (A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL)
  (hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
  (hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))))

set_option hygiene false in
local notation "bF" => archimedeanConvolutionValue K n mF A.lower
set_option hygiene false in
local notation "bE" => archimedeanConvolutionValue L n mL A.upper

variable (hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F)
  (hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E)
  (H : CyclicLocalHaarData K L n)

/-- The ordinary weight of a lower summand for matched finite tests `P` at the level `t`:
the summand scale times the trace of its archimedean operator times the product of its
local traces at the padded level, as in `CyclicScalarFactoredSpectralComparisonStatement`. -/
def cyclicScalarLowerWeight (t : Finset Vf) (P : CyclicMatchedFiniteTests K L r σ l H t)
    (Q : D.ordinary) : ℂ :=
  let f₀ := fun p : t => baseSpectralFiniteTest K n p.1 (P.lower p)
  let R := C.lower Q
  let B := integratedIsometricAction μ∞F R.σ R.archNorm R.archMeas _ hbF
  let u := t ∪ R.exceptional
  let f : ∀ p : u, SchwartzBruhat (PlaceGroupPoints K G (.inr p.1)) :=
    padRestrictedFiniteTests K UF hUF f₀
  (R.scale : ℂ) * operatorTrace (E := R.H) B *
    ∏ p : u, Character.distribution (μF p.1) (R.ρ p.1) (R.admissible p.1) (f p)

/-- The twisted weight of a fixed upper summand for matched finite tests `P` at the level
`t`: the summand scale times the trace of its archimedean operator composed with the
archimedean intertwiner times the product of its local twisted traces at the padded level,
as in `CyclicScalarFactoredSpectralComparisonStatement`. -/
def cyclicScalarUpperWeight (t : Finset Vf) (P : CyclicMatchedFiniteTests K L r σ l H t)
    (Q : Fixed) : ℂ :=
  let φ₀ := fun p : t =>
    weilSpectralFiniteTest K L r p.1 (finiteWeilLocalTensorTest K L n t P.upper p)
  let R := C.upper Q
  let T := C.twist Q
  let B := integratedIsometricAction μ∞E R.σ R.archNorm R.archMeas _ hbE
  let u := t ∪ T.exceptional
  let φ : ∀ p : u, SchwartzBruhat (PlaceGroupPoints K W (.inr p.1)) :=
    padRestrictedFiniteTests K UE hUE φ₀
  T.scale * operatorTrace (E := R.H) (B ∘L T.AInf) *
    ∏ p : u, twistedDistribution (μE p.1) (R.ρ p.1) (R.admissible p.1) (T.A p.1).toLinearMap (φ p)

variable (s : Finset Vf)

set_option hygiene false in
local notation "Tail" => {p : Vf // p ∉ s}

/-- The lower summands whose local trace of the integral unit is nonzero at every finite
place outside `s`. -/
def cyclicScalarLowerUnitSupport : Set D.ordinary :=
  {Q | ∀ p : Vf, p ∉ s →
    Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
      (TestFunction.characteristic (UF p).isClopen (hUF p)) ≠ 0}

/-- The fixed upper summands whose local twisted trace of the integral unit is nonzero at
every finite place outside `s`. -/
def cyclicScalarUpperUnitSupport : Set Fixed :=
  {Q | ∀ p : Vf, p ∉ s →
    twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
      ((C.twist Q).A p).toLinearMap (TestFunction.characteristic (UE p).isClopen (hUE p)) ≠ 0}

variable (c : ℝ)

/-- Spherical insertion: once the factored comparison holds at every level containing `s`
with one coefficient `c`, for a family `P` of matched finite tests at `s` and spherical
functions `h` at finitely many places outside `s`, the weights of `P` multiplied by the
spherical eigenvalues of the summands still have sums related by `c`. -/
def CyclicScalarSphericalInsertionStatement : Prop :=
  FundamentalLemmaStatement.{u, u} → IsCyclicAlgebra σ l →
  CyclicFiniteHaarNormalization K L r H →
  (∀ t : Finset Vf, s ⊆ t → ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
    ∃ X Y : ℂ, HasSum (cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P) X ∧
      HasSum (cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t P) Y ∧
      Y = (c : ℂ) * X) →
  ∀ (b : (p : Tail) → (q : FinitePlacesAbove L p.1) →
      SphericalHeckeAlgebra (towerPadicField p.1 q.1) r →ₐ[ℂ]
        SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
    (∀ (p : Tail) (q : FinitePlacesAbove L p.1), q.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1) (towerPadicField p.1 q.1)
        (q.1.asIdeal.inertiaDeg (𝓞 K)) r (b p q)) →
  ∀ (χU : cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s → (p : Tail) →
      (q : FinitePlacesAbove L p.1) → SphericalHeckeAlgebra (towerPadicField p.1 q.1) r →ₐ[ℂ] ℂ)
    (χF : cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s → (p : Tail) →
      SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ),
    (∀ i (p : Tail)
        (h : ∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (towerPadicField p.1 q.1) r),
      twistedDistribution (μE p.1) ((C.upper i.1).ρ p.1) ((C.upper i.1).admissible p.1)
          ((C.twist i.1).A p.1).toLinearMap
          (weilSpectralFiniteTest K L r p.1
            (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
              (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) =
        twistedDistribution (μE p.1) ((C.upper i.1).ρ p.1) ((C.upper i.1).admissible p.1)
            ((C.twist i.1).A p.1).toLinearMap
            (TestFunction.characteristic (UE p.1).isClopen (hUE p.1)) *
          ∏ q, χU i p q (h q)) →
    (∀ (Q : Fixed) (p : Tail),
      twistedDistribution (μE p.1) ((C.upper Q).ρ p.1) ((C.upper Q).admissible p.1)
          ((C.twist Q).A p.1).toLinearMap
          (TestFunction.characteristic (UE p.1).isClopen (hUE p.1)) = 0 →
      ∀ h : ∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (towerPadicField p.1 q.1) r,
        twistedDistribution (μE p.1) ((C.upper Q).ρ p.1) ((C.upper Q).admissible p.1)
          ((C.twist Q).A p.1).toLinearMap
          (weilSpectralFiniteTest K L r p.1
            (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
              (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) = 0) →
    (∀ j (p : Tail) (x : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
      Character.distribution (μF p.1) ((C.lower j.1).ρ p.1) ((C.lower j.1).admissible p.1)
          (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r x)) =
        Character.distribution (μF p.1) ((C.lower j.1).ρ p.1) ((C.lower j.1).admissible p.1)
            (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) * χF j p x) →
    (∀ (Q : D.ordinary) (p : Tail),
      Character.distribution (μF p.1) ((C.lower Q).ρ p.1) ((C.lower Q).admissible p.1)
          (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) = 0 →
      ∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r,
        Character.distribution (μF p.1) ((C.lower Q).ρ p.1) ((C.lower Q).admissible p.1)
          (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r x)) = 0) →
  ∀ (P : CyclicMatchedFiniteTests K L r σ l H s) (S : Finset Tail)
    (h : (p : Tail) → (q : FinitePlacesAbove L p.1) →
      SphericalHeckeAlgebra (towerPadicField p.1 q.1) r),
    ∃ X Y : ℂ,
      HasSum (fun i : cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s =>
        cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s P i.1 *
          ∏ p ∈ S, ∏ q, χU i p q (h p q)) Y ∧
      HasSum (fun j : cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s =>
        cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s P j.1 *
          ∏ p ∈ S, ∏ q, χF j p (b p q (h p q))) X ∧
      Y = (c : ℂ) * X

set_option hygiene false in
local notation "emb" => (⟨Subtype.val, Subtype.val_injective⟩ : Tail ↪ Vf)
set_option hygiene false in
local notation "UHA[" p "," q "]" => SphericalHeckeAlgebra (towerPadicField (p).1 (q).1) r
set_option hygiene false in
local notation "unitE" => fun p : Vf => TestFunction.characteristic (UE p).isClopen (hUE p)
set_option hygiene false in
local notation "fixedE[" P "]" => fun p : Vf => if hp : p ∈ s then
  weilSpectralFiniteTest K L r p (finiteWeilLocalTensorTest K L n s (P).upper ⟨p, hp⟩)
  else TestFunction.characteristic (UE p).isClopen (hUE p)
set_option hygiene false in
local notation "sphE" => fun (p : Tail) (h : ∀ q : FinitePlacesAbove L p.1, UHA[p, q]) =>
  weilSpectralFiniteTest K L r p.1
    (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
      (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))
set_option hygiene false in
local notation "DE[" Q "]" => fun (p : Vf) (φ : SchwartzBruhat (PlaceGroupPoints K W (.inr p))) =>
  twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
    ((C.twist Q).A p).toLinearMap φ
set_option hygiene false in
local notation "cE[" Q "]" => (C.twist Q).scale * operatorTrace (E := (C.upper Q).H)
  (integratedIsometricAction μ∞E (C.upper Q).σ (C.upper Q).archNorm (C.upper Q).archMeas _ hbE ∘L
    (C.twist Q).AInf)
set_option hygiene false in
local notation "unitF" => fun p : Vf => TestFunction.characteristic (UF p).isClopen (hUF p)
set_option hygiene false in
local notation "fixedF[" P "]" => fun p : Vf => if hp : p ∈ s then
  baseSpectralFiniteTest K n p ((P).lower ⟨p, hp⟩)
  else TestFunction.characteristic (UF p).isClopen (hUF p)
set_option hygiene false in
local notation "HCM[" p "]" => ({ toMonoid := inferInstance, mul_comm := sphericalHeckeAlgebra_mul_comm (CompletionPadic.padicField (p).1) r } : CommMonoid (SphericalHeckeAlgebra (CompletionPadic.padicField (p).1) r))
set_option hygiene false in
local notation "sphF[" b "]" => fun (p : Tail) (h : ∀ q : FinitePlacesAbove L p.1, UHA[p, q]) =>
  baseSpectralFiniteTest K n p.1
    (letI : CommMonoid (SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r) := HCM[p]
     finiteSphericalTest p.1 r (∏ q, (b) p q (h q)))
set_option hygiene false in
local notation "DF[" Q "]" => fun (p : Vf) (f : SchwartzBruhat (PlaceGroupPoints K G (.inr p))) =>
  Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p) f
set_option hygiene false in
local notation "cF[" Q "]" => ((C.lower Q).scale : ℂ) * operatorTrace (E := (C.lower Q).H)
  (integratedIsometricAction μ∞F (C.lower Q).σ (C.lower Q).archNorm (C.lower Q).archMeas _ hbF)

omit [NumberField K] in
private theorem union_eq_of_mem (t e : Finset Vf) (S : Finset Tail)
    (hmem : ∀ p, p ∈ t ↔ p ∈ s ∨ ∃ hp : p ∉ s, (⟨p, hp⟩ : Tail) ∈ S) :
    t ∪ e = s ∪ e ∪ S.map emb := by
  ext p
  rw [Finset.mem_union, hmem, Finset.mem_union, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ((hp | ⟨hp, ha⟩) | he)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr ⟨⟨p, hp⟩, ha, rfl⟩
    · exact Or.inl (Or.inr he)
  · rintro ((hp | he) | ⟨a, ha, rfl⟩)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr he
    · exact Or.inl (Or.inr ⟨a.2, ha⟩)

/-- The twisted weight at a level `t` whose tests agree with `P` on `s` and are spherical
on the rest of `t` is the padded product of the insertion. -/
private theorem upperWeight_eq_padded (t : Finset Vf) (Q : CyclicMatchedFiniteTests K L r σ l H t)
    (P : CyclicMatchedFiniteTests K L r σ l H s) (S : Finset Tail)
    (hmem : ∀ p, p ∈ t ↔ p ∈ s ∨ ∃ hp : p ∉ s, (⟨p, hp⟩ : Tail) ∈ S)
    (h : ∀ p : Tail, ∀ q : FinitePlacesAbove L p.1, UHA[p, q])
    (hold : ∀ (p : Vf) (hp : p ∈ s) (hpt : p ∈ t) (q : FinitePlacesAbove L p),
      Q.upper (finitePreimagePlace K L t ⟨p, hpt⟩ q) = P.upper (finitePreimagePlace K L s ⟨p, hp⟩ q))
    (hnew : ∀ (p : Tail) (hpt : p.1 ∈ t) (q : FinitePlacesAbove L p.1),
      Q.upper (finitePreimagePlace K L t ⟨p.1, hpt⟩ q) = finiteTowerSphericalTest q r (h p q))
    (M : Fixed) :
    cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t Q M =
      cE[M] * ∏ p ∈ s ∪ (C.twist M).exceptional ∪ S.map emb,
        DE[M] p (paddedSphericalTests s (fixedE[P]) unitE sphE S h p) := by
  have hpt (p : ↥(t ∪ (C.twist M).exceptional)) :
      padRestrictedFiniteTests K UE hUE
          (fun p : t => weilSpectralFiniteTest K L r p.1 (finiteWeilLocalTensorTest K L n t Q.upper p)) p =
        paddedSphericalTests s (fixedE[P]) unitE sphE S h p.1 := by
    by_cases hps : p.1 ∈ s
    · have ht : p.1 ∈ t := (hmem p.1).2 (Or.inl hps)
      have hq : (fun q => Q.upper (finitePreimagePlace K L t ⟨p.1, ht⟩ q)) =
          fun q => P.upper (finitePreimagePlace K L s ⟨p.1, hps⟩ q) := funext (hold p.1 hps ht)
      simp only [padRestrictedFiniteTests, paddedSphericalTests, dite_eq_left ht, dite_eq_left hps]
      exact congrArg (fun f => weilSpectralFiniteTest K L r p.1
        (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
          (SchwartzBruhat.piTensor f))) hq
    · by_cases ht : p.1 ∈ t
      · have hS : (⟨p.1, hps⟩ : Tail) ∈ S := by
          rcases (hmem p.1).1 ht with h' | ⟨_, h'⟩
          · exact absurd h' hps
          · exact h'
        have hq : (fun q => Q.upper (finitePreimagePlace K L t ⟨p.1, ht⟩ q)) =
            fun q => finiteTowerSphericalTest q r (h ⟨p.1, hps⟩ q) := funext (hnew ⟨p.1, hps⟩ ht)
        simp only [padRestrictedFiniteTests, paddedSphericalTests, dite_eq_left ht, dite_eq_right hps,
          ite_eq_left hS]
        exact congrArg (fun f => weilSpectralFiniteTest K L r p.1
          (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
            (SchwartzBruhat.piTensor f))) hq
      · have hS : (⟨p.1, hps⟩ : Tail) ∉ S := fun hS => ht ((hmem p.1).2 (Or.inr ⟨hps, hS⟩))
        simp only [padRestrictedFiniteTests, paddedSphericalTests, dite_eq_right ht, dite_eq_right hps,
          ite_eq_right hS]
  have hprod : (∏ p : ↥(t ∪ (C.twist M).exceptional), DE[M] p.1 (padRestrictedFiniteTests K UE hUE
        (fun p : t => weilSpectralFiniteTest K L r p.1 (finiteWeilLocalTensorTest K L n t Q.upper p)) p)) =
      ∏ p ∈ s ∪ (C.twist M).exceptional ∪ S.map emb,
        DE[M] p (paddedSphericalTests s (fixedE[P]) unitE sphE S h p) := by
    calc _ = ∏ p : ↥(t ∪ (C.twist M).exceptional),
          DE[M] p.1 (paddedSphericalTests s (fixedE[P]) unitE sphE S h p.1) :=
          Finset.prod_congr rfl fun p _ => congrArg (DE[M] p.1) (hpt p)
      _ = ∏ p ∈ t ∪ (C.twist M).exceptional,
          DE[M] p (paddedSphericalTests s (fixedE[P]) unitE sphE S h p) :=
          Finset.prod_coe_sort _ (fun p => DE[M] p (paddedSphericalTests s (fixedE[P]) unitE sphE S h p))
      _ = _ := congrArg (fun u => ∏ p ∈ u,
          DE[M] p (paddedSphericalTests s (fixedE[P]) unitE sphE S h p))
          (union_eq_of_mem K s t (C.twist M).exceptional S hmem)
  simp only [cyclicScalarUpperWeight]
  exact congrArg (fun x => cE[M] * x) hprod

/-- The ordinary weight at a level `t` whose tests agree with `P` on `s` and are spherical
on the rest of `t` is the padded product of the insertion. -/
private theorem lowerWeight_eq_padded (t : Finset Vf) (Q : CyclicMatchedFiniteTests K L r σ l H t)
    (P : CyclicMatchedFiniteTests K L r σ l H s) (S : Finset Tail)
    (hmem : ∀ p, p ∈ t ↔ p ∈ s ∨ ∃ hp : p ∉ s, (⟨p, hp⟩ : Tail) ∈ S)
    (b : (p : Tail) → (q : FinitePlacesAbove L p.1) →
      UHA[p, q] →ₐ[ℂ] SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r)
    (h : ∀ p : Tail, ∀ q : FinitePlacesAbove L p.1, UHA[p, q])
    (hold : ∀ (p : Vf) (hp : p ∈ s) (hpt : p ∈ t), Q.lower ⟨p, hpt⟩ = P.lower ⟨p, hp⟩)
    (hnew : ∀ (p : Tail) (hpt : p.1 ∈ t), Q.lower ⟨p.1, hpt⟩ =
      letI : CommMonoid (SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r) := HCM[p]
      finiteSphericalTest p.1 r (∏ q, b p q (h p q)))
    (M : D.ordinary) :
    cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t Q M =
      cF[M] * ∏ p ∈ s ∪ (C.lower M).exceptional ∪ S.map emb,
        DF[M] p (paddedSphericalTests s (fixedF[P]) unitF (sphF[b]) S h p) := by
  have hpt (p : ↥(t ∪ (C.lower M).exceptional)) :
      padRestrictedFiniteTests K UF hUF (fun p : t => baseSpectralFiniteTest K n p.1 (Q.lower p)) p =
        paddedSphericalTests s (fixedF[P]) unitF (sphF[b]) S h p.1 := by
    by_cases hps : p.1 ∈ s
    · have ht : p.1 ∈ t := (hmem p.1).2 (Or.inl hps)
      simp only [padRestrictedFiniteTests, paddedSphericalTests, dite_eq_left ht, dite_eq_left hps]
      exact congrArg (baseSpectralFiniteTest K n p.1) (hold p.1 hps ht)
    · by_cases ht : p.1 ∈ t
      · have hS : (⟨p.1, hps⟩ : Tail) ∈ S := by
          rcases (hmem p.1).1 ht with h' | ⟨_, h'⟩
          · exact absurd h' hps
          · exact h'
        simp only [padRestrictedFiniteTests, paddedSphericalTests, dite_eq_left ht, dite_eq_right hps,
          ite_eq_left hS]
        exact congrArg (baseSpectralFiniteTest K n p.1) (hnew ⟨p.1, hps⟩ ht)
      · have hS : (⟨p.1, hps⟩ : Tail) ∉ S := fun hS => ht ((hmem p.1).2 (Or.inr ⟨hps, hS⟩))
        simp only [padRestrictedFiniteTests, paddedSphericalTests, dite_eq_right ht, dite_eq_right hps,
          ite_eq_right hS]
  have hprod : (∏ p : ↥(t ∪ (C.lower M).exceptional), DF[M] p.1 (padRestrictedFiniteTests K UF hUF
        (fun p : t => baseSpectralFiniteTest K n p.1 (Q.lower p)) p)) =
      ∏ p ∈ s ∪ (C.lower M).exceptional ∪ S.map emb,
        DF[M] p (paddedSphericalTests s (fixedF[P]) unitF (sphF[b]) S h p) := by
    calc _ = ∏ p : ↥(t ∪ (C.lower M).exceptional),
          DF[M] p.1 (paddedSphericalTests s (fixedF[P]) unitF (sphF[b]) S h p.1) :=
          Finset.prod_congr rfl fun p _ => congrArg (DF[M] p.1) (hpt p)
      _ = ∏ p ∈ t ∪ (C.lower M).exceptional,
          DF[M] p (paddedSphericalTests s (fixedF[P]) unitF (sphF[b]) S h p) :=
          Finset.prod_coe_sort _ (fun p => DF[M] p (paddedSphericalTests s (fixedF[P]) unitF (sphF[b]) S h p))
      _ = _ := congrArg (fun u => ∏ p ∈ u,
          DF[M] p (paddedSphericalTests s (fixedF[P]) unitF (sphF[b]) S h p))
          (union_eq_of_mem K s t (C.lower M).exceptional S hmem)
  exact congrArg (fun x => cF[M] * x) hprod

private theorem algHom_prod_spherical (p : Vf)
    (χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ) {I : Type*} [Fintype I]
    (y : I → SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :
    letI : CommMonoid (SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :=
      { toMonoid := inferInstance,
        mul_comm := sphericalHeckeAlgebra_mul_comm (CompletionPadic.padicField p) r }
    χ (∏ i, y i) = ∏ i, χ (y i) := by
  let : CommMonoid (SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :=
    { toMonoid := inferInstance,
      mul_comm := sphericalHeckeAlgebra_mul_comm (CompletionPadic.padicField p) r }
  exact map_prod χ y Finset.univ

set_option maxHeartbeats 12800000 in
theorem cyclicScalarSphericalInsertion :
    CyclicScalarSphericalInsertionStatement K L r σ mF mL D C l A hUF hUE hbF hbE H s c := by
  intro hFL hσ hH hComp b hb χU χF hχU hU0 hχF hF0 P S h
  let t : Finset Vf := s ∪ S.map emb
  have hst : s ⊆ t := Finset.subset_union_left
  have hmem (p : Vf) : p ∈ t ↔ p ∈ s ∨ ∃ hp : p ∉ s, (⟨p, hp⟩ : Tail) ∈ S := by
    simp only [t, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (hp | ⟨a, ha, rfl⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨a.2, ha⟩
    · rintro (hp | ⟨hp, ha⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨⟨p, hp⟩, ha, rfl⟩
  have hmem₀ (p : Vf) : p ∈ s ↔ p ∈ s ∨ ∃ hp : p ∉ s, (⟨p, hp⟩ : Tail) ∈ (∅ : Finset Tail) := by
    simp
  have hvar := cyclicMatchedFiniteSphericalVariation K L r σ l H (s := s) (t := t) hFL hσ hH hst P
  obtain ⟨Q, -, -, -, hold, hnew⟩ := hvar (fun p q => b ⟨p.1.1, p.2⟩ q)
    (fun p q => hb ⟨p.1.1, p.2⟩ q) (fun p q => h ⟨p.1.1, p.2⟩ q)
  obtain ⟨X, Y, hX, hY, hXY⟩ := hComp t hst Q
  let : ∀ p : Tail, One (∀ q : FinitePlacesAbove L p.1, UHA[p, q]) := fun _ => ⟨fun _ => 1⟩
  -- upper side
  have hUpper (M : Fixed) := upperWeight_eq_padded K L r σ mF mL D C l A hUE hbE H s t Q P S hmem h
    (fun p hp _ q => (hold ⟨p, hp⟩).2 q) (fun p hpt q => (hnew ⟨⟨p.1, hpt⟩, p.2⟩).2 q) M
  have hUpper₀ (M : Fixed) := upperWeight_eq_padded K L r σ mF mL D C l A hUE hbE H s s P P ∅
    hmem₀ (fun _ _ => 1) (fun _ _ _ _ => rfl) (fun p hpt => absurd hpt p.2) M
  have houtE (M : Fixed) (p : Vf) (hp : p ∉ s ∪ (C.twist M).exceptional) :
      twistedDistribution (μE p) ((C.upper M).ρ p) ((C.upper M).admissible p)
        ((C.twist M).A p).toLinearMap (TestFunction.characteristic (UE p).isClopen (hUE p)) = 1 := by
    have hpT : p ∉ (C.twist M).exceptional := fun h' => hp (Finset.mem_union_right _ h')
    have hpR : p ∉ (C.upper M).exceptional := fun h' => hpT ((C.twist M).exceptional_mono h')
    obtain ⟨hm, hfin⟩ := (C.upper M).unitFixedLine p hpR
    rw [twistedDistribution_characteristic_of_fixes (μE p) (UE p) (hUE p) ((C.upper M).ρ p)
      ((C.upper M).admissible p) hm _ ((C.twist M).unitNormalized p hpT).2, hfin, Nat.cast_one]
  have hvalE (M : Fixed) (hZ : M ∈ cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s) :
      cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t Q M =
        cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s P M *
          ∏ p ∈ S, ∏ q, χU ⟨M, hZ⟩ p q (h p q) := by
    have hpad := paddedSphericalTraceWeights s (fixedE[P]) unitE sphE
      (fun p h' => ∏ q, χU ⟨M, hZ⟩ p q (h' q)) (C.twist M).exceptional (DE[M]) (cE[M])
      (fun S' h' => cE[M] * ∏ p ∈ s ∪ (C.twist M).exceptional ∪ S'.map emb,
        DE[M] p (paddedSphericalTests s (fixedE[P]) unitE sphE S' h' p))
      (houtE M) (fun p h' => hχU ⟨M, hZ⟩ p h') (fun _ _ => rfl) S h
    rw [hUpper M, hUpper₀ M]
    exact hpad
  have hzeroE (M : Fixed) (hZ : M ∉ cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s) :
      cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t Q M = 0 := by
    simp only [cyclicScalarUpperUnitSupport, Set.mem_ofPred_eq] at hZ
    push Not at hZ
    obtain ⟨p, hps, hu⟩ := hZ
    have hpe : p ∈ (C.twist M).exceptional := by
      by_contra hpe
      have h1 := houtE M p (by simp [hps, hpe])
      rw [hu] at h1
      exact zero_ne_one h1
    rw [hUpper M]
    exact paddedSphericalTrace_eq_zero_of_place s (fixedE[P]) unitE sphE (C.twist M).exceptional
      (DE[M]) (cE[M]) _ S h rfl ⟨p, hps⟩ hpe hu (hU0 M ⟨p, hps⟩ hu (h ⟨p, hps⟩))
  -- lower side
  have hLower (M : D.ordinary) := lowerWeight_eq_padded K L r σ mF mL D C l A hUF hbF H s t Q P S
    hmem b h (fun p hp _ => (hold ⟨p, hp⟩).1) (fun p hpt => (hnew ⟨⟨p.1, hpt⟩, p.2⟩).1) M
  have hLower₀ (M : D.ordinary) := lowerWeight_eq_padded K L r σ mF mL D C l A hUF hbF H s s P P ∅
    hmem₀ b (fun _ _ => 1) (fun _ _ _ => rfl) (fun p hpt => absurd hpt p.2) M
  have houtF (M : D.ordinary) (p : Vf) (hp : p ∉ s ∪ (C.lower M).exceptional) :
      Character.distribution (μF p) ((C.lower M).ρ p) ((C.lower M).admissible p)
        (TestFunction.characteristic (UF p).isClopen (hUF p)) = 1 := by
    have hpR : p ∉ (C.lower M).exceptional := fun h' => hp (Finset.mem_union_right _ h')
    obtain ⟨hm, hfin⟩ := (C.lower M).unitFixedLine p hpR
    rw [distribution_characteristic_of_mass_one (μF p) (UF p) (hUF p) ((C.lower M).ρ p)
      ((C.lower M).admissible p) hm, hfin, Nat.cast_one]
  have hvalF (M : D.ordinary) (hZ : M ∈ cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s) :
      cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t Q M =
        cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s P M *
          ∏ p ∈ S, ∏ q, χF ⟨M, hZ⟩ p (b p q (h p q)) := by
    have hpad := paddedSphericalTraceWeights s (fixedF[P]) unitF (sphF[b])
      (fun p h' => ∏ q, χF ⟨M, hZ⟩ p (b p q (h' q))) (C.lower M).exceptional (DF[M]) (cF[M])
      (fun S' h' => cF[M] * ∏ p ∈ s ∪ (C.lower M).exceptional ∪ S'.map emb,
        DF[M] p (paddedSphericalTests s (fixedF[P]) unitF (sphF[b]) S' h' p))
      (houtF M)
      (fun p h' => (hχF ⟨M, hZ⟩ p _).trans (congrArg (fun x => _ * x)
        (algHom_prod_spherical K r p.1 (χF ⟨M, hZ⟩ p) fun q => b p q (h' q))))
      (fun _ _ => rfl) S h
    rw [hLower M, hLower₀ M]
    exact hpad
  have hzeroF (M : D.ordinary) (hZ : M ∉ cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s) :
      cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t Q M = 0 := by
    simp only [cyclicScalarLowerUnitSupport, Set.mem_ofPred_eq] at hZ
    push Not at hZ
    obtain ⟨p, hps, hu⟩ := hZ
    have hpe : p ∈ (C.lower M).exceptional := by
      by_contra hpe
      have h1 := houtF M p (by simp [hps, hpe])
      rw [hu] at h1
      exact zero_ne_one h1
    rw [hLower M]
    exact paddedSphericalTrace_eq_zero_of_place s (fixedF[P]) unitF (sphF[b]) (C.lower M).exceptional
      (DF[M]) (cF[M]) _ S h rfl ⟨p, hps⟩ hpe hu (hF0 M ⟨p, hps⟩ hu _)
  refine ⟨X, Y, ?_, ?_, hXY⟩
  · exact (hasSum_restrict_summands _ hY hzeroE).congr_fun fun i => (hvalE i.1 i.2).symm
  · exact (hasSum_restrict_summands _ hX hzeroF).congr_fun fun i => (hvalF i.1 i.2).symm

end Insertion

end Langlands.TraceFormula
