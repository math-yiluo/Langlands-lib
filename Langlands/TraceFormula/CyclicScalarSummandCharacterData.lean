import Langlands.TraceFormula.CyclicScalarSphericalInsertion
import Langlands.TraceFormula.CyclicScalarLowerSummandPresentations

/-! # Spherical characters and presentations of the summands in the unit supports

For factored cyclic scalar spectra `C` (module
`Langlands.TraceFormula.CyclicScalarFactoredSpectra`), a finite set `s` of finite places of `K`
and a place `v ∈ s`, `CyclicScalarSummandCharacterDataStatement.{u, uV}` provides, on the unit
supports `cyclicScalarUpperUnitSupport` and `cyclicScalarLowerUnitSupport` of
`Langlands.TraceFormula.CyclicScalarSphericalInsertion` (the summands whose local trace of the
characteristic function of the integral subgroup is nonzero at every finite place outside `s`):

* spherical characters `χU` of the fixed upper summands at the places `q` of `L` above every
  finite place outside `s`, and `χF` of the lower summands at every finite place outside `s`,
  with the ratio formulas for the local traces of the spherical tests, the `L¹` bounds and the
  compatibility with the star operation; together with the vanishing of the local traces of
  the spherical tests at a place outside `s` for every summand whose trace of the
  characteristic function vanishes there;
* cuspidal operator realizations `S j` of the lower summands of the unit support, with spectral
  presentations `Dp j` whose local factors live in universe `uV`, injective isomorphism classes,
  unitary central characters, irreducible admissible local components at `v`, Satake parameters
  matching `χF j` at all but finitely many places, and ordinary traces at `v` of the lower
  factor equal to the traces of the local component of `Dp j` at `v`.

They are proved here as `cyclicScalarSummandCharacterData` from
`cyclicScalarSummandSphericalCharacter` and `cyclicScalarLowerSummandPresentations`. The module
declares the private local instances (algebraic, topological, measure-theoretic and additive)
needed to state them. See the paired Markdown.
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

universe u uV

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

private local instance summandCharacterDataBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance summandCharacterDataBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance summandCharacterDataMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance summandCharacterDataMatrixBorel {R : Type*} [CommRing R]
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

private local instance summandCharacterDataBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance summandCharacterDataWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance summandCharacterDataWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance summandCharacterDataWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance summandCharacterDataBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance summandCharacterDataWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem summandCharacterDataWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => summandCharacterDataWeilCentral K L r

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

private local instance summandCharacterDataMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance summandCharacterDataMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance summandCharacterDataBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance summandCharacterDataBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance summandCharacterDataWeilLC (v : Vf) :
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

private local instance summandCharacterDataWeilTD (v : Vf) :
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

private local instance summandCharacterDataBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance summandCharacterDataWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance summandCharacterDataBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance summandCharacterDataWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance summandCharacterDataRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F k) :=
  Submodule.addCommGroup _
private local instance summandCharacterDataContinuousGroup (F : Type u) [Field F]
    [NumberField F] (k : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F k) :=
  Submodule.addCommGroup _
private local instance summandCharacterDataSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F k) :=
  Submodule.addCommGroup _
private local instance summandCharacterDataFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (Langlands.Automorphic.AutomorphicForms F k) :=
  Submodule.addCommGroup _
private local instance summandCharacterDataRealizationGroup (F : Type u) [Field F]
    [NumberField F] (k : ℕ) (R : Langlands.Automorphic.OperatorRealization F k) :
    AddCommGroup R.Space :=
  Submodule.addCommGroup _
private local instance summandCharacterDataLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F}
    (R : Langlands.Automorphic.LocalRealization F k v) : AddCommGroup R.Space :=
  Submodule.addCommGroup _

section CharacterData

attribute [local instance] Classical.decEq

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  (hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
  (hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))))

set_option hygiene false in
local notation "DE[" Q "]" => fun (p : Vf) (φ : SchwartzBruhat (PlaceGroupPoints K W (.inr p))) =>
  twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
    ((C.twist Q).A p).toLinearMap φ
set_option hygiene false in
local notation "DF[" Q "]" => fun (p : Vf) (f : SchwartzBruhat (PlaceGroupPoints K G (.inr p))) =>
  Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p) f

set_option hygiene false in
local notation "UHA[" p "," q "]" => SphericalHeckeAlgebra (towerPadicField (p).1 (q).1) r

private local instance summandCharacterDataUpperAlgebra (p : Vf) :
    Algebra (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance summandCharacterDataUpperModuleFinite (p : Vf) :
    Module.Finite (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr p)
private local instance summandCharacterDataUpperModuleTopology (p : Vf) :
    IsModuleTopology (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr p)
private local instance summandCharacterDataUpperT2 (p : Vf) :
    T2Space (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_t2Space_of_finite (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance summandCharacterDataUpperLC (p : Vf) :
    LocallyCompactSpace (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
    (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance summandCharacterDataUpperTD (p : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
    (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance summandCharacterDataLowerT2 (p : Vf) :
    T2Space (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) n
private local instance summandCharacterDataLowerLC (p : Vf) :
    LocallyCompactSpace (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) n
private local instance summandCharacterDataLowerTD (p : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) n

variable [CompactSpace (AdeleQuotient K)] (s : Finset Vf) (v : s)

set_option hygiene false in
local notation "Tail" => {p : Vf // p ∉ s}
set_option hygiene false in
local notation "Fv" => (v.1).adicCompletion K
set_option hygiene false in
local notation "SU" => cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s
set_option hygiene false in
local notation "SF" => cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s

/-- **Spherical characters and presentations of the summands in the unit supports.** Let `SU`
and `SF` be the fixed upper and the lower summands of `C` whose local traces (twisted, for the
upper ones) of the characteristic function of the integral subgroup are nonzero at every finite
place outside `s` (`cyclicScalarUpperUnitSupport`, `cyclicScalarLowerUnitSupport`). There are

* algebra characters `χU i p q`, for `i ∈ SU`, of the spherical Hecke algebras of `GL_{r+1}` over
  the completions of `L` at the places `q` above each finite place `p ∉ s`, and `χF j p`, for
  `j ∈ SF`, of the spherical Hecke algebra of `GL_{r+1}` over the completion of `K` at `p`;
* cuspidal operator realizations `S j` of `GL_{r+1}` over `K`, for `j ∈ SF`, with spectral
  presentations `Dp j` whose local factors live in universe `uV` and whose local components at
  `v` are admissible (`hπ`);

such that:

* for `i ∈ SU` and `p ∉ s`, the twisted trace of the upper factor of `i` at `p` on the pullback
  of the tensor product of spherical tests `h q` is its twisted trace on the characteristic
  function of the integral subgroup times `∏ q, χU i p q (h q)`; for every fixed upper summand
  whose twisted trace on that characteristic function vanishes at some `p ∉ s`, all these
  twisted traces at `p` vanish;
* for `j ∈ SF` and `p ∉ s`, the ordinary trace of the lower factor of `j` at `p` on the pullback
  of the spherical test of `x` is its trace on the characteristic function of the integral
  subgroup times `χF j p x`; for every lower summand whose trace on that characteristic function
  vanishes at some `p ∉ s`, all these traces at `p` vanish;
* the characters are bounded by the `L¹` norm for `sphericalHaar` and compatible with the star
  operation;
* `j ↦ (S j).isoClass` is injective, every `S j` has a unitary central character and the local
  component of `Dp j` at `v` is irreducible;
* for every `j ∈ SF` and all but finitely many finite places `p`, `p ∉ s`, `p` lies outside the
  exceptional set of `Dp j` and `χF j p` is the Satake character of the eigenvalues of `Dp j`
  at `p`;
* for every `j ∈ SF` and every test `f` on `GL_{r+1}(K_v)`, the ordinary trace of the lower
  factor of `j` at `v` on `baseSpectralFiniteTest K n v f` is the trace of the local component of
  `Dp j` at `v` on `f` for `finiteIntegralHaar K n v`. -/
def CyclicScalarSummandCharacterDataStatement : Prop :=
  ∃ (χU : SU → (p : Tail) → (q : FinitePlacesAbove L p.1) → UHA[p, q] →ₐ[ℂ] ℂ)
    (χF : SF → (p : Tail) → SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ)
    (S : SF → Langlands.Automorphic.CuspidalOperatorRealization K r)
    (Dp : ∀ j, Langlands.Automorphic.CuspidalSpectralPresentation.{u, uV} (S j))
    (hπ : ∀ j, IsAdmissible ((Dp j).localComponent v.1).representation),
    ((∀ (i : SU) (p : Tail) (h : ∀ q : FinitePlacesAbove L p.1, UHA[p, q]),
      DE[i.1] p.1 (weilSpectralFiniteTest K L r p.1
          (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
            (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) =
        DE[i.1] p.1 (TestFunction.characteristic (UE p.1).isClopen (hUE p.1)) *
          ∏ q, χU i p q (h q)) ∧
    (∀ (Q : Fixed) (p : Tail),
      DE[Q] p.1 (TestFunction.characteristic (UE p.1).isClopen (hUE p.1)) = 0 →
      ∀ h : ∀ q : FinitePlacesAbove L p.1, UHA[p, q],
        DE[Q] p.1 (weilSpectralFiniteTest K L r p.1
          (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
            (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) = 0) ∧
    (∀ (j : SF) (p : Tail) (x : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
      DF[j.1] p.1 (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r x)) =
        DF[j.1] p.1 (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) * χF j p x) ∧
    (∀ (Q : D.ordinary) (p : Tail),
      DF[Q] p.1 (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) = 0 →
      ∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r,
        DF[Q] p.1 (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r x)) = 0) ∧
    (∀ (p : Tail) (q : FinitePlacesAbove L p.1) (h : UHA[p, q]) (i : SU),
      ‖χU i p q h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (towerPadicField p.1 q.1) r)) ∧
    (∀ (p : Tail) (h : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r) (j : SF),
      ‖χF j p h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r)) ∧
    (∀ (i : SU) (p : Tail) (q : FinitePlacesAbove L p.1) (h : UHA[p, q]),
      χU i p q (star h) = starRingEnd ℂ (χU i p q h)) ∧
    (∀ (j : SF) (p : Tail) (h : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
      χF j p (star h) = starRingEnd ℂ (χF j p h))) ∧
    (Function.Injective (fun j => (S j).isoClass) ∧
    (∀ j, Langlands.ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter (S j) ∧
      ((Dp j).localComponent v.1).IsIrreducible) ∧
    (∀ j, ∀ᶠ p : Vf in Filter.cofinite,
      ∃ (hp : p ∉ s) (hs : p ∉ (Dp j).spectralSystem.exceptional),
        IsSatakeCharacter (CompletionPadic.padicField p) r
          ((Dp j).spectralSystem.eigenvalues p hs) (χF j ⟨p, hp⟩)) ∧
    (∀ (j : SF) (f : SchwartzBruhat (GeneralLinear n Fv)),
      DF[j.1] v.1 (baseSpectralFiniteTest K n v.1 f) =
        Character.distribution (finiteIntegralHaar K n v.1)
          ((Dp j).localComponent v.1).representation (hπ j) f))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The characters are chosen on the unit supports from the nonvanishing branches of
`cyclicScalarSummandSphericalCharacter`, and its vanishing branches give the vanishing clauses.
The realizations and presentations are those of `cyclicScalarLowerSummandPresentations`
restricted to the lower unit support. The Satake clause holds at every place outside `s` and the
exceptional set of `Dp j`, by the Satake clause of `cyclicScalarLowerSummandPresentations`
applied to `χF j`, whose ratio formula and the nonvanishing trace of the characteristic function
are its hypotheses. -/
theorem cyclicScalarSummandCharacterData :
    CyclicScalarSummandCharacterDataStatement.{u, uV} K L r σ mF mL D C hUF hUE s v := by
  have hsph := cyclicScalarSummandSphericalCharacter K L r σ mF mL D C
  dsimp only [CyclicScalarSummandSphericalCharacterStatement] at hsph
  obtain ⟨S₀, P₀, hinj, hU, hloc, htr, hsat⟩ :=
    cyclicScalarLowerSummandPresentations.{u, uV} K L r σ mF mL D C
  choose χU hχU using fun (i : SU) (p : Tail) => (hsph.1 i.1 p.1).1 (i.2 p.1 p.2)
  choose χF hχF using fun (j : SF) (p : Tail) => (hsph.2 j.1 p.1).1 (j.2 p.1 p.2)
  unfold CyclicScalarSummandCharacterDataStatement
  have hπ (j : SF) := (hloc j.1 v.1).2
  with_reducible refine ⟨χU, χF, fun j => S₀ j.1, fun j => P₀ j.1, hπ, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i p h
      with_reducible exact (hχU i p).1 h
    · intro Q p h0 h
      with_reducible exact (hsph.1 Q p.1).2 h0 h
    · intro j p x
      with_reducible exact (hχF j p).1 x
    · intro Q p h0 x
      with_reducible exact (hsph.2 Q p.1).2 h0 x
    · intro p q h i
      with_reducible exact (hχU i p).2.1 q h
    · intro p h j
      with_reducible exact (hχF j p).2.1 h
    · intro i p q h
      with_reducible exact (hχU i p).2.2 q h
    · intro j p h
      with_reducible exact (hχF j p).2.2 h
  · intro a b hab
    dsimp only [Function.Injective] at hinj
    with_reducible exact Subtype.ext (hinj hab)
  · intro j
    with_reducible exact ⟨hU j.1, (hloc j.1 v.1).1⟩
  · intro j
    filter_upwards [(s ∪ (P₀ j.1).spectralSystem.exceptional).eventually_cofinite_notMem] with p hp
    have hps : p ∉ s := fun h => hp (Finset.mem_union_left _ h)
    have hpe : p ∉ (P₀ j.1).spectralSystem.exceptional := fun h => hp (Finset.mem_union_right _ h)
    have hn := j.2 p hps
    with_reducible exact
      ⟨hps, hpe, hsat j.1 p hpe (χF j ⟨p, hps⟩) hn (hχF j ⟨p, hps⟩).1⟩
  · intro j f
    with_reducible exact htr j.1 v.1 (hπ j) f

end CharacterData

end Langlands.TraceFormula
