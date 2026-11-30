import Langlands.TraceFormula.CyclicScalarAuxiliaryTests
import Langlands.TraceFormula.CyclicScalarUniquePlaceBridge
import Langlands.BaseChange.EllipticTraceIdentityConstant
import Langlands.TraceFormula.CyclicBaseChangeFixedHaarOfSphericalComparison

/-! # The elliptic family of tests at a place with one place above

At a place `v` with one place above, every elliptic norm test pair for the normalized finite
Haar measures is the local pair at `v` of matched finite tests whose local pairs at the other
places of the level are fixed: a cusp-form pair at an auxiliary place with one place above, and
pairs with nonzero upper twisted factors elsewhere (`cyclicScalarAssembly_insert_elliptic`,
`cyclicScalarEllipticTestChoice`). A spherical trace comparison for this family in the
coordinates of the cyclic trace factors is `CyclicBaseChangeSphericalComparisonAt`
(`cyclicBaseChangeSphericalComparisonAt_of_uniquePlace`). See the paired Markdown.
-/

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
open scoped CategoryTheory.MonObj Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uV uW uI uJ
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance ellipticChoiceBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance ellipticChoiceBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance ellipticChoiceMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance ellipticChoiceMatrixBorel {R : Type*} [CommRing R]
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

private local instance ellipticChoiceBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance ellipticChoiceWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance ellipticChoiceWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance ellipticChoiceWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance ellipticChoiceBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance ellipticChoiceWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem ellipticChoiceWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => ellipticChoiceWeilCentral K L r
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE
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
private local instance ellipticChoiceUpperAlgebra (v : Vf) : Algebra Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance ellipticChoiceUpperModuleTopology (v : Vf) : IsModuleTopology Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance ellipticChoiceUpperModuleFinite (v : Vf) : Module.Finite Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance ellipticChoiceWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n)
private local instance ellipticChoiceWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev[v] := localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) :=
    generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace
private local instance ellipticChoiceWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance ellipticChoiceWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance ellipticChoiceRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance ellipticChoiceContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance ellipticChoiceSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance ellipticChoiceFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance ellipticChoiceRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance ellipticChoiceLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)

variable (l : ℕ) (H : CyclicLocalHaarData K L n) (s : Finset Vf) (v aux : s)

set_option hygiene false in
local notation "Off" => {p : s // p ≠ v}
set_option hygiene false in
local notation "Pair" => CyclicFiniteTestPair K L r σ l H
set_option hygiene false in
local notation "Xell" => {x : SchwartzBruhat (GeneralLinear n Ev[v.1]) ×
    SchwartzBruhat (GeneralLinear n Fv[v.1]) //
  IsEllipticNormTestPair (F := Fv[v.1]) (E := Ev[v.1]) (localGalois K L σ (.inr v.1)) l
    (finiteIntegralHaar K n v.1) (finiteWeilProductHaar K L n v.1) x.1 x.2}

section Insert

variable (haux : aux ≠ v) (q : FinitePlacesAbove L aux.1) (F : ∀ p : Off, Pair p.1.1)

set_option maxHeartbeats 9500000 in
/-- **Insertion of the elliptic norm test pairs.** Let `v` have one place above it and let the
local Haar data be normalized at `v`. If the fixed pair at the auxiliary place `aux ≠ v` has
lower test and upper test at `q` with vanishing constant terms, then every elliptic norm test
pair at `v` for the normalized measures is the local pair at `v` of matched finite tests at `s`
whose local pairs at the other places of `s` are the fixed pairs. -/
theorem cyclicScalarAssembly_insert_elliptic
    (hv : ∃ w : FinitePlacesAbove L v.1, ∀ w' : FinitePlacesAbove L v.1, w' = w)
    (hH : H.base (.inr v.1) = finiteIntegralHaar K n v.1 ∧
      H.upper (.inr v.1) = finiteWeilProductHaar K L n v.1)
    (hF : HasVanishingConstantTerms ((F ⟨aux, haux⟩).lower : FiniteLocalGL K n aux.1 → ℂ))
    (hE : HasVanishingConstantTerms ((F ⟨aux, haux⟩).upper q : FiniteLocalGL L n q.1 → ℂ)) :
    ∀ x : Xell, ∃ M : CyclicMatchedFiniteTests K L r σ l H s,
      (M.localPair v).lower = x.val.2 ∧
      finiteWeilProductTest K L n v.1 (M.localPair v).upper = x.val.1 ∧
      ∀ p : Off, M.localPair p.1 = F p := by
  intro x
  obtain ⟨hφ, hf, -, hc⟩ := x.property
  obtain ⟨B, hBl, hBu⟩ := uniquePlaceCyclicFiniteTestPair σ l v.1 r H hv hH.1 hH.2
    x.val.1 x.val.2 hc
  have hbF : IsEllipticSupported (F := Fv[v.1]) B.lower := by
    rw [hBl]
    exact hf
  have hbE : IsSigmaEllipticSupported (localGalois K L σ (.inr v.1)) l
      (finiteWeilProductTest K L n v.1 B.upper) := by
    rw [hBu]
    exact hφ
  obtain ⟨M, -, -, -, hMv, hMoff⟩ := exists_matchedFiniteTests_insert_elliptic K L r σ l H s v
    aux haux q F B hF hE hbF hbE
  exact ⟨M, (congrArg CyclicFiniteTestPair.lower hMv).trans hBl,
    (congrArg (fun B' : Pair v.1 => finiteWeilProductTest K L n v.1 B'.upper) hMv).trans hBu,
    hMoff⟩

end Insert

section Choice

variable [CompactSpace (AdeleQuotient L)] (Q : Fixed) (U : CuspidalOperatorRealization L r)
  (P : CuspidalSpectralPresentation.{u, uW} U) (Φ : U.Space →ₗ[ℂ] SE)
  (q : FinitePlacesAbove L aux.1)

/-- **Choice of the fixed tests for the elliptic family.** For an auxiliary place `aux ≠ v`,
under the hypotheses of `CyclicScalarAuxiliaryTestsStatement`, and if `v` has one place above it, there are local pairs
`F` at the places of `s` other than `v` such that every elliptic norm test pair at `v` for the
normalized measures is the local pair at `v` of matched finite tests at `s` with local pairs
`F` elsewhere, and the upper twisted factors of `Q` on the pairs `F` are nonzero. -/
def CyclicScalarEllipticTestChoiceStatement : Prop :=
  aux ≠ v →
  TwistedSupercuspidalCuspFormMatchingStatement.{u, u, u} →
  TwistedTraceRegularNonvanishingStatement.{u, u, u} →
  IsCyclicAlgebra σ l →
  (∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
    H.upper (.inr p) = finiteWeilProductHaar K L n p) →
  (∀ f, IsWeilFormClass K L r Z zE (Φ f).val (U.realization.toContinuous f)) →
  LinearMap.range Φ ≤ Q.1.val →
  (∀ q' : FinitePlacesAbove L aux.1, q' = q) →
  (P.localComponent q.1).IsSupercuspidal →
  (∃ w : FinitePlacesAbove L v.1, ∀ w' : FinitePlacesAbove L v.1, w' = w) →
  ∃ F : ∀ p : Off, Pair p.1.1,
    (∀ x : Xell, ∃ M : CyclicMatchedFiniteTests K L r σ l H s,
      (M.localPair v).lower = x.val.2 ∧
      finiteWeilProductTest K L n v.1 (M.localPair v).upper = x.val.1 ∧
      ∀ p : Off, M.localPair p.1 = F p) ∧
    ∀ p : Off,
      twistedDistribution (μE p.1.1) ((C.upper Q).ρ p.1.1) ((C.upper Q).admissible p.1.1)
        ((C.twist Q).A p.1.1).toLinearMap
        (weilSpectralFiniteTest K L r p.1.1 (finiteWeilProductTest K L n p.1.1 (F p).upper)) ≠ 0

set_option maxHeartbeats 9500000 in
/-- Proof of `CyclicScalarEllipticTestChoiceStatement`: `cyclicScalarAuxiliaryTests` fixes
the pairs, and `cyclicScalarAssembly_insert_elliptic` inserts the elliptic pairs. -/
theorem cyclicScalarEllipticTestChoice :
    CyclicScalarEllipticTestChoiceStatement K L r σ mF mL D C l H s v aux Q U P Φ q := by
  intro haux hCusp hNV hσ hH hΦ hRange hq hSC hv
  obtain ⟨F, hF, hE, hne⟩ := cyclicScalarAuxiliaryTests K L r σ mF mL D C l H s v aux Q U P Φ
    haux q hCusp hNV hσ hH hΦ hRange hq hSC
  exact ⟨F, cyclicScalarAssembly_insert_elliptic K L r σ l H s v aux haux q F hv (hH v.1) hF hE,
    hne⟩

end Choice

section Bridge

private local instance ellipticChoiceUpperT2 (p : Vf) : T2Space (GeneralLinear n Ev[p]) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_t2Space_of_finite Fv[p] Ev[p] n
private local instance ellipticChoiceUpperLC (p : Vf) :
    LocallyCompactSpace (GeneralLinear n Ev[p]) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_locallyCompactSpace_of_finite Fv[p] Ev[p] n
private local instance ellipticChoiceUpperTD (p : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n Ev[p]) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv[p] Ev[p] n
private local instance ellipticChoiceLowerT2 (p : Vf) : T2Space (GeneralLinear n Fv[p]) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_t2Space Fv[p] n
private local instance ellipticChoiceLowerLC (p : Vf) :
    LocallyCompactSpace (GeneralLinear n Fv[p]) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_locallyCompactSpace Fv[p] n
private local instance ellipticChoiceLowerTD (p : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n Fv[p]) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv[p] n

variable {K L r σ l} [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]

/-- **The elliptic spherical comparison in the coordinates of the arithmetic place.** Let `p`
be a finite place of `K` with exactly one place `w` of `L` above it, and let `T` be a cuspidal
realization over `L` with a presentation `P`. Write `τw` for the component of `P` at `w`
viewed through `uniqueFiniteLocalMatrixEquiv` as a representation of `GL_n` of the completed
tensor algebra. A spherical trace comparison at `p` whose test family is the family of
elliptic norm test pairs for `localGalois`, `l` and the normalized finite Haar measures, with
lower tests the second components and twisted term the twisted trace of an intertwiner `B`
of `τw` against `finiteWeilProductHaar`, gives `CyclicBaseChangeSphericalComparisonAt` at `w`.
The two sides agree definitionally; the comparison is used with the same admissibility proof,
intertwiner and Haar measures. -/
theorem cyclicBaseChangeSphericalComparisonAt_of_uniquePlace (hσ : IsCyclicAlgebra σ l)
    (p : Vf) (w : FinitePlacesAbove L p) (hw : ∀ w' : FinitePlacesAbove L p, w' = w)
    {T : CuspidalOperatorRealization L r} (P : CuspidalSpectralPresentation.{u, uW} T)
    (h : ∃ (hτ : IsAdmissible ((P.localComponent w.1).representation.comp
          (uniqueFiniteLocalMatrixEquiv K L n p w hw).toMonoidHom))
        (B : SigmaIntertwiner (F := Fv[p]) (localGalois K L σ (.inr p)) n
          ((P.localComponent w.1).representation.comp
            (uniqueFiniteLocalMatrixEquiv K L n p w hw).toMonoidHom)),
      HasCuspidalSphericalTraceComparison.{u, uV, uW, u, uI, uJ} p T P (finiteIntegralHaar K n p)
        (fun x : {x : SchwartzBruhat (GeneralLinear n Ev[p]) ×
            SchwartzBruhat (GeneralLinear n Fv[p]) //
          IsEllipticNormTestPair (F := Fv[p]) (E := Ev[p]) (localGalois K L σ (.inr p)) l
            (finiteIntegralHaar K n p) (finiteWeilProductHaar K L n p) x.1 x.2} => x.val.2)
        (fun x => twistedDistribution (finiteWeilProductHaar K L n p)
          ((P.localComponent w.1).representation.comp
            (uniqueFiniteLocalMatrixEquiv K L n p w hw).toMonoidHom) hτ B.toLinearMap x.val.1)) :
    CyclicBaseChangeSphericalComparisonAt.{u, uV, uW, uI, uJ} hσ P w := by
  obtain ⟨hτ, B, hB⟩ := h
  exact ⟨hτ, B, finiteIntegralHaar K n p, finiteIntegralHaar_isHaar K n p,
    finiteWeilProductHaar K L n p, finiteWeilProductHaar_isHaar K L n p, hB⟩

end Bridge

end Langlands.TraceFormula
