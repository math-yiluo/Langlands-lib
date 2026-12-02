import Langlands.TraceFormula.CyclicScalarSphericalInsertion
import Langlands.TraceFormula.LowerCharacterFibreComparison

/-! # The factored cyclic comparison on the character fibre of a lower summand

At a level `s` where the factored cyclic trace comparison holds with one coefficient `c` at
every larger level, and given spherical characters of the summands in the unit supports outside
`s` (as in `CyclicScalarSphericalInsertionStatement`), the sum of the twisted weights of a family
of matched finite tests over the fixed upper summands whose characters are the base changes of
those of a lower summand `j₀` is `c` times the sum of the ordinary weights over the lower
summands whose base-changed characters are those of `j₀`. See the paired Markdown.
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

universe u


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance lowerFibreLevelBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance lowerFibreLevelBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance lowerFibreLevelMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance lowerFibreLevelMatrixBorel {R : Type*} [CommRing R]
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

private local instance lowerFibreLevelBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance lowerFibreLevelWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance lowerFibreLevelWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance lowerFibreLevelWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance lowerFibreLevelBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance lowerFibreLevelWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem lowerFibreLevelWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => lowerFibreLevelWeilCentral K L r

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

private local instance lowerFibreLevelMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance lowerFibreLevelMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance lowerFibreLevelBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance lowerFibreLevelBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance lowerFibreLevelWeilLC (v : Vf) :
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

private local instance lowerFibreLevelWeilTD (v : Vf) :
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

private local instance lowerFibreLevelBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance lowerFibreLevelWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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

private local instance lowerFibreLevelBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance lowerFibreLevelWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

section LowerFibre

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
  (H : CyclicLocalHaarData K L n) (s : Finset Vf) (c : ℝ)

set_option hygiene false in
local notation "Tail" => {p : Vf // p ∉ s}
set_option hygiene false in
local notation "SU" => cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s
set_option hygiene false in
local notation "SF" => cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s
set_option hygiene false in
local notation "UHA[" p "," q "]" => SphericalHeckeAlgebra (towerPadicField (p).1 (q).1) r
set_option hygiene false in
local notation "DE[" Q "]" => fun (p : Vf) (φ : SchwartzBruhat (PlaceGroupPoints K W (.inr p))) =>
  twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
    ((C.twist Q).A p).toLinearMap φ
set_option hygiene false in
local notation "DF[" Q "]" => fun (p : Vf) (f : SchwartzBruhat (PlaceGroupPoints K G (.inr p))) =>
  Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p) f

/-- **The factored comparison on the fibre of a lower summand.** Suppose the factored
comparison holds at every level containing `s` with one coefficient `c`, and `b`, `χU`, `χF`
are base change homomorphisms and spherical characters of the summands in the unit supports
outside `s` with the ratio formulas, vanishing clauses, bounds and star compatibility of
`CyclicScalarSphericalInsertionStatement` and `CyclicScalarSummandCharacterDataStatement`. Then
for matched finite tests `P` at `s` and every lower summand `j₀` of the unit support, the sum of
the twisted weights of `P` over the fixed upper summands of the unit support whose characters are
the base changes `χF j₀ p ∘ b p q` is `c` times the sum of the ordinary weights of `P` over the
lower summands of the unit support with the same base-changed characters as `j₀`. -/
def CyclicScalarLowerFibreComparisonStatement : Prop :=
  FundamentalLemmaStatement.{u, u} → IsCyclicAlgebra σ l →
  CyclicFiniteHaarNormalization K L r H →
  (∀ t : Finset Vf, s ⊆ t → ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
    ∃ X Y : ℂ, HasSum (cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P) X ∧
      HasSum (cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t P) Y ∧
      Y = (c : ℂ) * X) →
  ∀ (b : (p : Tail) → (q : FinitePlacesAbove L p.1) →
      UHA[p, q] →ₐ[ℂ] SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
    (∀ (p : Tail) (q : FinitePlacesAbove L p.1), q.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1) (towerPadicField p.1 q.1)
        (q.1.asIdeal.inertiaDeg (𝓞 K)) r (b p q)) →
  ∀ (χU : SU → (p : Tail) → (q : FinitePlacesAbove L p.1) → UHA[p, q] →ₐ[ℂ] ℂ)
    (χF : SF → (p : Tail) → SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ),
    (∀ (i : SU) (p : Tail) (h : ∀ q : FinitePlacesAbove L p.1, UHA[p, q]),
      DE[i.1] p.1 (weilSpectralFiniteTest K L r p.1
          (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
            (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) =
        DE[i.1] p.1 (TestFunction.characteristic (UE p.1).isClopen (hUE p.1)) *
          ∏ q, χU i p q (h q)) →
    (∀ (Q : Fixed) (p : Tail),
      DE[Q] p.1 (TestFunction.characteristic (UE p.1).isClopen (hUE p.1)) = 0 →
      ∀ h : ∀ q : FinitePlacesAbove L p.1, UHA[p, q],
        DE[Q] p.1 (weilSpectralFiniteTest K L r p.1
          (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
            (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) = 0) →
    (∀ (j : SF) (p : Tail) (x : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
      DF[j.1] p.1 (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r x)) =
        DF[j.1] p.1 (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) * χF j p x) →
    (∀ (Q : D.ordinary) (p : Tail),
      DF[Q] p.1 (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) = 0 →
      ∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r,
        DF[Q] p.1 (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r x)) = 0) →
    (∀ (p : Tail) (q : FinitePlacesAbove L p.1) (h : UHA[p, q]) (i : SU),
      ‖χU i p q h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (towerPadicField p.1 q.1) r)) →
    (∀ (p : Tail) (h : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r) (j : SF),
      ‖χF j p h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r)) →
    (∀ (i : SU) (p : Tail) (q : FinitePlacesAbove L p.1) (h : UHA[p, q]),
      χU i p q (star h) = starRingEnd ℂ (χU i p q h)) →
    (∀ (j : SF) (p : Tail) (h : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
      χF j p (star h) = starRingEnd ℂ (χF j p h)) →
  ∀ (P : CyclicMatchedFiniteTests K L r σ l H s) (j₀ : SF),
    (∑' i : {i : SU // ∀ p q, χU i p q = (χF j₀ p).comp (b p q)},
        cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s P i.1.1) =
      (c : ℂ) * ∑' j : {j : SF // ∀ p q, (χF j p).comp (b p q) = (χF j₀ p).comp (b p q)},
        cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s P j.1.1

/-- The spherical insertion gives the expansions of the weights of `P` weighted by products of
characters over finite sets of places outside `s`, and `sphericalLowerFibreComparison`
compares their sums on the fibre of `j₀`. -/
theorem cyclicScalarLowerFibreComparison :
    CyclicScalarLowerFibreComparisonStatement K L r σ mF mL D C l A hUF hUE hbF hbE H s c := by
  intro hFL hσ hvol hComp b hb χU χF hχU hU0 hχF hF0 hUb hFb hUs hFs P j₀
  have hPure (P' : CyclicMatchedFiniteTests K L r σ l H s) (S' : Finset Tail)
      (h : ∀ p : Tail, ∀ q : FinitePlacesAbove L p.1, UHA[p, q]) :
      ∃ A' B' : ℂ,
        HasSum (fun i : SU => cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s P' i.1 *
          ∏ p ∈ S', ∏ q, χU i p q (h p q)) A' ∧
        HasSum (fun j : SF => cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s P' j.1 *
          ∏ p ∈ S', ∏ q, χF j p (b p q (h p q))) B' ∧ A' = (c : ℂ) * B' := by
    obtain ⟨X₀, Y₀, hY, hX, hc⟩ := cyclicScalarSphericalInsertion K L r σ mF mL D C l A hUF hUE
      hbF hbE H s c hFL hσ hvol hComp b hb χU χF hχU hU0 hχF hF0 P' S' h
    exact ⟨Y₀, X₀, hY, hX, hc⟩
  exact sphericalLowerFibreComparison K L r s (CyclicMatchedFiniteTests K L r σ l H s) SU SF b
    χU χF (fun i P' => cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s P' i.1)
    (fun j P' => cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s P' j.1) (c : ℂ)
    (fun p q => (hb p q).2) hUb hFb hUs hFs hPure P j₀

end LowerFibre

end Langlands.TraceFormula
