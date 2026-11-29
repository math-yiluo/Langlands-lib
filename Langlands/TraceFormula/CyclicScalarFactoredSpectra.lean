import Langlands.TraceFormula.CyclicScalarCuspidalSpectralComparison
import Langlands.TraceFormula.RestrictedCuspidalTraceFactors
import Langlands.TraceFormula.SchemeArchimedeanTraceTransport
import Langlands.TraceFormula.AdelicAutFactors
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.BaseChange.TwistedCharacter

/-! # Restricted local factors on the ordinary and twisted scalar cuspidal spectra -/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

section Padding

variable (K : Type u) [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
  (U : ∀ v : Langlands.Global.FinitePlace K, OpenSubgroup (PlaceGroupPoints K G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints K G (.inr v))))

/-- Pad the finite level of a restricted test by the local integral indicators. -/
def padRestrictedFiniteTests {s t : Finset (Langlands.Global.FinitePlace K)}
    (f : ∀ v : s, SchwartzBruhat (PlaceGroupPoints K G (.inr v.1))) :
    ∀ v : t, SchwartzBruhat (PlaceGroupPoints K G (.inr v.1)) := by
  classical
  exact fun v => if hv : v.1 ∈ s then f ⟨v.1, hv⟩
    else TestFunction.characteristic (U v.1).isClopen (hU v.1)

theorem restrictedSpectralTest_pad {s t : Finset (Langlands.Global.FinitePlace K)}
    (hst : s ⊆ t) (b : InfiniteAdelicGroupPoints K G → ℂ)
    (f : ∀ v : s, SchwartzBruhat (PlaceGroupPoints K G (.inr v.1))) :
    restrictedSpectralTest K t U b (padRestrictedFiniteTests K U hU f) =
      restrictedSpectralTest K s U b f := by
  classical
  funext g
  let good (a : Finset (Langlands.Global.FinitePlace K)) : Set (AdelicGroupPoints K G) :=
    {x | ∀ v ∉ a, atPlace K G (.inr v) x ∈ U v}
  let x (v : Langlands.Global.FinitePlace K) := atPlace K G (.inr v) g
  let F (v : t) := padRestrictedFiniteTests K U hU f v (x v.1)
  change b (infinite K G g) * (∏ v : t, F v) * (good t).indicator (fun _ => 1) g =
    b (infinite K G g) * (∏ v : s, f v (x v.1)) * (good s).indicator (fun _ => 1) g
  have hp (v : t) (hv : v.1 ∉ s) :
      F v = (U v.1 : Set (PlaceGroupPoints K G (.inr v.1))).indicator 1 (x v.1) := by
    simp only [F, padRestrictedFiniteTests, dite_eq_right hv]
    rfl
  by_cases hs : g ∈ good s
  · have ht : g ∈ good t := fun v hv => hs v (fun h => hv (hst h))
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem hs, mul_one, mul_one]
    apply congrArg (b (infinite K G g) * ·)
    let e : s ↪ t :=
      ⟨fun v => ⟨v.1, hst v.2⟩, fun _ _ h => Subtype.ext (congrArg (fun v : t => v.1) h)⟩
    calc
      (∏ v : t, F v) = ∏ v ∈ Finset.univ.map e, F v := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_
        have hv' : v.1 ∉ s := fun h =>
          hv (Finset.mem_map.mpr ⟨⟨v.1, h⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        rw [hp v hv', Set.indicator_of_mem (hs v.1 hv'), Pi.one_apply]
      _ = ∏ v : s, f v (x v.1) := by
        rw [Finset.prod_map]
        exact Finset.prod_congr rfl fun v _ => by
          simp only [F, e, Function.Embedding.coeFn_mk, padRestrictedFiniteTests, dite_eq_left v.2]
  · rw [Set.indicator_of_notMem hs, mul_zero]
    by_cases ht : g ∈ good t
    · obtain ⟨v, hv, hx⟩ : ∃ v, v ∉ s ∧ x v ∉ U v := by
        by_contra! h
        exact hs h
      have hvt : v ∈ t := by
        by_contra h
        exact hx (ht v h)
      have hz : F ⟨v, hvt⟩ = 0 := by
        rw [hp _ hv, Set.indicator_of_notMem hx]
      rw [Finset.prod_eq_zero (Finset.mem_univ _) hz, mul_zero, zero_mul]
    · rw [Set.indicator_of_notMem ht, mul_zero]

end Padding

private local instance factoredSpectralBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance factoredSpectralBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance factoredSpectralMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance factoredSpectralMatrixBorel {R : Type*} [CommRing R]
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

private local instance factoredSpectralBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance factoredSpectralWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance factoredSpectralWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance factoredSpectralWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance factoredSpectralBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance factoredSpectralWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem factoredSpectralWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => factoredSpectralWeilCentral K L r
set_option hygiene false in
local notation "SF" => fullAEL2CuspidalSubmodule K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE
set_option hygiene false in
local notation "πF" => fullAEL2CuspidalBoundedRightAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
set_option hygiene false in
local notation "πE" => fullAEL2CuspidalBoundedRightAction K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

variable (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "α" => unitGaloisAut K L G σ
set_option hygiene false in
local notation "Θ" => adelicAut K α
set_option hygiene false in
local notation "Γ" => positiveRationalSubgroup K W Z zE
set_option hygiene false in
local notation "mQ" => positiveRationalQuotientHaarMeasure K W Z zE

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
set_option hygiene false in
local notation "θ" => fun v : Vf => placeAut K α (.inr v)
set_option hygiene false in
local notation "θInf" => infiniteAut K α

private local instance factoredSpectralMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance factoredSpectralMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance factoredSpectralBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance factoredSpectralBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance factoredSpectralWeilLC (v : Vf) :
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

private local instance factoredSpectralWeilTD (v : Vf) :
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

private local instance factoredSpectralBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance factoredSpectralWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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
local notation "νF" => (Measure.haar : Measure (AdelicGroupPoints K G))
set_option hygiene false in
local notation "νE" => (Measure.haar : Measure (AdelicGroupPoints K W))
set_option hygiene false in
local notation "J" => twistOperator Γ Θ D.hΘ mQ D.hΘμ
set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance factoredSpectralBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance factoredSpectralWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

/-- Ordinary factors for every lower summand and compatible twisted factors
for every fixed upper summand, chosen with the same adelic integration measures. -/
structure CyclicScalarFactoredSpectra where
  lower (Q : D.ordinary) : RestrictedCuspidalTraceFactors K G parabolicDynamic hGF
    Z zF hiF PUnit zIso hcF UF μF μ∞F νF Q.val
  upper (Q : Fixed) : RestrictedCuspidalTraceFactors K W parabolicDynamic hGE
    Z zE hiE PUnit zIso hcE UE μE μ∞E νE Q.1.val
  twist (Q : Fixed) : RestrictedCuspidalTwistFactors K W parabolicDynamic hGE
    Z zE hiE PUnit zIso hcE UE μE μ∞E νE Q.1.val (upper Q) θ θInf J

/-- With the actual compact open integral data and product measures, restricted
trace factorization furnishes factors on the fixed scalar cuspidal spectra. -/
def CyclicScalarFactoredSpectraStatement : Prop :=
  GeneralLinearIntegralFamilyTopologyStatement.{u} →
  GroupSchemeCuspidalRestrictedTraceFactorizationStatement.{u} →
  (∀ a, (mF a).IsHaarMeasure) → (∀ a, (mL a).IsHaarMeasure) →
  Nonempty (CyclicScalarFactoredSpectra K L r σ mF mL D)

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
theorem nonempty_cyclicScalarFactoredSpectra :
    CyclicScalarFactoredSpectraStatement K L r σ mF mL D := by
  intro hIntegral hFactor hmF hmL
  let : IsAffine (W).X.left := factoredSpectralWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := factoredSpectralWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := factoredSpectralWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    factoredSpectralWeilUnimodular K L r
  let : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  let : ∀ v : Vf, TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) :=
    factoredSpectralWeilTD K L r
  let : ∀ a, (mF a).IsHaarMeasure := hmF
  let : ∀ a, (mL a).IsHaarMeasure := hmL
  let : (m∞F).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K n mF
  let : (m∞E).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar L n mL
  let : (μ∞F).IsHaarMeasure := (dF).symm.isHaarMeasure_map m∞F
  let : (μ∞E).IsHaarMeasure := (dE).symm.isHaarMeasure_map m∞E
  obtain ⟨hIF, hIE, hUF, hUE, hMemF, hMemE, hμF, hμE⟩ := cyclicFiniteSpectralData K L n hIntegral
  let : ∀ p : Vf, (μE p).IsHaarMeasure := fun p => (hμE p).1
  have hf (Q : D.ordinary) := restrictedCuspidalTraceFactors K G parabolicDynamic hGF
    Z zF hiF PUnit zIso hcF UF μF μ∞F νF Q.val
    hFactor hUF hIF hMemF (Filter.Eventually.of_forall fun v => (hμF v).2)
    (D.ordinary_irreducible Q.val Q.2)
  have he (Q : Fixed) := restrictedCuspidalTraceFactors K W parabolicDynamic hGE
    Z zE hiE PUnit zIso hcE UE μE μ∞E νE Q.1.val
    hFactor hUE hIE hMemE (Filter.Eventually.of_forall fun v => (hμE v).2)
    (D.twisted_irreducible Q.1.val Q.1.2)
  refine ⟨⟨fun Q => (hf Q).choose, fun Q => (he Q).choose, ?_⟩⟩
  intro Q
  obtain ⟨hProj, hInc, hProjInf, hIncInf⟩ := adelicAutFactors K α
  refine ((he Q).choose_spec Θ D.hΘ D.hΘμ θ θInf (fun p => hProj (.inr p))
    (fun p => hInc (.inr p)) hProjInf hIncInf
    (Filter.Eventually.of_forall fun p => unitGalois_placeAut_mem_localIntegralFamily K L n σ (.inr p))
    ?_).some
  intro x hx
  simpa only [Q.2] using D.perm_spec Q.1 x hx

section Comparison

attribute [local instance] Classical.decEq

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  (s₀ : Finset Vf) (l : ℕ) (A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL)

set_option hygiene false in
local notation "bF" => archimedeanConvolutionValue K n mF A.lower
set_option hygiene false in
local notation "bE" => archimedeanConvolutionValue L n mL A.upper

/-- The ordinary and twisted sums for one matched test array are sums of
products of the fixed archimedean and local factors. Each summand may require
padding the given finite level by different integral indicators. -/
def CyclicScalarFactoredSpectralComparisonStatement : Prop :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
  GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
  IsCyclicAlgebra σ l → (∀ a, (mF a).IsHaarMeasure) → (∀ w, (mL w).IsHaarMeasure) →
  ∃ (hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
    (hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))))
    (hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F)
    (hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E)
    (s : Finset Vf), s₀ ⊆ s ∧
    ∃ H : CyclicLocalHaarData K L n,
      (∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
        H.upper (.inr p) = finiteWeilProductHaar K L n p) ∧
      (∀ a : InfinitePlace K, H.base (.inl a) = mF a ∧ H.upper (.inl a) = A.mWeil a) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (t : Finset Vf), s ⊆ t →
        ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
          let f₀ := fun p : t => baseSpectralFiniteTest K n p.1 (P.lower p)
          let φ₀ := fun p : t =>
            weilSpectralFiniteTest K L r p.1 (finiteWeilLocalTensorTest K L n t P.upper p)
          let weightF := fun Q : D.ordinary =>
            let R := C.lower Q
            let B := integratedIsometricAction μ∞F R.σ R.archNorm R.archMeas _ hbF
            let u := t ∪ R.exceptional
            let f : ∀ p : u, SchwartzBruhat (PlaceGroupPoints K G (.inr p.1)) :=
              padRestrictedFiniteTests K UF hUF f₀
            (R.scale : ℂ) * operatorTrace (E := R.H) B *
              ∏ p : u, Character.distribution (μF p.1) (R.ρ p.1) (R.admissible p.1) (f p)
          let weightE := fun Q : Fixed =>
            let R := C.upper Q
            let T := C.twist Q
            let B := integratedIsometricAction μ∞E R.σ R.archNorm R.archMeas _ hbE
            let u := t ∪ T.exceptional
            let φ : ∀ p : u, SchwartzBruhat (PlaceGroupPoints K W (.inr p.1)) :=
              padRestrictedFiniteTests K UE hUE φ₀
            T.scale * operatorTrace (E := R.H) (B ∘L T.AInf) *
              ∏ p : u, twistedDistribution (μE p.1) (R.ρ p.1) (R.admissible p.1) (T.A p.1).toLinearMap (φ p)
          ∃ X Y : ℂ, HasSum weightF X ∧ HasSum weightE Y ∧ Y = (c : ℂ) * X

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
set_option maxHeartbeats 11000000 in
theorem cyclicScalarFactoredSpectralComparison :
    CyclicScalarFactoredSpectralComparisonStatement K L r σ mF mL D C s₀ l A := by
  intro hGM hTF hσ hmF hmL
  let : IsAffine (W).X.left := factoredSpectralWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := factoredSpectralWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := factoredSpectralWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    factoredSpectralWeilUnimodular K L r
  let : ∀ v : Vf, TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) :=
    factoredSpectralWeilTD K L r
  let : ∀ p : Vf, (μE p).IsHaarMeasure := factoredSpectralWeilFiniteHaar K L r
  let : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  let : ∀ a, (mF a).IsHaarMeasure := hmF
  let : ∀ a, (mL a).IsHaarMeasure := hmL
  let : (m∞F).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K n mF
  let : (m∞E).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar L n mL
  have hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F :=
    ((measurePreserving_schemeArchimedeanCoordinates K G K n dF m∞F).integrable_comp_emb
      (dF).toHomeomorph.measurableEmbedding).2
      ((bF).continuous.integrable_of_hasCompactSupport (bF).hasCompactSupport)
  have hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E :=
    ((measurePreserving_schemeArchimedeanCoordinates K W L n dE m∞E).integrable_comp_emb
      (dE).toHomeomorph.measurableEmbedding).2
      ((bE).continuous.integrable_of_hasCompactSupport (bE).hasCompactSupport)
  let kF := archimedeanSmoothTensor (fun a => (A.lower a).value) (fun a => (A.lower a).value_smooth)
  let kE := archimedeanSmoothTensor (fun a => (A.upper a).value) (fun a => (A.upper a).value_smooth)
  have hBF (Q : D.ordinary) :
      IsTraceClass (integratedIsometricAction μ∞F (C.lower Q).σ (C.lower Q).archNorm
        (C.lower Q).archMeas _ hbF) := by
    let R := C.lower Q
    obtain ⟨j, -, hj⟩ := R.archOccurrence
    exact schemeArchimedeanTraceTransport K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF K n
      (GeneralLinearGroupPoints.adelicHomeomorph K n) dF m∞F R.σ R.archNorm R.archMeas
      (GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite K n)
      (generalLinearCuspidalArchimedeanTraceClass K r parabolicDynamic hGF Z zF hiF PUnit zIso hcF)
      R.archIrreducible ⟨j, hj⟩ kF hbF
  have hBE (Q : Fixed) :
      IsTraceClass (integratedIsometricAction μ∞E (C.upper Q).σ (C.upper Q).archNorm
        (C.upper Q).archMeas _ hbE) := by
    let R := C.upper Q
    obtain ⟨j, -, hj⟩ := R.archOccurrence
    exact schemeArchimedeanTraceTransport K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE L n
      (cyclicWeilAdelicHomeomorph K L r) dE m∞E R.σ R.archNorm R.archMeas
      (cyclicWeilAdelicHomeomorph_ofInfinite K L r)
      (weilGeneralLinearCuspidalArchimedeanTraceClass K r L parabolicDynamic hGE Z zE hiE PUnit zIso hcE)
      R.archIrreducible ⟨j, hj⟩ kE hbE
  let hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))) :=
    isCompact_glIntegralSubgroup K n
  let hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))) :=
    isCompact_localIntegralSubgroup K L n
  obtain ⟨s, hs, H, hFin, hInf, c, hc, hcomp⟩ :=
    cyclicScalarCuspidalSpectralComparison K L r σ s₀ l A D hGM hTF hσ hmF hmL
  refine ⟨hUF, hUE, hbF, hbE, s, hs, H, hFin, hInf, c, hc, ?_⟩
  intro t ht P f₀ φ₀ weightF weightE
  obtain ⟨hφ, hf, hRF, hRE, hSumF, hSumE, hEqual⟩ := hcomp t ht P
  refine ⟨_, _, ?_, ?_, hEqual⟩
  · refine hSumF.congr_fun fun Q => ?_
    symm
    let R := C.lower Q
    let u := t ∪ R.exceptional
    let f : ∀ p : u, SchwartzBruhat (PlaceGroupPoints K G (.inr p.1)) :=
      padRestrictedFiniteTests K UF hUF f₀
    have heq := (restrictedSpectralTest_pad K UF hUF (s := t) (t := u) Finset.subset_union_left
      ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) f₀).trans
      (baseRestrictedSpectralTest K t n bF P.lower).symm
    have hfp : Integrable (restrictedSpectralTest K u UF ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) f) νF :=
      heq.symm ▸ hf
    have hR : Q.val.orthogonalProjectionOnto ∘L
        fullAEL2CuspidalIntegratedAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF νF _ hfp ∘L
          Q.val.subtypeL =
        Q.val.orthogonalProjectionOnto ∘L
          fullAEL2CuspidalIntegratedAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF νF _ hf ∘L
            Q.val.subtypeL := by
      congr 3
    exact (congrArg (operatorTrace (E := Q.val)) hR.symm).trans
      (R.trace_eq u Finset.subset_union_right _ hbF (hBF Q) f hfp (by simpa only [hR] using hRF Q))
  · refine hSumE.congr_fun fun Q => ?_
    symm
    let R := C.upper Q
    let T := C.twist Q
    let u := t ∪ T.exceptional
    let φ : ∀ p : u, SchwartzBruhat (PlaceGroupPoints K W (.inr p.1)) :=
      padRestrictedFiniteTests K UE hUE φ₀
    have heq := (restrictedSpectralTest_pad K UE hUE (s := t) (t := u) Finset.subset_union_left
      ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) φ₀).trans
      (cyclicRestrictedSpectralTest K t L r bE P.upper).symm
    have hφp : Integrable (restrictedSpectralTest K u UE ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) φ) νE :=
      heq.symm ▸ hφ
    have hR : haarQuotientL2IntegratedAction K W Z zE hiE PUnit zIso hcE νE _ hφp =
        haarQuotientL2IntegratedAction K W Z zE hiE PUnit zIso hcE νE _ hφ := by
      congr 1
    rw [← hR]
    exact T.trace_eq u Finset.subset_union_right _ hbE (hBE Q) φ hφp (by simpa only [hR] using hRE Q.1)

end Comparison

end Langlands.TraceFormula
