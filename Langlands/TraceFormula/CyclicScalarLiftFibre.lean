import Langlands.TraceFormula.CyclicScalarLowerFibreComparison
import Langlands.TraceFormula.CyclicScalarLowerFibreWeights
import Langlands.TraceFormula.CyclicScalarSummandCharacterData
import Langlands.TraceFormula.CyclicScalarUpperTwistedSatakeLabel
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.BaseChange.FundamentalLemma

/-! # The single upper summand on the fibre of a lower cusp -/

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
open scoped CompactlySupported CategoryTheory.MonObj BigOperators TensorProduct

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance liftFibreBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance liftFibreBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance liftFibreMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance liftFibreMatrixBorel {R : Type*} [CommRing R]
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

private local instance liftFibreBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance liftFibreWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance liftFibreWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance liftFibreWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance liftFibreBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance liftFibreWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem liftFibreWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => liftFibreWeilCentral K L r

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

private local instance liftFibreMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance liftFibreMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance liftFibreBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance liftFibreBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance liftFibreWeilLC (v : Vf) :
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

private local instance liftFibreWeilTD (v : Vf) :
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

private local instance liftFibreBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance liftFibreWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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

private local instance liftFibreBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance liftFibreWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

section LowerFibre

attribute [local instance] Classical.decEq

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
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

/-- The selected lower cusp has a unique matching upper summand when a single matched norm test
has a nonzero finite product and the archimedean factors are positive at the selected index. -/
def CyclicScalarLiftFibreStatement
    (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (r : ℕ) (σ : L ≃ₐ[K] L)
    (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
    (D : CyclicScalarCuspidalSpectra K L r σ) [CompactSpace (AdeleQuotient K)]
    [CompactSpace (AdeleQuotient L)] (C : CyclicScalarFactoredSpectra K L r σ mF mL D) (l : ℕ)
    (A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL)
    (hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
    (hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))))
    (hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F)
    (hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E) (H : CyclicLocalHaarData K L n)
    (s : Finset Vf) (c : ℝ) (Q₀ : D.ordinary) : Prop :=
  IsCyclicAlgebra σ l → CyclicFiniteHaarNormalization K L r H → 0 < c →
  (∀ p : Tail, ∀ q : FinitePlacesAbove L p.1, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
  (∀ t : Finset Vf, s ⊆ t → ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
    ∃ X Y : ℂ, HasSum (cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P) X ∧
      HasSum (cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t P) Y ∧ Y = (c : ℂ) * X) →
  Q₀ ∈ SF →
  (∀ Q : D.ordinary, ∃ y : ℝ, 0 ≤ y ∧
    operatorTrace (E := (C.lower Q).H) (integratedIsometricAction μ∞F (C.lower Q).σ
      (C.lower Q).archNorm (C.lower Q).archMeas _ hbF) = y) →
  operatorTrace (E := (C.lower Q₀).H) (integratedIsometricAction μ∞F (C.lower Q₀).σ
    (C.lower Q₀).archNorm (C.lower Q₀).archMeas _ hbF) ≠ 0 →
  ∀ (P₀ : CyclicMatchedFiniteTests K L r σ l H s),
    (∀ (p : s) (g : FiniteLocalGL K n p.1), P₀.lower p g ≠ 0 →
      GeneralLinear.determinant g ∈ (Units.map (Algebra.norm (p.1.adicCompletion K) :
        (p.1.adicCompletion K ⊗[K] L) →* p.1.adicCompletion K)).range) →
    cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H s P₀ Q₀ ≠ 0 →
    ∃ (Q : Fixed) (χF : ∀ p : Tail, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ)
      (b : ∀ (p : Tail) (q : FinitePlacesAbove L p.1),
        UHA[p, q] →ₐ[ℂ] SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
      (∀ (p : Tail) (q : FinitePlacesAbove L p.1),
        IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1) (towerPadicField p.1 q.1)
          (q.1.asIdeal.inertiaDeg (𝓞 K)) r (b p q)) ∧
      (∀ (p : Tail) (h : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
        DF[Q₀] p.1 (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r h)) =
          DF[Q₀] p.1 (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) * χF p h) ∧
      (∀ p : Tail, IsUpperTwistedSphericalCharacter K L r σ mF mL D C Q p.1
        (fun q => (χF p).comp (b p q))) ∧
      ∃ k : ℂ, k ≠ 0 ∧ ∀ P : CyclicMatchedFiniteTests K L r σ l H s,
        (∀ (p : s) (g : FiniteLocalGL K n p.1), P.lower p g ≠ 0 →
          GeneralLinear.determinant g ∈ (Units.map (Algebra.norm (p.1.adicCompletion K) :
            (p.1.adicCompletion K ⊗[K] L) →* p.1.adicCompletion K)).range) →
        cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s P Q =
          k * cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s P Q₀

set_option maxHeartbeats 14000000 in
/-- Separation, nonvanishing of the ordinary fibre, and uniqueness on the upper side give a
single twisted index. The ordinary finite product is common to its entire fibre. -/
theorem cyclicScalarLiftFibre (Q₀ : D.ordinary) :
    CyclicScalarLiftFibreStatement K L r σ mF mL D C l A hUF hUE hbF hbE H s c Q₀ := by
  classical
  intro hσ hvol hc hram hComp hQ₀ harch harch₀ P₀ hnorm₀ hfin
  have hbex (p : Tail) (q : FinitePlacesAbove L p.1) :
      ∃ b : UHA[p, q] →ₐ[ℂ] SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r,
        q.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
        IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1) (towerPadicField p.1 q.1)
          (q.1.asIdeal.inertiaDeg (𝓞 K)) r b := by
    obtain ⟨b, hb⟩ := (unramifiedBaseChangeHom (CompletionPadic.residuePrime p.1)
      (CompletionPadic.padicField p.1) (towerPadicField p.1 q.1) (q.1.asIdeal.inertiaDeg (𝓞 K)) r).exists
    exact ⟨b, hram p q, hb⟩
  choose b hb using hbex
  obtain ⟨χU, χF, _, _, _, ⟨hχU, hU0, hχF, hF0, hUb, hFb, hUs, hFs⟩, _⟩ :=
    cyclicScalarSummandCharacterData.{u,u} K L r σ mF mL D C hUF hUE s P₀.lowerCuspidalPlace
  obtain ⟨Sr, Pr, _, _, hloc, htrace, hsat⟩ :=
    cyclicScalarLowerSummandPresentations.{u,u} K L r σ mF mL D C
  let j₀ : SF := ⟨Q₀, hQ₀⟩
  let UFib := {i : SU // ∀ p q, χU i p q = (χF j₀ p).comp (b p q)}
  let LFib := {j : SF // ∀ p q, (χF j p).comp (b p q) = (χF j₀ p).comp (b p q)}
  let embed : LFib → D.ordinary := fun j => j.1.1
  let jref : LFib := ⟨j₀, fun _ _ => rfl⟩
  let wF := fun P : CyclicMatchedFiniteTests K L r σ l H s =>
    cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s P
  let wE := fun P : CyclicMatchedFiniteTests K L r σ l H s =>
    cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s P
  let finF := fun P : CyclicMatchedFiniteTests K L r σ l H s =>
    cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H s P Q₀
  let NormTests := fun P : CyclicMatchedFiniteTests K L r σ l H s =>
    ∀ (p : s) (g : FiniteLocalGL K n p.1), P.lower p g ≠ 0 →
      GeneralLinear.determinant g ∈ (Units.map (Algebra.norm (p.1.adicCompletion K) :
        (p.1.adicCompletion K ⊗[K] L) →* p.1.adicCompletion K)).range
  have hsep (P : CyclicMatchedFiniteTests K L r σ l H s) :
      (∑' i : UFib, wE P i.1.1) = (c : ℂ) * ∑' j : LFib, wF P (embed j) :=
    cyclicScalarLowerFibreComparison K L r σ mF mL D C l A hUF hUE hbF hbE H s c
      fundamentalLemma hσ hvol hComp b hb χU χF hχU hU0 hχF hF0 hUb hFb hUs hFs P j₀
  have hsame (j : LFib) : Unramified.SpectralSystem.SameResidueDegreePowers L
      (Pr (embed j)).spectralSystem (Pr Q₀).spectralSystem :=
    sameResidueDegreePowers_of_lowerFibre K L r σ mF mL D C hUF s Sr Pr hsat b hb χF hχF j.1 j₀ j.2
  obtain ⟨x, y, hsum, _, _⟩ := hComp s (subset_refl _) P₀
  have hsum' : Summable fun j : LFib => wF P₀ (embed j) :=
    hsum.summable.comp_injective (fun a b hab => Subtype.ext (Subtype.ext hab))
  have hnonzero : (∑' j : LFib, wF P₀ (embed j)) ≠ 0 :=
    tsum_cyclicScalarLowerWeight_ne_zero K L r σ mF mL D C l A hUF hbF H hσ Sr Pr
      hloc htrace s P₀ (fun p hp => hram ⟨p,hp⟩) (fun p hp => hnorm₀ ⟨p,hp⟩)
      embed jref hsame hfin harch harch₀ hsum'
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hnonempty : Nonempty UFib := by
    by_contra hn
    let : IsEmpty UFib := not_nonempty_iff.mp hn
    exact mul_ne_zero hc' hnonzero ((hsep P₀).symm.trans tsum_empty)
  obtain ⟨i₀⟩ := hnonempty
  have htw (i : UFib) (p : Tail) :
      IsUpperTwistedSphericalCharacter K L r σ mF mL D C i.1.1 p.1 (χU i.1 p) :=
    ⟨i.1.2 p.1 p.2, hχU i.1 p⟩
  have huniq (i : UFib) : i = i₀ := by
    apply Subtype.ext
    apply Subtype.ext
    exact cyclicScalarUpperTwistedSummandUniqueness K L r σ mF mL D C
      ((Langlands.Automorphic.Unramified.cuspidalSpectralRigidity.{u,u}).2.2 L)
      i.1.1 i₀.1.1 s (χU i.1) (χU i₀.1) (htw i) (htw i₀)
      (fun p q => (i.2 p q).trans (i₀.2 p q).symm)
  let arch (Q : D.ordinary) : ℂ := ((C.lower Q).scale : ℂ) *
    operatorTrace (E := (C.lower Q).H) (integratedIsometricAction μ∞F (C.lower Q).σ
      (C.lower Q).archNorm (C.lower Q).archMeas _ hbF)
  have hFactor (P : CyclicMatchedFiniteTests K L r σ l H s) (hnorm : NormTests P) (j : LFib) :
      wF P (embed j) = arch (embed j) * finF P := by
    change cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s P (embed j) = _
    rw [cyclicScalarLowerWeight_eq]
    congr 1
    exact cyclicScalarLowerFiniteProduct_eq K L r σ mF mL D C l hUF H s P Q₀ (embed j)
      (fun p hp => lower_distribution_eq_of_sameResidueDegreePowers K L r σ mF mL D C l hσ
        Sr Pr hloc htrace Q₀ (embed j) (hsame j) p _ (hnorm ⟨p, hp⟩))
      (fun p hp => lower_unitTrace_eq_of_sameResidueDegreePowers K L r σ mF mL D C l hUF hσ
        Sr Pr hloc htrace Q₀ (embed j) (hsame j) p (hram ⟨p, hp⟩))
  have hsum_eq (P : CyclicMatchedFiniteTests K L r σ l H s) (hnorm : NormTests P) :
      (∑' j : LFib, wF P (embed j)) = (∑' j : LFib, arch (embed j)) * finF P := by
    simp_rw [hFactor P hnorm, tsum_mul_right]
  have hKA : (∑' j : LFib, arch (embed j)) ≠ 0 := by
    intro h
    exact hnonzero (by rw [hsum_eq P₀ hnorm₀, h, zero_mul])
  have hA₀ : arch Q₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (C.lower Q₀).scale_pos.ne') harch₀
  let k := (c : ℂ) * (∑' j : LFib, arch (embed j)) / arch Q₀
  refine ⟨i₀.1.1, χF j₀, b, fun p q => (hb p q).2, hχF j₀, ?_,
    k, div_ne_zero (mul_ne_zero hc' hKA) hA₀, ?_⟩
  · intro p
    have he : χU i₀.1 p = fun q => (χF j₀ p).comp (b p q) := funext (i₀.2 p)
    exact he ▸ htw i₀ p
  · intro P hnorm
    have hsingle : (∑' i : UFib, wE P i.1.1) = wE P i₀.1.1 :=
      tsum_eq_single i₀ (fun i hi => (hi (huniq i)).elim)
    change wE P i₀.1.1 = k * wF P Q₀
    rw [← hsingle, hsep, hsum_eq P hnorm, hFactor P hnorm jref]
    change (c : ℂ) * ((∑' j : LFib, arch (embed j)) * finF P) =
      k * (arch Q₀ * finF P)
    dsimp only [k]
    rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hA₀]

end LowerFibre
end Langlands.TraceFormula
