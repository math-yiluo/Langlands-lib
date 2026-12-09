import Langlands.BaseChange.CyclicInductionInertAuxiliaryCompletionTest
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalTest
import Langlands.TraceFormula.UnramifiedUnitConcordanceAtLevel
import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters

/-! # Global nonzero cuspidal tests with inert cyclic-induction factors -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.TraceFormula

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory NumberField IsDedekindDomain
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic.GroupSchemeFunctions Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.HarmonicAnalysis
open Langlands.JacquetLanglands Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj NumberField FiniteExtension PlaceCompletion

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private local instance (R : Type*) [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _

private local instance (R : Type*) [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance {K : Type u} [Field K] [NumberField K] (p : Global.FinitePlace K) :
    ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel

private local instance {K : Type u} [Field K] [NumberField K] (p : Global.FinitePlace K) :
    IsNonarchimedeanLocalField (p.adicCompletion K) := (CompletionPadic.topologicalData p).localField

private local instance (L : Type u) [Field L] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of L)

private local instance (L : Type u) [Field L] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of L)

/-- An open nonvanishing window for an ordinary local test at a finite completion. -/
abbrev HasOrdinaryOrbitalNonvanishingWindow {L : Type u} [Field L] [NumberField L]
    {n : ℕ} {w : Global.FinitePlace L} (f : SchwartzBruhat (FiniteLocalGL L n w)) : Prop :=
  ∃ U : Set (FiniteLocalGL L n w), IsOpen U ∧ U.Nonempty ∧
    ∀ g ∈ U, ∀ (μ₀ : Measure (FiniteLocalGL L n w)) [μ₀.IsHaarMeasure]
      (μg : Measure (glCentralizer g)) [μg.IsHaarMeasure] [μg.IsMulRightInvariant]
      (νg : Measure (LeftQuotient (glCentralizer g))),
      IsCompatible (glCentralizer g) μ₀ μg νg → orbitalIntegral g νg f ≠ 0

/-- A global tensor test has nonzero trace and cuspidal image on the quotient
by the positive scalar torus. -/
def HasNonzeroCuspidalGlobalTestTrace (L : Type u) [Field L] [NumberField L] (r : ℕ)
    (S : Finset (Global.FinitePlace L))
    (f : ∀ w : Global.FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) w))
    (a : ArchimedeanGL.SmoothCompactKernel L (r + 1)) : Prop :=
  let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of L)
  let T := Gm (Spec (CommRingCat.of L))
  let i : T.toGrp ⟶ G := GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of L)
  have hG := GroupScheme.isConnectedReductive_generalLinear L (Fin (r + 1))
  haveI : Nonempty (Fin (r + 1)) := ⟨⟨0, Nat.succ_pos r⟩⟩
  have hs := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent (n := Fin (r + 1)) L
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs
  haveI := hs.finiteIndex_range_characterRestrict hG
  haveI := normOneHaarRightInvariant L G hG.smooth hG.connectedSpace
  let e := splitTorus.gmIso (Spec (CommRingCat.of L))
  ∃ h : Integrable (GlobalizationTensor.fullTest L (r + 1) S f a)
      (Measure.haar : Measure (AdelicGroupPoints L G)),
    let A := haarQuotientL2IntegratedAction L G T i hi PUnit e hs.isCentralSplitTorus.2 Measure.haar _ h
    IsTraceClass A ∧
    (∀ x, A x ∈ fullAEL2CuspidalSubmodule L G parabolicDynamic hG T i hi PUnit e
      hs.isCentralSplitTorus.2) ∧ operatorTrace A ≠ 0

section Cyclic

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

set_option hygiene false in local notation "D[" p "]" => LocalBaseChangeAlgebra K L (.inr p)

private local instance (p : Global.FinitePlace K) : Algebra (p.adicCompletion K) D[p] :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)

set_option backward.isDefEq.respectTransparency false in
/-- A factor at the unique place above `p` comes from an elliptically supported
compact matching pair with vanishing constant terms. -/
def IsCyclicInductionAuxiliaryFactor {m d : ℕ} (p : Global.FinitePlace K)
    (w : FinitePlacesAbove L p) (hw : ∀ q : FinitePlacesAbove L p, q = w)
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (σ : L ≃ₐ[K] L) (e₀ : L)
    (μG : Measure (FiniteLocalGL K (m * d) p)) (μW : Measure (FiniteLocalGL L m w.1))
    (fW : SchwartzBruhat (FiniteLocalGL L m w.1)) : Prop :=
  let eH := uniquePlaceTensorGeneralLinearEquiv p w hw m
  let restrictScalars := algebraRestrictionEmbedding (show Module.Basis (Fin d) (p.adicCompletion K) D[p] from
    b.baseChange (p.adicCompletion K)) m
  ∃ (φ : SchwartzBruhat (FiniteLocalGL K (m * d) p)) (f : SchwartzBruhat (GeneralLinear m D[p])),
    fW = Hecke.TestFunction.pullback eH.symm.toHomeomorph f ∧
    HasVanishingConstantTerms (φ : _ → ℂ) ∧ HasVanishingConstantTerms (f : _ → ℂ) ∧
    HasVanishingConstantTerms (fW : _ → ℂ) ∧
    (∀ g, φ g ≠ 0 → IsRegularElliptic g) ∧ (∀ h, f h ≠ 0 → IsRegularElliptic (restrictScalars h)) ∧
    AreWeightedTransferMatching restrictScalars
      ((cyclicInductionPlaceCharacter χ hχ (.inr p)).comp GeneralLinear.determinant)
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr p)) μG (μW.map eH.symm) φ f

omit [NumberField K] [FiniteDimensional K L] in
/-- A prime extension of the base prime ideal has a single place above it. -/
theorem uniquePlaceAbove_of_prime (p : Global.FinitePlace K)
    (hp : (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal).IsPrime)
    (w : FinitePlacesAbove L p) : ∀ q : FinitePlacesAbove L p, q = w := by
  have hmax := hp.isMaximal (Ideal.map_ne_bot_of_ne_bot p.ne_bot)
  have heq (q : FinitePlacesAbove L p) :
      Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal = q.1.asIdeal := by
    let := q.2
    apply hmax.eq_of_le q.1.isPrime.ne_top
    exact Ideal.map_le_iff_le_comap.mpr (Ideal.over_def (A := 𝓞 K) q.1.asIdeal p.asIdeal).le
  intro q
  exact Subtype.ext (HeightOneSpectrum.ext ((heq q).symm.trans (heq w)))

omit [NumberField K] [FiniteDimensional K L] in
private theorem upperPlaces_ne {p q : Global.FinitePlace K} (hpq : p ≠ q)
    (w : FinitePlacesAbove L p) (w' : FinitePlacesAbove L q) : w.1 ≠ w'.1 := by
  intro h
  let := w.2
  let := w'.2
  apply hpq
  apply HeightOneSpectrum.ext
  rw [Ideal.over_def (A := 𝓞 K) w.1.asIdeal p.asIdeal,
    Ideal.over_def (A := 𝓞 K) w'.1.asIdeal q.asIdeal, h]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_auxiliaryFactor {r d : ℕ} (p : Global.FinitePlace K)
    (w : FinitePlacesAbove L p) (hw : ∀ q : FinitePlacesAbove L p, q = w)
    (he : w.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχnorm : χ.HasNormKernel L) (σ : L ≃ₐ[K] L) (hσ : IsCyclicAlgebra σ d)
    (e₀ : L) (he₀ : e₀ ≠ 0) (hEig : σ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀)
    (μG : Measure (FiniteLocalGL K ((r + 1) * d) p)) [μG.IsHaarMeasure]
    (μW : Measure (FiniteLocalGL L (r + 1) w.1)) [μW.IsHaarMeasure] :
    ∃ fW : SchwartzBruhat (FiniteLocalGL L (r + 1) w.1),
      HasOrdinaryOrbitalNonvanishingWindow fW ∧ HasVanishingConstantTerms (fW : _ → ℂ) ∧
      IsCyclicInductionAuxiliaryFactor p w hw b χ hχ σ e₀ μG μW fW := by
  obtain ⟨φ, f, hφCT, hfCT, hfWCT, hφell, hfell, hmatch, U, hUo, hUne, hU⟩ :=
    cyclicInductionInertAuxiliaryCompletionTest p w hw he (Nat.succ_pos r)
      b χ hχ hχnorm σ hσ e₀ he₀ hEig μG μW
  exact ⟨_, ⟨U, hUo, hUne, fun g hg => (hU g hg).2⟩, hfWCT,
    φ, f, rfl, hφCT, hfCT, hfWCT, hφell, hfell, hmatch⟩

set_option backward.isDefEq.respectTransparency false in
/-- Choose two unramified inert places outside `B` and globalize the test at `w₀`
with compact matching factors at their unique upper places. -/
def CyclicInductionAuxiliaryGlobalTestStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r d : ℕ)
    (σ : L ≃ₐ[K] L) (_ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) K L)
    (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (_ : χ.HasNormKernel L)
    (e₀ : L) (_ : e₀ ≠ 0) (_ : σ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀)
    (_ : ∀ B : Finset (Global.FinitePlace K), ∃ p : Global.FinitePlace K,
      p ∉ B ∧ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal).IsPrime)
    (B : Finset (Global.FinitePlace K)) (p₀ : Global.FinitePlace K) (w₀ : FinitePlacesAbove L p₀)
    (f₀ : SchwartzBruhat (FiniteLocalGL L (r + 1) w₀.1)) (_ : HasOrdinaryOrbitalNonvanishingWindow f₀)
    (μG : ∀ p : Global.FinitePlace K, Measure (FiniteLocalGL K ((r + 1) * d) p))
    [∀ p, (μG p).IsHaarMeasure]
    (μH : ∀ w : Global.FinitePlace L, Measure (FiniteLocalGL L (r + 1) w)) [∀ w, (μH w).IsHaarMeasure],
    ∃ (p₁ p₂ : Global.FinitePlace K) (w₁ : FinitePlacesAbove L p₁) (w₂ : FinitePlacesAbove L p₂)
      (hw₁ : ∀ w : FinitePlacesAbove L p₁, w = w₁) (hw₂ : ∀ w : FinitePlacesAbove L p₂, w = w₂)
      (S : Finset (Global.FinitePlace L))
      (f : ∀ w : Global.FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) w))
      (a : ArchimedeanGL.SmoothCompactKernel L (r + 1)),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧ p₁ ∉ B ∧ p₂ ∉ B ∧
      w₁.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w₂.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      w₀.1 ∈ S ∧ w₁.1 ∈ S ∧ w₂.1 ∈ S ∧ f w₀.1 = f₀ ∧
      IsCyclicInductionAuxiliaryFactor p₁ w₁ hw₁ b χ hχ σ e₀ (μG p₁) (μH w₁.1) (f w₁.1) ∧
      IsCyclicInductionAuxiliaryFactor p₂ w₂ hw₂ b χ hχ σ e₀ (μG p₂) (μH w₂.1) (f w₂.1) ∧
      HasNonzeroCuspidalGlobalTestTrace L r S f a

set_option backward.isDefEq.respectTransparency false in
/-- Choose two unramified inert places outside `B` and globalize the test at `w₀`
with compact matching factors at their unique upper places and an archimedean kernel
from a prescribed class `P`: it suffices that for every point of `GL_{r+1}(L_∞)` some
kernel in `P` takes nonnegative real values and has positive real part there. -/
def CyclicInductionAuxiliaryKernelGlobalTestStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r d : ℕ)
    (σ : L ≃ₐ[K] L) (_ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) K L)
    (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (_ : χ.HasNormKernel L)
    (e₀ : L) (_ : e₀ ≠ 0) (_ : σ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀)
    (_ : ∀ B : Finset (Global.FinitePlace K), ∃ p : Global.FinitePlace K,
      p ∉ B ∧ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal).IsPrime)
    (B : Finset (Global.FinitePlace K)) (p₀ : Global.FinitePlace K) (w₀ : FinitePlacesAbove L p₀)
    (f₀ : SchwartzBruhat (FiniteLocalGL L (r + 1) w₀.1)) (_ : HasOrdinaryOrbitalNonvanishingWindow f₀)
    (μG : ∀ p : Global.FinitePlace K, Measure (FiniteLocalGL K ((r + 1) * d) p))
    [∀ p, (μG p).IsHaarMeasure]
    (μH : ∀ w : Global.FinitePlace L, Measure (FiniteLocalGL L (r + 1) w)) [∀ w, (μH w).IsHaarMeasure]
    (P : ArchimedeanGL.SmoothCompactKernel L (r + 1) → Prop)
    (_ : ∀ g₀ : InfiniteAdelicGL L (r + 1), ∃ a : ArchimedeanGL.SmoothCompactKernel L (r + 1),
      P a ∧ (∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap L (r + 1) a g)) ∧
        0 < (ArchimedeanGL.kernelToContinuousMap L (r + 1) a g₀).re),
    ∃ (p₁ p₂ : Global.FinitePlace K) (w₁ : FinitePlacesAbove L p₁) (w₂ : FinitePlacesAbove L p₂)
      (hw₁ : ∀ w : FinitePlacesAbove L p₁, w = w₁) (hw₂ : ∀ w : FinitePlacesAbove L p₂, w = w₂)
      (S : Finset (Global.FinitePlace L))
      (f : ∀ w : Global.FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) w))
      (a : ArchimedeanGL.SmoothCompactKernel L (r + 1)),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧ p₁ ∉ B ∧ p₂ ∉ B ∧
      w₁.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w₂.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      w₀.1 ∈ S ∧ w₁.1 ∈ S ∧ w₂.1 ∈ S ∧ f w₀.1 = f₀ ∧
      IsCyclicInductionAuxiliaryFactor p₁ w₁ hw₁ b χ hχ σ e₀ (μG p₁) (μH w₁.1) (f w₁.1) ∧
      IsCyclicInductionAuxiliaryFactor p₂ w₂ hw₂ b χ hχ σ e₀ (μG p₂) (μH w₂.1) (f w₂.1) ∧
      P a ∧ HasNonzeroCuspidalGlobalTestTrace L r S f a

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the three-place globalization to the distinguished test, the upper
members of the inert matching pairs and the kernel class `P`. -/
theorem cyclicInductionAuxiliaryKernelGlobalTest :
    CyclicInductionAuxiliaryKernelGlobalTestStatement.{u} := by
  intro K L _ _ _ _ _ _ r d σ hσ b χ hχ hχnorm e₀ he₀ hEig hInert B p₀ w₀ f₀ hU₀ μG _ μH _ P hP
  classical
  let B₀ := insert p₀ B
  obtain ⟨p₁, hp₁, hp₁prime⟩ := hInert (B₀ ∪ ramifiedFinitePlaces K L)
  obtain ⟨p₂, hp₂, hp₂prime⟩ := hInert (insert p₁ B₀ ∪ ramifiedFinitePlaces K L)
  have hp₁B := fun h : p₁ ∈ B₀ => hp₁ (Finset.mem_union_left _ h)
  have hp₂B := fun h : p₂ ∈ insert p₁ B₀ => hp₂ (Finset.mem_union_left _ h)
  have h01 : p₀ ≠ p₁ := fun h => hp₁B (h ▸ Finset.mem_insert_self _ _)
  have h02 : p₀ ≠ p₂ := fun h => hp₂B (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
  have h12 : p₁ ≠ p₂ := fun h => hp₂B (h ▸ Finset.mem_insert_self _ _)
  let w₁ := placeAbove L p₁
  let w₂ := placeAbove L p₂
  have hw₁ := uniquePlaceAbove_of_prime p₁ hp₁prime w₁
  have hw₂ := uniquePlaceAbove_of_prime p₂ hp₂prime w₂
  have he₁ := ramificationIdx_eq_one_of_notMem_union_ramified K L B₀ p₁ hp₁ w₁
  have he₂ := ramificationIdx_eq_one_of_notMem_union_ramified K L (insert p₁ B₀) p₂ hp₂ w₂
  have hw01 := upperPlaces_ne h01 w₀ w₁
  have hw02 := upperPlaces_ne h02 w₀ w₂
  have hw12 := upperPlaces_ne h12 w₁ w₂
  obtain ⟨f₁, hU₁, hcusp₁, hm₁⟩ := exists_auxiliaryFactor p₁ w₁ hw₁ he₁ b χ hχ hχnorm σ hσ
    e₀ he₀ hEig (μG p₁) (μH w₁.1)
  obtain ⟨f₂, hU₂, -, hm₂⟩ := exists_auxiliaryFactor p₂ w₂ hw₂ he₂ b χ hχ hχnorm σ hσ
    e₀ he₀ hEig (μG p₂) (μH w₂.1)
  let Φ : ∀ w : Global.FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) w) :=
    Function.update (Function.update (Function.update (fun _ => 0) w₂.1 f₂) w₁.1 f₁) w₀.1 f₀
  have hΦ₀ : Φ w₀.1 = f₀ := Function.update_self _ _ _
  have hΦ₁ : Φ w₁.1 = f₁ :=
    (Function.update_of_ne hw01.symm _ _).trans (Function.update_self _ _ _)
  have hΦ₂ : Φ w₂.1 = f₂ :=
    ((Function.update_of_ne hw02.symm _ _).trans (Function.update_of_ne hw12.symm _ _)).trans
      (Function.update_self _ _ _)
  have hcuspΦ : HasVanishingConstantTerms (Φ w₁.1 : _ → ℂ) := hΦ₁ ▸ hcusp₁
  let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of L)
  let T := Gm (Spec (CommRingCat.of L))
  let i : T.toGrp ⟶ G := GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of L)
  have hG := GroupScheme.isConnectedReductive_generalLinear L (Fin (r + 1))
  let : Nonempty (Fin (r + 1)) := ⟨⟨0, Nat.succ_pos r⟩⟩
  have hs := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent (n := Fin (r + 1)) L
  have hi : Function.Injective (characterRestrict i) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs
  let : (characterRestrict i).range.FiniteIndex := hs.finiteIndex_range_characterRestrict hG
  let : (Measure.haar : Measure (normOneSubgroup L G)).IsMulRightInvariant :=
    normOneHaarRightInvariant L G hG.smooth hG.connectedSpace
  let e := splitTorus.gmIso (Spec (CommRingCat.of L))
  have hc : IsCentral i := hs.isCentralSplitTorus.2
  let : ∀ w : Global.FinitePlace L, T2Space (FiniteLocalGL L (r + 1) w) := fun w =>
    LocalFieldTopology.generalLinear_t2Space (w.adicCompletion L) (r + 1)
  let : ∀ w : Global.FinitePlace L, LocallyCompactSpace (FiniteLocalGL L (r + 1) w) := fun w =>
    LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion L) (r + 1)
  let : ∀ w : Global.FinitePlace L, TotallyDisconnectedSpace (FiniteLocalGL L (r + 1) w) := fun w =>
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion L) (r + 1)
  obtain ⟨S, f, a, h0S, h1S, h2S, hF₀, hF₁, hF₂, haP, hint, hTC, hcusp, htrace⟩ :=
    exists_globalTest_trace_ne_zero_of_kernels L r parabolicDynamic hG T i hi PUnit e hc
      w₀.1 w₁.1 w₂.1 hw01 hw02 hw12 Φ hcuspΦ (by
        rintro w (rfl | rfl | rfl)
        · rw [hΦ₀]
          exact hU₀
        · rw [hΦ₁]
          exact hU₁
        · rw [hΦ₂]
          exact hU₂) P hP
  refine ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, S, f, a, h01, h02, h12,
    fun h => hp₁B (Finset.mem_insert_of_mem h),
    fun h => hp₂B (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)),
    he₁, he₂, h0S, h1S, h2S, hF₀.trans hΦ₀, ?_, ?_, haP, ⟨hint, hTC, hcusp, htrace⟩⟩
  · rwa [hF₁, hΦ₁]
  · rwa [hF₂, hΦ₂]

/-- Apply the kernel-class globalization with all smooth compactly supported kernels. -/
theorem cyclicInductionAuxiliaryGlobalTest : CyclicInductionAuxiliaryGlobalTestStatement.{u} := by
  intro K L _ _ _ _ _ _ r d σ hσ b χ hχ hχnorm e₀ he₀ hEig hInert B p₀ w₀ f₀ hU₀ μG _ μH _
  obtain ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, S, f, a, h01, h02, h12, hp₁, hp₂, he₁, he₂, h0S, h1S, h2S,
      hf₀, hm₁, hm₂, -, htrace⟩ :=
    cyclicInductionAuxiliaryKernelGlobalTest K L r d σ hσ b χ hχ hχnorm e₀ he₀ hEig hInert B p₀ w₀
      f₀ hU₀ μG μH (fun _ => True) fun g₀ => by
        obtain ⟨a, ha_nn, ha_pos⟩ := exists_nonneg_kernel_pos L (r + 1) g₀
        exact ⟨a, trivial, ha_nn, ha_pos⟩
  exact ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, S, f, a, h01, h02, h12, hp₁, hp₂, he₁, he₂, h0S, h1S, h2S,
    hf₀, hm₁, hm₂, htrace⟩

end Cyclic

end Langlands.TraceFormula
