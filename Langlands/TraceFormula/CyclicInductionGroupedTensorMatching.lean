import Langlands.TraceFormula.AdelicFactorizationAssembly
import Langlands.TraceFormula.CyclicInductionUniformGeometricComparison
import Langlands.TraceFormula.BaseChangeLocalTensorTest
import Langlands.BaseChange.CyclicInductionArchimedeanKernel

/-!
# Cyclic induction matching for grouped adelic tensors

An upper test can factor over the base field's infinite places, with each factor
on the full local scalar extension. At the finite places it can be expressed
as a sum of tensors over the upper field. The finite product identity and local
matching then give matching on the whole adelic tests.
-/

noncomputable section

universe u uι

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.BaseChange
open Langlands.Hecke Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

open GlobalizationTensor
open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

set_option hygiene false in
local notation "Wₘ" => cyclicWeilGroup K L m

set_option hygiene false in
local notation "Gₘₗ" => cyclicBaseGroup K (m * l)

set_option hygiene false in
local notation "emb[" i "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin l) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
    b.baseChange (placeCompletion K i)) m

set_option hygiene false in
local notation "ωloc[" i "]" => ω.comp ((AdelicGroupPoints.ofPlace K Gₘₗ i).comp
  (localGLEquiv K (m * l) i).symm.toMonoidHom)

private theorem globalizationTest_eq_infinite_mul_finite (F : Type u) [Field F] [NumberField F]
    (n : ℕ) (s : Finset (Langlands.Global.FinitePlace F))
    (a : C_c(InfiniteAdelicGL F n, ℂ)) (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL F n v))
    (g : AdelicGL F n) :
    test F n s a f g =
      a (AdelicGL.infinite F n g) * finiteSchwartzTest F n s f (AdelicGL.finite F n g) := by
  rw [test_apply, finiteSchwartzTest_apply, mul_assoc]
  rfl

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (m : ℕ)

/-- On a Weil adelic point the grouped infinite matrix coordinates are its
coordinates at the corresponding places of the base. -/
theorem infiniteLocalGL_cyclicWeilAdelicMap (a : NumberField.InfinitePlace K)
    (g : AdelicGroupPoints K Wₘ) :
    infiniteLocalGL K L m a (AdelicGL.infinite L m (cyclicWeilAdelicMap K L m g)) =
      localPointsEquiv K L m (.inl a) (atPlace K Wₘ (.inl a) g) := by
  apply (infiniteWeilMatrixCoordinates K L a m).injective
  funext w
  rw [infiniteWeilMatrixCoordinates_infiniteLocalGL]
  exact (cyclicWeilAdelicMap_infiniteProjection K L m a w g).trans (by rfl)

section Factorization

variable (s : Finset (Langlands.Global.FinitePlace K))

set_option hygiene false in local notation "SU" => numberFieldExceptionalPreimage (L := L) s

/-- The factorization of the finite sum only uses the two product identities
and the specified factors on the retained places. -/
def WeilGroupedTensorFactorizationStatement : Prop :=
  ∀ (aL : C_c(InfiniteAdelicGL L m, ℂ))
    (bL : ∀ a : NumberField.InfinitePlace K,
      C_c(GeneralLinear m (LocalBaseChangeAlgebra K L (.inl a)), ℂ))
    {Idx : Type uι} [Fintype Idx] (c : Idx → ℂ)
    (fL : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L m w))
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v.1)))),
    (∀ g, aL g = ∏ a, bL a (infiniteLocalGL K L m a g)) →
    (∀ x : ∀ v : s, GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v.1)),
      ∑ k, c k * ∏ v, finiteWeilLocalTensorTest K L m s (fL k) v (x v) = ∏ v, FU v (x v)) →
    ∀ (floc : ∀ i : Place K, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ),
    (∀ a, floc (.inl a) = bL a) → (∀ v : s, floc (.inr v.1) = FU v) →
    IsAdelicFactorization K (numberFieldLevelPlaces K s)
      (fun i y => floc i (localPointsEquiv K L m i y)) (localIntegralFamily K L m)
      (fun g => ∑ k, c k * test L m SU aL (fL k) (cyclicWeilAdelicMap K L m g))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem weilGroupedTensorFactorization : WeilGroupedTensorFactorizationStatement.{u, uι} K L m s := by
  classical
  intro aL bL Idx _ c fL FU hArchProduct hSum floc hflocArch hflocFin
  let localArch (a : NumberField.InfinitePlace K) (y : PlaceGroupPoints K Wₘ (.inl a)) :=
    bL a (localPointsEquiv K L m (.inl a) y)
  let localFin (v : s) (y : PlaceGroupPoints K Wₘ (.inr v.1)) :=
    FU v (localPointsEquiv K L m (.inr v.1) y)
  let factors := tensorLocalFactors K Wₘ s (localIntegralFamily K L m) localArch localFin
  let A (g : AdelicGroupPoints K Wₘ) := aL (AdelicGL.infinite L m (cyclicWeilAdelicMap K L m g))
  let B (g : AdelicGroupPoints K Wₘ) := ∑ k, c k *
    finiteSchwartzTest L m SU (fL k) (AdelicGL.finite L m (cyclicWeilAdelicMap K L m g))
  have hAB : (fun g : AdelicGroupPoints K Wₘ =>
      ∑ k, c k * test L m SU aL (fL k) (cyclicWeilAdelicMap K L m g)) =
      fun g => A g * B g := by
    funext g
    simp only [A, B, globalizationTest_eq_infinite_mul_finite, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hAB]
  have hFactor : IsAdelicFactorization K (numberFieldLevelPlaces K s) factors (localIntegralFamily K L m)
      (fun g => A g * B g) := by
    refine isAdelicFactorization_of_products K Wₘ s _ localArch localFin A B ?_ ?_
    · intro g
      simp only [A, hArchProduct, localArch, infiniteLocalGL_cyclicWeilAdelicMap]
    · intro g
      dsimp only [B]
      simp_rw [weilFiniteGlobalizationTensor_apply]
      let X (v : s) := localPointsEquiv K L m (.inr v.1) (atPlace K Wₘ (.inr v.1) g)
      have hProd (k : Idx) : (∏ v : s, weilFiniteTensorLocal K L m s (fL k) v
          (atPlace K Wₘ (.inr v.1) g)) = ∏ v : s, finiteWeilLocalTensorTest K L m s (fL k) v (X v) :=
        by
          refine Finset.prod_congr rfl fun v _ => ?_
          simp only [weilFiniteTensorLocal, finiteWeilLocalTensorTest, TestFunction.pullback_apply]
          refine Finset.prod_congr rfl fun w _ => ?_
          exact congrArg (fL k (finitePreimagePlace K L s v w))
            (finiteWeilMatrixCoordinates_apply K L m v.1 (X v) w).symm
      by_cases hg : g ∈ {x : AdelicGroupPoints K Wₘ |
        ∀ v ∉ s, atPlace K Wₘ (.inr v) x ∈ localIntegralFamily K L m (.inr v)}
      · simp only [Set.indicator_of_mem hg, hProd, localFin]
        exact hSum X
      · simp only [Set.indicator_of_notMem hg, mul_zero, Finset.sum_const_zero]
  intro x
  refine (hFactor x).trans ?_
  apply congrArg (fun t => {y : AdelicGroupPoints K Wₘ | ∀ i ∉ numberFieldLevelPlaces K s,
    atPlace K Wₘ i y ∈ localIntegralFamily K L m i}.indicator t x)
  funext y
  refine Finset.prod_congr rfl fun i hi => ?_
  cases i with
  | inl a => simp only [factors, tensorLocalFactors, localArch, hflocArch]
  | inr v =>
    have hv : v ∈ s := (finite_mem_numberFieldLevelPlaces K s v).mp hi
    rw [show factors (.inr v) = localFin ⟨v, hv⟩ from by
      simp only [factors, tensorLocalFactors, dite_eq_left hv]]
    exact congrFun (hflocFin ⟨v, hv⟩).symm _

end Factorization

variable (l : ℕ) (b : Module.Basis (Fin l) K L)
  (ω : AdelicGroupPoints K Gₘₗ →* Circle)
  (μG : ∀ i : Place K, Measure (GeneralLinear (m * l) (placeCompletion K i)))
  (μH : ∀ i : Place K, Measure (GeneralLinear m (LocalBaseChangeAlgebra K L i)))
  (Δ : ∀ i : Place K, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
  (s : Finset (Langlands.Global.FinitePlace K))

set_option hygiene false in
local notation "SU" => numberFieldExceptionalPreimage (L := L) s

/-- Local matching for a grouped archimedean product and a regrouped finite
sum implies matching of the adelic tests at the level `∞ ∪ s`. -/
def CyclicInductionGroupedTensorMatchingStatement : Prop :=
  ∀ (bK : ∀ a : NumberField.InfinitePlace K, C_c(GeneralLinear (m * l) a.Completion, ℂ))
    (aL : C_c(InfiniteAdelicGL L m, ℂ))
    (bL : ∀ a : NumberField.InfinitePlace K,
      C_c(GeneralLinear m (LocalBaseChangeAlgebra K L (.inl a)), ℂ))
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K (m * l) v))
    {Idx : Type uι} [Fintype Idx] (c : Idx → ℂ)
    (fL : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L m w))
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v.1)))),
    (∀ g, aL g = ∏ a, bL a (infiniteLocalGL K L m a g)) →
    (∀ a, AreWeightedTransferMatching emb[.inl a] ωloc[.inl a] (Δ (.inl a))
      (μG (.inl a)) (μH (.inl a)) (bK a) (bL a)) →
    (∀ x : ∀ v : s, GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v.1)),
      ∑ k, c k * ∏ v, finiteWeilLocalTensorTest K L m s (fL k) v (x v) = ∏ v, FU v (x v)) →
    (∀ v : s, AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1))
      (μG (.inr v.1)) (μH (.inr v.1)) (fK v) (FU v)) →
    (∃ v₀ : s, (∀ g, fK v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ h, FU v₀ h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h)) →
    CyclicInductionMatchingAtLevel K L l b m ω μG μH Δ (numberFieldLevelPlaces K s)
      (fun g => ∑ k, c k * test L m SU aL (fL k)
        (GeneralLinearGroupPoints.adelicHomeomorph L m g))
      (fun g => test K (m * l) s (archimedeanTensorTest K (m * l) bK) fK
        (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem cyclicInductionGroupedTensorMatching :
    CyclicInductionGroupedTensorMatchingStatement.{u, uι} K L m l b ω μG μH Δ s := by
  classical
  intro bK aL bL fK Idx _ c fL FU hArchProduct hArch hSum hFin hv₀
  let φloc := baseMatrixTensorFactors K (m * l) s bK fK
  let localArch (a : NumberField.InfinitePlace K) (y : PlaceGroupPoints K Wₘ (.inl a)) :=
    bL a (localPointsEquiv K L m (.inl a) y)
  let localFin (v : s) (y : PlaceGroupPoints K Wₘ (.inr v.1)) :=
    FU v (localPointsEquiv K L m (.inr v.1) y)
  let factors := tensorLocalFactors K Wₘ s (localIntegralFamily K L m) localArch localFin
  let floc : ∀ i : Place K, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ :=
    fun i => factors i ∘ (localPointsEquiv K L m i).symm
  have hflocArch (a : NumberField.InfinitePlace K) : floc (.inl a) = bL a := by
    funext y
    simp [floc, factors, tensorLocalFactors, localArch]
  have hflocFin (v : s) : floc (.inr v.1) = FU v := by
    funext y
    simp [floc, factors, tensorLocalFactors, localFin, v.2]
  obtain ⟨v₀, hv₀K, hv₀L⟩ := hv₀
  refine ⟨φloc, floc, ?_, ?_, ?_, ⟨v₀.1, (finite_mem_numberFieldLevelPlaces K s v₀.1).mpr v₀.2,
    ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    exact (baseChangeLocalTensorTest K L (m * l) s bK fK 0 0 i hi).1
  · intro i hi
    cases i with
    | inl a =>
      rw [hflocArch a]
      exact ⟨(bL a).continuous, (bL a).hasCompactSupport⟩
    | inr v =>
      let p : s := ⟨v, (finite_mem_numberFieldLevelPlaces K s v).mp hi⟩
      rw [show floc (.inr v) = FU p from hflocFin p]
      exact ⟨(FU p).continuous, (FU p).hasCompactSupport⟩
  · intro i hi
    cases i with
    | inl a =>
      rw [show φloc (.inl a) = bK a from baseMatrixTensorFactors_infinite K (m * l) s bK fK a,
        hflocArch a]
      exact hArch a
    | inr v =>
      let p : s := ⟨v, (finite_mem_numberFieldLevelPlaces K s v).mp hi⟩
      rw [show φloc (.inr v) = fK p from baseMatrixTensorFactors_finite K (m * l) s bK fK p,
        show floc (.inr v) = FU p from hflocFin p]
      exact hFin p
  · rw [show φloc (.inr v₀.1) = fK v₀ from baseMatrixTensorFactors_finite K (m * l) s bK fK v₀]
    exact hv₀K
  · rwa [hflocFin v₀]
  · simpa only [φloc, baseMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply]
      using baseTensor_isAdelicFactorization K (m * l) s bK fK
  · exact weilGroupedTensorFactorization K L m s aL bL c fL FU hArchProduct hSum floc hflocArch hflocFin

end Langlands.TraceFormula
