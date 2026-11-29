import Langlands.TraceFormula.LocalTensorRationalDensity
import Langlands.TraceFormula.BaseChangeGlobalizationTensor
import Langlands.TraceFormula.InfiniteWeilFactorSmoothing
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof

/-! # Local matrix test functions of the common-level adelic tensors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis Langlands.Hecke
open scoped NumberField CategoryTheory.MonObj CompactlySupported FiniteExtension

namespace Langlands.TraceFormula

set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

private local instance localTensorTestAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance localTensorTestSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

section FiniteCoordinates

variable (v : Langlands.Global.FinitePlace K)

local notation "A" => v.adicCompletion K
local notation "B" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "Q" => FinitePlacesAbove L v

local instance localTensorTestFiniteAlgebra : Algebra A B :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
local instance localTensorTestFiniteModuleTopology : IsModuleTopology A B :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)

@[simp] theorem finiteWeilMatrixCoordinates_apply (x : GeneralLinear n B) (q : Q) :
    finiteTensorGLCoordinates K L v n x q =
      Matrix.GeneralLinearGroup.map (finiteWeilCoefficient K L v q) x := by
  apply Units.ext
  rfl

end FiniteCoordinates

section LocalTests

variable (s : Finset (Langlands.Global.FinitePlace K))
local notation "G" => cyclicBaseGroup K n
local notation "W" => cyclicWeilGroup K L n
local notation "SU" => numberFieldExceptionalPreimage (L := L) s

/-- The actual grouped finite test on the scalar extension, as a Schwartz–Bruhat
function. -/
def finiteWeilLocalTensorTest (f : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) (v : s) :
    SchwartzBruhat (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v.1))) :=
  TestFunction.pullback (finiteTensorGLCoordinates K L v.1 n).toHomeomorph
    (SchwartzBruhat.piTensor fun q => f (finitePreimagePlace K L s v q))

/-- The base local matrix weights of the factorizable adelic test. -/
def baseMatrixTensorFactors (b : ∀ v : InfinitePlace K, C_c(GeneralLinear n v.Completion, ℂ))
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) :
    (i : Place K) → GeneralLinear n (placeCompletion K i) → ℂ :=
  fun i => baseTensorLocalFactors K n s b f i ∘ (localGLEquiv K n i).symm

/-- The grouped upper local matrix weights of the factorizable adelic test. -/
def weilMatrixTensorFactors (b : ∀ w : InfinitePlace L, C_c(GeneralLinear n w.Completion, ℂ))
    (f : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) :
    (i : Place K) → GeneralLinear n (LocalBaseChangeAlgebra K L i) → ℂ :=
  fun i => weilTensorLocalFactors K L n s b f i ∘ (localPointsEquiv K L n i).symm

@[simp] theorem baseMatrixTensorFactors_infinite
    (b : ∀ v : InfinitePlace K, C_c(GeneralLinear n v.Completion, ℂ))
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) (v : InfinitePlace K) :
    baseMatrixTensorFactors K n s b f (.inl v) = b v := by
  funext x
  exact congrArg (b v) ((localGLEquiv K n (.inl v)).apply_symm_apply x)

@[simp] theorem baseMatrixTensorFactors_finite
    (b : ∀ v : InfinitePlace K, C_c(GeneralLinear n v.Completion, ℂ))
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) (v : s) :
    baseMatrixTensorFactors K n s b f (.inr v.1) = f v := by
  funext x
  simp [baseMatrixTensorFactors, baseTensorLocalFactors, tensorLocalFactors, v.2]

@[simp] theorem weilMatrixTensorFactors_infinite
    (b : ∀ w : InfinitePlace L, C_c(GeneralLinear n w.Completion, ℂ))
    (f : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) (v : InfinitePlace K) :
    weilMatrixTensorFactors K L n s b f (.inl v) = fun x => ∏ w : InfinitePlacesAbove L v,
      b w.1 (infiniteWeilMatrixCoordinates K L v n x w) := by
  funext x
  simp only [weilMatrixTensorFactors, Function.comp_apply, weilTensorLocalFactors, tensorLocalFactors,
    weilInfiniteTensorLocal, MulEquiv.apply_symm_apply, infiniteWeilMatrixCoordinates_apply]

@[simp] theorem weilMatrixTensorFactors_finite
    (b : ∀ w : InfinitePlace L, C_c(GeneralLinear n w.Completion, ℂ))
    (f : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) (v : s) :
    weilMatrixTensorFactors K L n s b f (.inr v.1) = finiteWeilLocalTensorTest K L n s f v := by
  funext x
  simp only [weilMatrixTensorFactors, Function.comp_apply, weilTensorLocalFactors, tensorLocalFactors,
    dite_eq_left v.2, weilFiniteTensorLocal, MulEquiv.apply_symm_apply,
    finiteWeilLocalTensorTest, TestFunction.pullback_apply, SchwartzBruhat.piTensor_apply]
  apply Finset.prod_congr rfl
  intro q _
  exact congrArg (f (finitePreimagePlace K L s v q))
    (finiteWeilMatrixCoordinates_apply K L n v.1 x q).symm

/-- At every infinite or selected finite base place, the local matrix weights of
the factored test are continuous with compact support on both sides. -/
def BaseChangeLocalTensorTestStatement
    (bK : ∀ v : InfinitePlace K, C_c(GeneralLinear n v.Completion, ℂ))
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v))
    (bL : ∀ w : InfinitePlace L, C_c(GeneralLinear n w.Completion, ℂ))
    (fL : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) : Prop :=
  ∀ i ∈ numberFieldLevelPlaces K s,
    (Continuous (baseMatrixTensorFactors K n s bK fK i) ∧
      HasCompactSupport (baseMatrixTensorFactors K n s bK fK i)) ∧
    (Continuous (weilMatrixTensorFactors K L n s bL fL i) ∧
      HasCompactSupport (weilMatrixTensorFactors K L n s bL fL i))

theorem baseChangeLocalTensorTest (bK : ∀ v : InfinitePlace K, C_c(GeneralLinear n v.Completion, ℂ))
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v))
    (bL : ∀ w : InfinitePlace L, C_c(GeneralLinear n w.Completion, ℂ))
    (fL : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) :
    BaseChangeLocalTensorTestStatement K L n s bK fK bL fL := by
  intro i hi
  cases i with
  | inl v =>
    rw [baseMatrixTensorFactors_infinite, weilMatrixTensorFactors_infinite]
    refine ⟨⟨(bK v).continuous, (bK v).hasCompactSupport⟩, ?_⟩
    let e := infiniteWeilMatrixCoordinates K L v n
    let φ (x : ∀ w : InfinitePlacesAbove L v, GeneralLinear n w.1.Completion) := ∏ w, bL w.1 (x w)
    have hc : Continuous φ := continuous_finsetProd _ fun w _ =>
      (bL w.1).continuous.comp (continuous_apply w)
    have hs : HasCompactSupport φ := by
      apply HasCompactSupport.of_support_subset_isCompact 
        (isCompact_univ_pi fun w : InfinitePlacesAbove L v => (bL w.1).hasCompactSupport)
      intro x hx
      exact Set.mem_univ_pi.mpr fun w => subset_tsupport _
        (fun hw => hx (Finset.prod_eq_zero (Finset.mem_univ w) hw))
    exact ⟨hc.comp e.continuous, hs.comp_homeomorph e.toHomeomorph⟩
  | inr v =>
    let q : s := ⟨v, (finite_mem_numberFieldLevelPlaces K s v).mp hi⟩
    rw [baseMatrixTensorFactors_finite K n s bK fK q, weilMatrixTensorFactors_finite K L n s bL fL q]
    exact ⟨⟨(fK q).continuous, (fK q).hasCompactSupport⟩,
      (finiteWeilLocalTensorTest K L n s fL q).continuous,
      (finiteWeilLocalTensorTest K L n s fL q).hasCompactSupport⟩

end LocalTests

end Langlands.TraceFormula
