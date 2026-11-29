import Langlands.TraceFormula.CyclicFiniteSpectralData
import Langlands.TraceFormula.WeilAdelicFactorEquivalences

/-! # The geometric tensor tests in the restricted spectral coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global hiding FinitePlace InfinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Hecke Langlands.HarmonicAnalysis
open Langlands.TraceFormula.GlobalizationTensor
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 270000

private local instance restrictedSpectralGLAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance restrictedSpectralGLSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K : Type u) [Field K] [NumberField K] {G : GroupScheme (Spec (CommRingCat.of K))}
  (s : Finset (Langlands.Global.FinitePlace K))

/-- The product test on the actual scheme points used by restricted trace factorization. -/
abbrev restrictedSpectralTest [IsAffine G.X.left] (U : ∀ v : Langlands.Global.FinitePlace K,
    OpenSubgroup (PlaceGroupPoints K G (.inr v)))
    (b : InfiniteAdelicGroupPoints K G → ℂ)
    (f : ∀ v : s, SchwartzBruhat (PlaceGroupPoints K G (.inr v.1))) :
    AdelicGroupPoints K G → ℂ := fun g =>
  b (infinite K G g) * (∏ v : s, f v (atPlace K G (.inr v.1) g)) *
    {x : AdelicGroupPoints K G | ∀ v ∉ s, atPlace K G (.inr v) x ∈ U v}.indicator
      (fun _ => (1 : ℂ)) g

section Base

variable (n : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K n

/-- The matrix test as a test of the ordinary scheme local points. -/
def baseSpectralFiniteTest (v : Langlands.Global.FinitePlace K)
    (f : SchwartzBruhat (FiniteLocalGL K n v)) :
    SchwartzBruhat (PlaceGroupPoints K G (.inr v)) :=
  TestFunction.pullback (localGLHomeomorph K n (.inr v)).toHomeomorph f

/-- The ordinary geometric tensor is the same test as the product used on the
restricted spectral side. -/
theorem baseRestrictedSpectralTest (b : C_c(InfiniteAdelicGL K n, ℂ))
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) :
    (fun g => test K n s b f (GeneralLinearGroupPoints.adelicHomeomorph K n g)) =
      restrictedSpectralTest K s (baseSpectralIntegralSubgroup K n)
        ((b : InfiniteAdelicGL K n → ℂ) ∘ GeneralLinearGroupPoints.infiniteHomeomorph K n)
        (fun v => baseSpectralFiniteTest K n v.1 (f v)) := by
  funext g
  let d := GeneralLinearGroupPoints.adelicHomeomorph K n
  rw [test_apply, ← GeneralLinearGroupPoints.infiniteHomeomorph_infinite K n g]
  let y := awayComponent K n s (d g)
  change b (GeneralLinearGroupPoints.infiniteHomeomorph K n (infinite K G g)) *
    (∏ v : s, f v (finiteComponent K n v.1 (d g))) * awayCharacteristic K n s y = _
  have proj (v : Langlands.Global.FinitePlace K) : finiteComponent K n v (d g) =
      localGLHomeomorph K n (.inr v) (atPlace K G (.inr v) g) :=
    finiteComponent_adelicHomeomorph K n v g
  simp_rw [proj]
  let good : Set (AdelicGroupPoints K G) :=
    {x | ∀ v ∉ s, atPlace K G (.inr v) x ∈ baseSpectralIntegralSubgroup K n v}
  have hset : y ∈ FiniteAdelicGL.awayIntegral K n (· ∈ s) ↔ g ∈ good := by
    rw [FiniteAdelicGL.mem_awayIntegral]
    change (∀ v : {v : Langlands.Global.FinitePlace K // v ∉ s},
      finiteComponent K n v.1 (d g) ∈ FiniteAdelicGL.localIntegral K n v.1) ↔
      ∀ v ∉ s, atPlace K G (.inr v) g ∈ baseSpectralIntegralSubgroup K n v
    constructor
    · intro h v hv
      have hv' := h ⟨v, hv⟩
      rw [proj v] at hv'
      exact hv'
    · intro h v
      rw [proj v.1]
      exact h v.1 v.2
  have htail : awayCharacteristic K n s y = good.indicator (fun _ => (1 : ℂ)) g := by
    by_cases h : g ∈ good
    · rw [awayCharacteristic_of_mem K n s (hset.mpr h), Set.indicator_of_mem h]
    · rw [show awayCharacteristic K n s y = 0 from Set.indicator_of_notMem (hset.not.mpr h) _,
        Set.indicator_of_notMem h]
  rw [htail]
  rfl

end Base

section Weil

variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] (r : ℕ)
  [IsAffine (cyclicWeilGroup K L (r + 1)).X.left]

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L n
set_option hygiene false in
local notation "SU" => numberFieldExceptionalPreimage (L := L) s

/-- The grouped matrix test as a test of the finite Weil scheme points. -/
def weilSpectralFiniteTest (v : Langlands.Global.FinitePlace K)
    (f : SchwartzBruhat (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)))) :
    SchwartzBruhat (PlaceGroupPoints K W (.inr v)) :=
  TestFunction.pullback (localPointsHomeomorph K L n (.inr v)).toHomeomorph f

omit [IsAffine (W).X.left] in
theorem weilSpectralFiniteTest_apply_grouped
    (f : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w.1)) (v : s)
    (x : PlaceGroupPoints K W (.inr v.1)) :
    weilSpectralFiniteTest K L r v.1 (finiteWeilLocalTensorTest K L n s f v) x =
      weilFiniteTensorLocal K L n s f v x := by
  simp only [weilSpectralFiniteTest, TestFunction.pullback_apply, finiteWeilLocalTensorTest,
    SchwartzBruhat.piTensor_apply]
  rfl

/-- An upper product of actual finite tests is the same function as the grouped
spectral tensor, with the original finite base level and its integral tail. -/
def CyclicRestrictedSpectralTestStatement : Prop :=
  ∀ (b : C_c(InfiniteAdelicGL L n, ℂ)) (f : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w.1)),
    (fun g => test L n SU b f (cyclicWeilAdelicHomeomorph K L r g)) =
      restrictedSpectralTest K s (weilSpectralIntegralSubgroup K L n)
        ((b : InfiniteAdelicGL L n → ℂ) ∘ cyclicWeilInfiniteHomeomorph K L r)
        (fun v => weilSpectralFiniteTest K L r v.1 (finiteWeilLocalTensorTest K L n s f v))

theorem cyclicRestrictedSpectralTest : CyclicRestrictedSpectralTestStatement K s L r := by
  intro b f
  funext g
  have hi := congrArg Prod.fst (weilAdelicFactorEquivalences K L r g)
  change AdelicGL.infinite L n (cyclicWeilAdelicHomeomorph K L r g) =
    cyclicWeilInfiniteHomeomorph K L r (infinite K W g) at hi
  have htest : test L n SU b f (cyclicWeilAdelicHomeomorph K L r g) =
      b (cyclicWeilInfiniteHomeomorph K L r (infinite K W g)) *
        finiteSchwartzTest L n SU f (AdelicGL.finite L n (cyclicWeilAdelicMap K L n g)) := by
    rw [test_apply, hi, cyclicWeilAdelicHomeomorph_apply, finiteSchwartzTest_apply, mul_assoc]
    rfl
  rw [htest, weilFiniteGlobalizationTensor_apply]
  let good : Set (AdelicGroupPoints K W) :=
    {x | ∀ v ∉ s, atPlace K W (.inr v) x ∈ localIntegralFamily K L n (.inr v)}
  change _ = b (cyclicWeilInfiniteHomeomorph K L r (infinite K W g)) *
    (∏ v : s, weilSpectralFiniteTest K L r v.1 (finiteWeilLocalTensorTest K L n s f v)
      (atPlace K W (.inr v.1) g)) * good.indicator (fun _ => (1 : ℂ)) g
  simp_rw [weilSpectralFiniteTest_apply_grouped]
  by_cases hg : g ∈ good
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, mul_one]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, mul_zero, mul_zero]

end Weil

end Langlands.TraceFormula
