import Langlands.TraceFormula.WeilAdelicLocalCoordinates
import Langlands.TraceFormula.FiniteGlobalizationTensor
import Langlands.Global.ArithmeticExceptionalSets

/-! # Finite adelic tensors grouped over the base of a Weil restriction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

open GlobalizationTensor

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 1600000

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

/-- An upper place over a member of a finite lower set belongs to its preimage. -/
def finitePreimagePlace (s : Finset (FinitePlace K)) (v : s) (w : FinitePlacesAbove L v.1) :
    numberFieldExceptionalPreimage (L := L) s :=
  ⟨w.1, (mem_numberFieldExceptionalPreimage s w.1).mpr
    ((finitePlacesAbove_under v.1 w).symm ▸ v.2)⟩

private theorem bijective_finitePreimagePlace (s : Finset (FinitePlace K)) :
    Function.Bijective (fun p : Σ v : s, FinitePlacesAbove L v.1 ↦
      finitePreimagePlace K L s p.1 p.2) := by
  constructor
  · rintro ⟨v, q⟩ ⟨w, p⟩ h
    have hqp : q.1 = p.1 := congrArg Subtype.val h
    have hvw : v = w := Subtype.ext (calc
      v.1 = q.1.under (𝓞 K) := (finitePlacesAbove_under v.1 q).symm
      _ = p.1.under (𝓞 K) := congrArg (fun z : FinitePlace L ↦ z.under (𝓞 K)) hqp
      _ = w.1 := finitePlacesAbove_under w.1 p)
    subst w
    exact congrArg (Sigma.mk v) (Subtype.ext hqp)
  · intro q
    let v : s := ⟨q.1.under (𝓞 K), (mem_numberFieldExceptionalPreimage s q.1).mp q.2⟩
    exact ⟨⟨v, ⟨q.1, inferInstance⟩⟩, Subtype.ext rfl⟩

local instance (F : Type u) [Field F] (n : ℕ) : IsAffine (cyclicBaseGroup F n).X.left :=
  Langlands.GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance (F : Type u) [Field F] (n : ℕ) : Smooth (cyclicBaseGroup F n).X.hom :=
  Langlands.GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable [FiniteDimensional K L] (n : ℕ) (s : Finset (FinitePlace K))

local notation "W" => cyclicWeilGroup K L n
local notation "SU" => numberFieldExceptionalPreimage (L := L) s

/-- The local product of the tests at the actual upper places above a specified base place. -/
def weilFiniteTensorLocal (f : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) (v : s)
    (x : PlaceGroupPoints K W (.inr v.1)) : ℂ :=
  ∏ w : FinitePlacesAbove L v.1,
    f (finitePreimagePlace K L s v w)
      (Matrix.GeneralLinearGroup.map (finiteWeilCoefficient K L v.1 w)
        (localPointsEquiv K L n (.inr v.1) x))

/-- The upper integral tail is exactly the Weil integral condition at every omitted
finite base place. -/
theorem weilFiniteTensor_mem_awayIntegral_iff (g : AdelicGroupPoints K W) :
    finiteAway L n SU (AdelicGL.finite L n (cyclicWeilAdelicMap K L n g)) ∈
        FiniteAdelicGL.awayIntegral L n (· ∈ SU) ↔
      ∀ v ∉ s, AdelicGroupPoints.atPlace K W (.inr v) g ∈ localIntegralFamily K L n (.inr v) := by
  rw [FiniteAdelicGL.mem_awayIntegral]
  constructor
  · intro h v hv
    apply (cyclicWeilAdelicMap_mem_localIntegral_iff K L n v g).mpr
    intro w
    have hw : w.1 ∉ SU := fun hw => hv (finitePlacesAbove_under v w ▸
      (mem_numberFieldExceptionalPreimage s w.1).mp hw)
    simpa only [finiteAway_apply] using h ⟨w.1, hw⟩
  · intro h w
    let v := w.1.under (𝓞 K)
    have hv : v ∉ s := fun hv => w.2 ((mem_numberFieldExceptionalPreimage s w.1).mpr hv)
    exact (cyclicWeilAdelicMap_mem_localIntegral_iff K L n v g).mp (h v hv)
      ⟨w.1, inferInstance⟩

/-- Pulling a finite tensor test on the upper matrix group through the Weil map
regroups the chosen local factors and the integral tail over the base field. -/
theorem weilFiniteGlobalizationTensor_apply
    (f : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) (g : AdelicGroupPoints K W) :
    finiteSchwartzTest L n SU f (AdelicGL.finite L n (cyclicWeilAdelicMap K L n g)) =
      {x : AdelicGroupPoints K W | ∀ v ∉ s,
        AdelicGroupPoints.atPlace K W (.inr v) x ∈ localIntegralFamily K L n (.inr v)}.indicator
      (fun x => ∏ v : s, weilFiniteTensorLocal K L n s f v
        (AdelicGroupPoints.atPlace K W (.inr v.1) x)) g := by
  classical
  let a := AdelicGL.finite L n (cyclicWeilAdelicMap K L n g)
  let F : SU → ℂ := fun w => f w (FiniteAdelicGL.localProjection L n w.1 a)
  let e := Equiv.ofBijective (fun p : Σ v : s, FinitePlacesAbove L v.1 ↦
    finitePreimagePlace K L s p.1 p.2) (bijective_finitePreimagePlace K L s)
  have hprod : (∏ w : SU, F w) = ∏ v : s, weilFiniteTensorLocal K L n s f v
      (AdelicGroupPoints.atPlace K W (.inr v.1) g) := by
    rw [← Fintype.prod_equiv e (F ∘ e) F (fun _ => rfl), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun w _ => ?_
    exact congrArg (fun z => f (finitePreimagePlace K L s v w) z)
      (cyclicWeilAdelicMap_finiteProjection K L n v.1 w g)
  rw [finiteSchwartzTest_apply]
  change (∏ w : SU, F w) * awayCharacteristic L n SU (finiteAway L n SU a) = _
  rw [hprod]
  by_cases h : finiteAway L n SU a ∈ FiniteAdelicGL.awayIntegral L n (· ∈ SU)
  · rw [awayCharacteristic_of_mem L n SU h, mul_one, Set.indicator_of_mem]
    exact (weilFiniteTensor_mem_awayIntegral_iff K L n s g).mp h
  · have ht : g ∉ {x : AdelicGroupPoints K W | ∀ v ∉ s,
        AdelicGroupPoints.atPlace K W (.inr v) x ∈ localIntegralFamily K L n (.inr v)} :=
      fun ht => h ((weilFiniteTensor_mem_awayIntegral_iff K L n s g).mpr ht)
    have hz : awayCharacteristic L n SU (finiteAway L n SU a) = 0 :=
      Set.indicator_of_notMem h _
    rw [hz, mul_zero, Set.indicator_of_notMem ht]

/-- Finite adelic tensors on the upper field regroup through the Weil comparison. -/
def WeilFiniteGlobalizationTensorStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) (s : Finset (FinitePlace K))
    (f : ∀ w : numberFieldExceptionalPreimage (L := L) s,
      SchwartzBruhat (FiniteLocalGL L n w)) (g : AdelicGroupPoints K (cyclicWeilGroup K L n)),
    finiteSchwartzTest L n (numberFieldExceptionalPreimage (L := L) s) f
      (AdelicGL.finite L n (cyclicWeilAdelicMap K L n g)) =
    {x : AdelicGroupPoints K (cyclicWeilGroup K L n) | ∀ v ∉ s,
      AdelicGroupPoints.atPlace K (cyclicWeilGroup K L n) (.inr v) x ∈
        localIntegralFamily K L n (.inr v)}.indicator
      (fun x => ∏ v : s, weilFiniteTensorLocal K L n s f v
        (AdelicGroupPoints.atPlace K (cyclicWeilGroup K L n) (.inr v.1) x)) g

theorem weilFiniteGlobalizationTensor : WeilFiniteGlobalizationTensorStatement.{u} := by
  intro K L _ _ _ _ _ _ n s f g
  exact weilFiniteGlobalizationTensor_apply K L n s f g

end Langlands.TraceFormula
