import Langlands.TraceFormula.BaseChangeLocalTensorTest

/-! # Enlarging the finite level of actual adelic tensor tests -/

noncomputable section

universe u

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis Langlands.Hecke
open scoped CompactlySupported

namespace Langlands.TraceFormula

open GlobalizationTensor

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000

section Padding

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

/-- The characteristic function of the integral subgroup at an actual finite place. -/
def localIntegralTest (v : FinitePlace K) : SchwartzBruhat (FiniteLocalGL K n v) :=
  TestFunction.characteristic (FiniteAdelicGL.localIntegral K n v).isClopen
    (FiniteAdelicGL.isCompact_localIntegral K n v)

@[simp]
theorem localIntegralTest_apply (v : FinitePlace K) (g : FiniteLocalGL K n v) :
    localIntegralTest K n v g = (FiniteAdelicGL.localIntegral K n v : Set (FiniteLocalGL K n v)).indicator 1 g :=
  rfl

/-- Pad a finite family of matrix tests with the integral indicator at every newly selected
place. -/
def padFiniteTensor {s t : Finset (FinitePlace K)}
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) :
    ∀ v : t, SchwartzBruhat (FiniteLocalGL K n v) := by
  classical
  exact fun v => if h : v.1 ∈ s then f ⟨v.1, h⟩ else localIntegralTest K n v.1

@[simp]
theorem padFiniteTensor_of_mem {s t : Finset (FinitePlace K)}
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) (v : t) (h : v.1 ∈ s) :
    padFiniteTensor K n f v = f ⟨v.1, h⟩ := by
  simp only [padFiniteTensor, dite_eq_left h]

@[simp]
theorem padFiniteTensor_of_notMem {s t : Finset (FinitePlace K)}
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) (v : t) (h : v.1 ∉ s) :
    padFiniteTensor K n f v = localIntegralTest K n v.1 := by
  simp only [padFiniteTensor, dite_eq_right h]

private theorem awayCharacteristic_zero {s : Finset (FinitePlace K)}
    {g : FiniteAdelicGL.AwayRestrictedProduct K n (· ∈ s)}
    (h : g ∉ FiniteAdelicGL.awayIntegral K n (· ∈ s)) : awayCharacteristic K n s g = 0 :=
  Set.indicator_of_notMem h _

/-- Padding by integral indicators leaves the finite adelic test unchanged. -/
theorem finiteSchwartzTest_padFiniteTensor {s t : Finset (FinitePlace K)} (hst : s ⊆ t)
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) :
    finiteSchwartzTest K n t (padFiniteTensor K n f) = finiteSchwartzTest K n s f := by
  classical
  ext g
  let e : s ↪ t := ⟨fun q => ⟨q.1, hst q.2⟩, fun _ _ h => Subtype.ext (congrArg (fun q : t => q.1) h)⟩
  let u : Finset t := Finset.univ.map e
  let A (q : t) := padFiniteTensor K n f q (FiniteAdelicGL.localProjection K n q.1 g)
  have hu (q : t) : q ∈ u ↔ q.1 ∈ s := by
    simp only [u, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      exact p.2
    · exact fun h => ⟨⟨q.1, h⟩, Subtype.ext rfl⟩
  have hprod : (∏ q ∈ u, A q) = ∏ p : s, f p (FiniteAdelicGL.localProjection K n p.1 g) := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun q _ => ?_
    exact congrArg (fun b : SchwartzBruhat (FiniteLocalGL K n q.1) =>
      b (FiniteAdelicGL.localProjection K n q.1 g))
      (padFiniteTensor_of_mem K n f (e q) q.2)
  have hmem (a : Finset (FinitePlace K)) :
      finiteAway K n a g ∈ FiniteAdelicGL.awayIntegral K n (· ∈ a) ↔
      ∀ v ∉ a, FiniteAdelicGL.localProjection K n v g ∈ FiniteAdelicGL.localIntegral K n v := by
    rw [FiniteAdelicGL.mem_awayIntegral]
    exact ⟨fun h v hv => h ⟨v, hv⟩, fun h q => h q.1 q.2⟩
  rw [finiteSchwartzTest_apply, finiteSchwartzTest_apply]
  change (∏ q, A q) * awayCharacteristic K n t (finiteAway K n t g) = _
  by_cases hs : finiteAway K n s g ∈ FiniteAdelicGL.awayIntegral K n (· ∈ s)
  · have ht : finiteAway K n t g ∈ FiniteAdelicGL.awayIntegral K n (· ∈ t) :=
      (hmem t).mpr (fun v hv => (hmem s).mp hs v (fun h => hv (hst h)))
    rw [awayCharacteristic_of_mem K n s hs, awayCharacteristic_of_mem K n t ht, mul_one, mul_one, ← hprod]
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro q _ hq
    have hnot : q.1 ∉ s := fun h => hq ((hu q).mpr h)
    dsimp only [A]
    rw [padFiniteTensor_of_notMem K n f q hnot, localIntegralTest_apply,
      Set.indicator_of_mem ((hmem s).mp hs q.1 hnot), Pi.one_apply]
  · rw [awayCharacteristic_zero K n hs, mul_zero]
    by_cases ht : finiteAway K n t g ∈ FiniteAdelicGL.awayIntegral K n (· ∈ t)
    · have hfail : ∃ v, v ∉ s ∧
          FiniteAdelicGL.localProjection K n v g ∉ FiniteAdelicGL.localIntegral K n v := by
        by_contra! hf
        exact hs ((hmem s).mpr hf)
      obtain ⟨v, hvs, hvg⟩ := hfail
      have hvt : v ∈ t := by
        by_contra hnot
        exact hvg ((hmem t).mp ht v hnot)
      let q : t := ⟨v, hvt⟩
      have hzero : A q = 0 := by
        dsimp only [A]
        rw [padFiniteTensor_of_notMem K n f q hvs, localIntegralTest_apply,
          Set.indicator_of_notMem hvg]
      rw [Finset.prod_eq_zero (Finset.mem_univ q) hzero, zero_mul]
    · rw [awayCharacteristic_zero K n ht, mul_zero]

/-- Padding the finite factors of the full tensor preserves the full adelic test. -/
theorem globalizationTest_padFiniteTensor {s t : Finset (FinitePlace K)} (hst : s ⊆ t)
    (b : C_c(InfiniteAdelicGL K n, ℂ)) (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) :
    test K n t b (padFiniteTensor K n f) = test K n s b f := by
  ext g
  have h := congrArg (fun h : SchwartzBruhat (FiniteAdelicGL K n) => h (AdelicGL.finite K n g))
    (finiteSchwartzTest_padFiniteTensor K n hst f)
  rw [finiteSchwartzTest_apply, finiteSchwartzTest_apply] at h
  change (∏ v : t, padFiniteTensor K n f v (finiteComponent K n v g)) *
    awayCharacteristic K n t (awayComponent K n t g) =
    (∏ v : s, f v (finiteComponent K n v g)) * awayCharacteristic K n s (awayComponent K n s g) at h
  simpa only [test_apply, mul_assoc] using congrArg (b (AdelicGL.infinite K n g) * ·) h

end Padding

section Weil

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

omit [FiniteDimensional K L] in
/-- Enlarging the base level enlarges its full preimage in the extension. -/
theorem numberFieldExceptionalPreimage_mono {s t : Finset (FinitePlace K)} (hst : s ⊆ t) :
    numberFieldExceptionalPreimage (L := L) s ⊆ numberFieldExceptionalPreimage (L := L) t :=
  fun v hv => (mem_numberFieldExceptionalPreimage t v).mpr (hst ((mem_numberFieldExceptionalPreimage s v).mp hv))

/-- At a retained base place, the grouped upper test is unchanged by padding. -/
theorem finiteWeilLocalTensorTest_padFiniteTensor_of_mem {s t : Finset (FinitePlace K)}
    (φ : ∀ q : numberFieldExceptionalPreimage (L := L) s, SchwartzBruhat (FiniteLocalGL L n q))
    (p : t) (hp : p.1 ∈ s) :
    finiteWeilLocalTensorTest K L n t (padFiniteTensor L n φ) p =
      finiteWeilLocalTensorTest K L n s φ ⟨p.1, hp⟩ := by
  ext x
  simp only [finiteWeilLocalTensorTest, TestFunction.pullback_apply, SchwartzBruhat.piTensor_apply]
  refine Finset.prod_congr rfl fun q _ => ?_
  exact congrArg (fun b : SchwartzBruhat (FiniteLocalGL L n q.1) =>
    b (finiteTensorGLCoordinates K L p.1 n x q))
    (padFiniteTensor_of_mem L n φ (finitePreimagePlace K L t p q)
      (finitePreimagePlace K L s ⟨p.1, hp⟩ q).2)

/-- At a newly added base place, the grouped upper test is the integral indicator of the
completed scalar extension. -/
theorem finiteWeilLocalTensorTest_padFiniteTensor_of_notMem {s t : Finset (FinitePlace K)}
    (φ : ∀ q : numberFieldExceptionalPreimage (L := L) s, SchwartzBruhat (FiniteLocalGL L n q))
    (p : t) (hp : p.1 ∉ s) :
    (finiteWeilLocalTensorTest K L n t (padFiniteTensor L n φ) p : _ → ℂ) =
      (Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L p.1) : Set _).indicator 1 := by
  classical
  funext x
  let e := finiteTensorGLCoordinates K L p.1 n
  let S : Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p.1))) :=
    Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L p.1)
  have htest (q : FinitePlacesAbove L p.1) :
      padFiniteTensor L n φ (finitePreimagePlace K L t p q) (e x q) =
        (FiniteAdelicGL.localIntegral L n q.1 : Set (FiniteLocalGL L n q.1)).indicator 1 (e x q) := by
    have hnot : q.1 ∉ numberFieldExceptionalPreimage (L := L) s := fun h =>
      hp (finitePlacesAbove_under p.1 q ▸ (mem_numberFieldExceptionalPreimage s q.1).mp h)
    rw [padFiniteTensor_of_notMem L n φ _ hnot, localIntegralTest_apply]
    rfl
  have hmem : x ∈ S ↔ ∀ q : FinitePlacesAbove L p.1, e x q ∈ FiniteAdelicGL.localIntegral L n q.1 := by
    refine (mem_integralSubgroup_localIntegers_iff K L p.1 n x).trans ?_
    apply forall_congr'
    intro q
    change Matrix.GeneralLinearGroup.map (finiteWeilCoefficient K L p.1 q) x ∈ _ ↔ _
    rw [← finiteWeilMatrixCoordinates_apply]
    rfl
  change (∏ q : FinitePlacesAbove L p.1, padFiniteTensor L n φ (finitePreimagePlace K L t p q)
    (e x q)) = S.indicator 1 x
  simp only [htest]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact Finset.prod_eq_one fun q _ => Set.indicator_of_mem (hmem.mp hx q) _
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨q, hq⟩ := not_forall.mp (fun h => hx (hmem.mpr h))
    exact Finset.prod_eq_zero (Finset.mem_univ q) (Set.indicator_of_notMem hq _)

end Weil

/-- Enlarging the finite level by padding with integral local indicators keeps the complete
adelic test unchanged. -/
def CyclicAdelicTensorPaddingStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) {s t : Finset (FinitePlace K)},
    s ⊆ t → ∀ (b : C_c(InfiniteAdelicGL K n, ℂ)) (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)),
      test K n t b (padFiniteTensor K n f) = test K n s b f

theorem cyclicAdelicTensorPadding : CyclicAdelicTensorPaddingStatement.{u} := by
  intro K _ _ n s t hst b f
  exact globalizationTest_padFiniteTensor K n hst b f

end Langlands.TraceFormula
