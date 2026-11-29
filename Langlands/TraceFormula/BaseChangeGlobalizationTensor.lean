import Langlands.TraceFormula.WeilFiniteGlobalizationTensor
import Langlands.Group.GL.FiniteProductCartan
import Langlands.Global.NumberFieldAdeleLevel

/-! # Full adelic tensor factorization for the base and the Weil group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis
open scoped CategoryTheory.MonObj CompactlySupported NumberField.LiesOver

namespace Langlands.TraceFormula

open GlobalizationTensor

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 1800000

/-- Archimedean matrix coordinates in the product of the actual infinite completions. -/
def infiniteAdelicGLCoordinates (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    InfiniteAdelicGL F n ≃ₜ* ∀ v : InfinitePlace F, GL (Fin n) v.Completion :=
  Langlands.GeneralLinear.generalLinearEquivPi n (RingEquiv.refl (NumberField.InfiniteAdeleRing F))
    continuous_id continuous_id

/-- The compactly supported tensor of tests over all actual infinite completions. -/
def archimedeanTensorTest (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (b : ∀ v : InfinitePlace F, C_c(GL (Fin n) v.Completion, ℂ)) :
    C_c(InfiniteAdelicGL F n, ℂ) := by
  let e := infiniteAdelicGLCoordinates F n
  let f (x : ∀ v : InfinitePlace F, GL (Fin n) v.Completion) := ∏ v, b v (x v)
  have hc : Continuous f :=
    continuous_finsetProd _ fun v _ => (b v).continuous.comp (continuous_apply v)
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun v => (b v).hasCompactSupport)
    intro x hx
    exact Set.mem_univ_pi.mpr fun v => subset_tsupport _
      (fun hv => hx (Finset.prod_eq_zero (Finset.mem_univ v) hv))
  exact ⟨⟨f ∘ e, hc.comp e.continuous⟩, hs.comp_homeomorph e.toHomeomorph⟩

private theorem archimedeanTensorTest_apply (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (b : ∀ v : InfinitePlace F, C_c(GL (Fin n) v.Completion, ℂ)) (a : AdelicGL F n) :
    archimedeanTensorTest F n b (AdelicGL.infinite F n a) =
      ∏ v : InfinitePlace F, b v
        (Matrix.GeneralLinearGroup.map (adeleProjection F (.inl v)).toRingHom a) := by
  apply Finset.prod_congr rfl
  intro v _
  congr 1

section Assembly

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) (s : Finset (FinitePlace F))
  (U : (i : Place F) → Subgroup (PlaceGroupPoints F G i))

/-- Local infinite factors, selected finite factors and the prescribed integral tail. -/
def tensorLocalFactors
    (b : ∀ v : InfinitePlace F, PlaceGroupPoints F G (.inl v) → ℂ)
    (f : ∀ v : s, PlaceGroupPoints F G (.inr v.1) → ℂ) :
    (i : Place F) → PlaceGroupPoints F G i → ℂ := by
  classical
  exact fun i => match i with
    | .inl v => b v
    | .inr v => if hv : v ∈ s then f ⟨v, hv⟩ else (U (.inr v) : Set _).indicator (fun _ => 1)

private theorem isAdelicFactorization_assembly
    (b : ∀ v : InfinitePlace F, PlaceGroupPoints F G (.inl v) → ℂ)
    (f : ∀ v : s, PlaceGroupPoints F G (.inr v.1) → ℂ)
    (a t : AdelicGroupPoints F G → ℂ)
    (ha : ∀ g, a g = ∏ v, b v (AdelicGroupPoints.atPlace F G (.inl v) g))
    (ht : ∀ g, t g = {x : AdelicGroupPoints F G | ∀ v ∉ s,
        AdelicGroupPoints.atPlace F G (.inr v) x ∈ U (.inr v)}.indicator
      (fun x => ∏ v : s, f v (AdelicGroupPoints.atPlace F G (.inr v.1) x)) g) :
    IsAdelicFactorization F (numberFieldLevelPlaces F s) (tensorLocalFactors F G s U b f) U
      (fun g => a g * t g) := by
  classical
  intro g
  let good : Set (AdelicGroupPoints F G) := {x | ∀ v ∉ s,
    AdelicGroupPoints.atPlace F G (.inr v) x ∈ U (.inr v)}
  have htail : {x : AdelicGroupPoints F G | ∀ i ∉ numberFieldLevelPlaces F s,
      AdelicGroupPoints.atPlace F G i x ∈ U i} = good := by
    ext x
    constructor
    · exact fun h v hv => h (.inr v) (fun h' => hv ((finite_mem_numberFieldLevelPlaces F s v).mp h'))
    · intro h i hi
      cases i with
      | inl v => exact (hi (infinite_mem_numberFieldLevelPlaces F s v)).elim
      | inr v => exact h v (fun hv => hi ((finite_mem_numberFieldLevelPlaces F s v).mpr hv))
  change a g * t g = _
  rw [htail, ht g]
  by_cases h : g ∈ good
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ha g, numberFieldLevelPlaces,
      Finset.prod_disjSum]
    congr 1
    rw [← Finset.prod_attach s]
    apply Finset.prod_congr rfl
    intro v _
    simp only [tensorLocalFactors, dite_eq_left v.2]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

end Assembly

section Base

variable (K : Type u) [Field K] [NumberField K] (n : ℕ) (s : Finset (FinitePlace K))

local notation "G" => cyclicBaseGroup K n
local notation "M" => GeneralLinearGroupPoints.adelicHomeomorph K n

/-- The explicit local factors of the tensor test on the actual base group. -/
def baseTensorLocalFactors (b : ∀ v : InfinitePlace K, C_c(GL (Fin n) v.Completion, ℂ))
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) :
    (i : Place K) → PlaceGroupPoints K G i → ℂ :=
  tensorLocalFactors K G s (glIntegralFamily K n)
    (fun v x => b v (localGLEquiv K n (.inl v) x))
    (fun v x => f v (localGLEquiv K n (.inr v.1) x))

/-- The full base tensor test has its prescribed factors and integral tail. -/
theorem baseTensor_isAdelicFactorization
    (b : ∀ v : InfinitePlace K, C_c(GL (Fin n) v.Completion, ℂ))
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v)) :
    IsAdelicFactorization K (numberFieldLevelPlaces K s) (baseTensorLocalFactors K n s b f)
      (glIntegralFamily K n) (fun g => test K n s (archimedeanTensorTest K n b) f (M g)) := by
  classical
  have htest (g : AdelicGroupPoints K G) : test K n s (archimedeanTensorTest K n b) f (M g) =
      archimedeanTensorTest K n b (AdelicGL.infinite K n (M g)) *
        finiteSchwartzTest K n s f (AdelicGL.finite K n (M g)) := by
    rw [test_apply, finiteSchwartzTest_apply, mul_assoc]
    rfl
  simp_rw [htest]
  refine isAdelicFactorization_assembly K G s _ _ _ _ _ (fun g => ?_) (fun g => ?_)
  · rw [archimedeanTensorTest_apply]
    apply Finset.prod_congr rfl
    intro v _
    exact congrArg (b v) (Langlands.GroupScheme.GeneralLinear.affinePointsEquiv_naturality
      (n := Fin n) (R := CommRingCat.of K) (CommAlgCat.ofHom (adeleProjection K (.inl v))) g).symm
  · rw [finiteSchwartzTest_apply]
    have hp (v : FinitePlace K) :
        FiniteAdelicGL.localProjection K n v (AdelicGL.finite K n (M g)) =
          localGLEquiv K n (.inr v) (AdelicGroupPoints.atPlace K G (.inr v) g) :=
      finiteComponent_adelicHomeomorph K n v g
    simp_rw [hp]
    let a := finiteAway K n s (AdelicGL.finite K n (M g))
    have htail : a ∈ FiniteAdelicGL.awayIntegral K n (· ∈ s) ↔ ∀ v ∉ s,
        AdelicGroupPoints.atPlace K G (.inr v) g ∈ glIntegralFamily K n (.inr v) := by
      rw [FiniteAdelicGL.mem_awayIntegral]
      simp only [a, finiteAway_apply, hp]
      exact ⟨fun h v hv => h ⟨v, hv⟩, fun h v => h v.1 v.2⟩
    by_cases h : a ∈ FiniteAdelicGL.awayIntegral K n (· ∈ s)
    · rw [awayCharacteristic_of_mem K n s h, mul_one, Set.indicator_of_mem]
      exact htail.mp h
    · have hg : g ∉ {x : AdelicGroupPoints K G | ∀ v ∉ s,
          AdelicGroupPoints.atPlace K G (.inr v) x ∈ glIntegralFamily K n (.inr v)} :=
        fun hg => h (htail.mpr hg)
      rw [show awayCharacteristic K n s a = 0 from Set.indicator_of_notMem h _,
        mul_zero, Set.indicator_of_notMem hg]

end Base

section Weil

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

private def infiniteAboveEquiv : (Σ v : InfinitePlace K, InfinitePlacesAbove L v) ≃ InfinitePlace L where
  toFun p := p.2.1
  invFun w := ⟨w.comap (algebraMap K L), ⟨w, ⟨rfl⟩⟩⟩
  left_inv := by
    rintro ⟨v, w, hw⟩
    let := hw
    have h := NumberField.InfinitePlace.LiesOver.comap_eq w v
    cases h
    rfl
  right_inv _ := rfl

local instance (F : Type u) [Field F] (n : ℕ) : IsAffine (cyclicBaseGroup F n).X.left :=
  Langlands.GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance (F : Type u) [Field F] (n : ℕ) : Smooth (cyclicBaseGroup F n).X.hom :=
  Langlands.GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable [FiniteDimensional K L] (n : ℕ) (s : Finset (FinitePlace K))

local notation "W" => cyclicWeilGroup K L n
local notation "SU" => numberFieldExceptionalPreimage (L := L) s
local notation "Φ" => cyclicWeilAdelicMap K L n

/-- The local infinite factor groups the tests at the actual places above one base place. -/
def weilInfiniteTensorLocal (b : ∀ w : InfinitePlace L, C_c(GL (Fin n) w.Completion, ℂ))
    (v : InfinitePlace K) (x : PlaceGroupPoints K W (.inl v)) : ℂ :=
  ∏ w : InfinitePlacesAbove L v, b w.1
    (Matrix.GeneralLinearGroup.map (infiniteWeilCoefficient K L v w)
      (localPointsEquiv K L n (.inl v) x))

/-- The explicit grouped local factors of the upper tensor on the Weil group. -/
def weilTensorLocalFactors (b : ∀ w : InfinitePlace L, C_c(GL (Fin n) w.Completion, ℂ))
    (f : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) :
    (i : Place K) → PlaceGroupPoints K W i → ℂ :=
  tensorLocalFactors K W s (localIntegralFamily K L n)
    (weilInfiniteTensorLocal K L n b) (weilFiniteTensorLocal K L n s f)

/-- The full upper tensor test pulls back to a test factored over the base places. -/
theorem weilTensor_isAdelicFactorization
    (b : ∀ w : InfinitePlace L, C_c(GL (Fin n) w.Completion, ℂ))
    (f : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) :
    IsAdelicFactorization K (numberFieldLevelPlaces K s) (weilTensorLocalFactors K L n s b f)
      (localIntegralFamily K L n) (fun g => test L n SU (archimedeanTensorTest L n b) f (Φ g)) := by
  classical
  have htest (g : AdelicGroupPoints K W) : test L n SU (archimedeanTensorTest L n b) f (Φ g) =
      archimedeanTensorTest L n b (AdelicGL.infinite L n (Φ g)) *
        finiteSchwartzTest L n SU f (AdelicGL.finite L n (Φ g)) := by
    rw [test_apply, finiteSchwartzTest_apply, mul_assoc]
    rfl
  simp_rw [htest]
  refine isAdelicFactorization_assembly K W s _ _ _ _ _ (fun g => ?_)
    (weilFiniteGlobalizationTensor_apply K L n s f)
  rw [archimedeanTensorTest_apply]
  let F (w : InfinitePlace L) := b w
    (Matrix.GeneralLinearGroup.map (adeleProjection L (.inl w)).toRingHom (Φ g))
  let e := infiniteAboveEquiv K L
  change (∏ w, F w) = _
  rw [← Fintype.prod_equiv e (F ∘ e) F (fun _ => rfl), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun w _ => ?_
  exact congrArg (b w.1) (cyclicWeilAdelicMap_infiniteProjection K L n v w g)


/-- The full tensors on the lower and upper matrix groups give adelic factorizations
at the same base level and with the original integral tail subgroups. -/
def BaseChangeGlobalizationTensorStatement
    (bK : ∀ v : InfinitePlace K, C_c(GL (Fin n) v.Completion, ℂ))
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v))
    (bL : ∀ w : InfinitePlace L, C_c(GL (Fin n) w.Completion, ℂ))
    (fL : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) : Prop :=
  IsAdelicFactorization K (numberFieldLevelPlaces K s) (baseTensorLocalFactors K n s bK fK)
    (glIntegralFamily K n) (fun g => test K n s (archimedeanTensorTest K n bK) fK
      (GeneralLinearGroupPoints.adelicHomeomorph K n g)) ∧
  IsAdelicFactorization K (numberFieldLevelPlaces K s) (weilTensorLocalFactors K L n s bL fL)
    (localIntegralFamily K L n) (fun g => test L n SU (archimedeanTensorTest L n bL) fL (Φ g))

theorem baseChangeGlobalizationTensor
    (bK : ∀ v : InfinitePlace K, C_c(GL (Fin n) v.Completion, ℂ))
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v))
    (bL : ∀ w : InfinitePlace L, C_c(GL (Fin n) w.Completion, ℂ))
    (fL : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) :
    BaseChangeGlobalizationTensorStatement K L n s bK fK bL fL :=
  ⟨baseTensor_isAdelicFactorization K n s bK fK,
    weilTensor_isAdelicFactorization K L n s bL fL⟩

end Weil

end Langlands.TraceFormula
