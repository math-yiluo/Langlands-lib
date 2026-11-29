import Langlands.TraceFormula.UnramifiedInfiniteCyclicSplit
import Langlands.TraceFormula.InfiniteSplitSmoothingPowers
import Langlands.TraceFormula.WeilAdelicLocalCoordinates

/-! # Split matching of tensors in the actual infinite completion coordinates -/

noncomputable section

universe u v w

open MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open scoped TensorProduct CompactlySupported NumberField.LiesOver

namespace Langlands.TraceFormula

set_option maxRecDepth 2048
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

/-- A homomorphism to the coefficient field evaluates one component of a finite product. -/
private theorem eval_of_const_pi {R : Type u} [Field R] {I : Type v} [Fintype I]
    (f : (I → R) →ₐ[R] R) : ∃ i : I, ∀ x : I → R, f x = x i := by
  classical
  have hsum : (∑ i : I, Pi.single i (1 : R)) = (1 : I → R) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_pi_single]
    simp
  obtain ⟨i, hi⟩ : ∃ i, f (Pi.single i 1) ≠ 0 := by
    by_contra! h
    have h' := congrArg f hsum
    rw [map_sum, map_one, Finset.sum_eq_zero (fun j _ => h j)] at h'
    exact zero_ne_one h'
  let e : I → R := Pi.single i 1
  have hmul (x : I → R) : e * x = Pi.single i (x i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [e]
    · simp [e, Pi.single_eq_of_ne h]
  have he : f e = 1 := by
    apply mul_left_cancel₀ hi
    rw [← map_mul, hmul, mul_one]
    simp [e]
  refine ⟨i, fun x => ?_⟩
  have hscale : algebraMap R (I → R) (x i) * e = Pi.single i (x i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [e]
    · simp [e, Pi.single_eq_of_ne h]
  calc
    f x = f (e * x) := by rw [map_mul, he, one_mul]
    _ = f (algebraMap R (I → R) (x i) * e) := by rw [hmul, hscale]
    _ = x i := by rw [map_mul, f.commutes, he, mul_one, Algebra.algebraMap_self_apply]

/-- An algebra isomorphism between finite products of the base field reindexes the factors. -/
private theorem exists_reindex_of_const_pi {R : Type u} [Field R] {I : Type v} [Fintype I]
    {J : Type w} [Fintype J] (e : (I → R) ≃ₐ[R] (J → R)) :
    ∃ p : J ≃ I, ∀ (x : I → R) (j : J), e x j = x (p j) := by
  classical
  choose a ha using fun j : J => eval_of_const_pi
    ((Pi.evalAlgHom R (fun _ : J => R) j).comp e.toAlgHom)
  choose b hb using fun i : I => eval_of_const_pi
    ((Pi.evalAlgHom R (fun _ : I => R) i).comp e.symm.toAlgHom)
  have ha' (j : J) (x : I → R) : e x j = x (a j) := ha j x
  have hb' (i : I) (y : J → R) : e.symm y i = y (b i) := hb i y
  have hba (j : J) : b (a j) = j := by
    by_contra hj
    let y : J → R := Pi.single j 1
    have h : e (e.symm y) j = y j := congrFun (e.apply_symm_apply y) j
    rw [ha', hb'] at h
    exact zero_ne_one (by simpa only [y, Pi.single_eq_of_ne hj, Pi.single_eq_same] using h)
  have hab (i : I) : a (b i) = i := by
    by_contra hi
    let x : I → R := Pi.single i 1
    have h : e.symm (e x) i = x i := congrFun (e.symm_apply_apply x) i
    rw [hb', ha'] at h
    exact zero_ne_one (by simpa only [x, Pi.single_eq_of_ne hi, Pi.single_eq_same] using h)
  exact ⟨⟨a, b, hba, hab⟩, fun x j => ha' j x⟩

section ActualFactors

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsUnramifiedAtInfinitePlaces K L]
  (a : NumberField.InfinitePlace K) (n : ℕ)

set_option hygiene false in
local notation "F∞" => a.Completion
set_option hygiene false in
local notation "E∞" => LocalBaseChangeAlgebra K L (Sum.inl a)
set_option hygiene false in
local notation "Places" => InfinitePlacesAbove L a

local instance : Algebra F∞ E∞ := LocalBaseChangeAlgebra.algebra K L (Sum.inl a)

/-- The coordinate at an actual upper completion, read back over the base completion. -/
def infiniteSplitActualCoefficient (q : Places) : E∞ →+* F∞ :=
  let e := infiniteUnramifiedCompletionEquiv a q.1 (NumberField.InfinitePlace.isUnramified K q.1)
  e.symm.toRingHom.comp (infiniteWeilCoefficient K L a q)

/-- The identical-factor product test, using the actual upper places above `a`. -/
def infiniteSplitActualTensor (f : GeneralLinear n F∞ → ℂ) (x : GeneralLinear n E∞) : ℂ :=
  ∏ q : Places, f (Matrix.GeneralLinearGroup.map (infiniteSplitActualCoefficient K L a q) x)

private theorem infiniteSplitActualTensor_eq_cyclic (m : ℕ)
    (c : E∞ ≃ₐ[F∞] (Fin (m + 1) → F∞)) (f : GeneralLinear n F∞ → ℂ) :
    infiniteSplitActualTensor K L a n f =
      fun x => ∏ i, f (infiniteSplitMatrixCoordinates K L a n m c x i) := by
  classical
  let e (q : Places) := infiniteUnramifiedCompletionEquiv a q.1
    (NumberField.InfinitePlace.isUnramified K q.1)
  let c' : E∞ ≃ₐ[F∞] (Places → F∞) := (infiniteTensorEquiv (L := L) a).trans
    (AlgEquiv.piCongrRight fun q => (e q).symm)
  obtain ⟨p, hp⟩ := exists_reindex_of_const_pi (c.symm.trans c')
  have h (x : E∞) (q : Places) : c' x q = c x (p q) := by
    simpa only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] using hp (c x) q
  have hm (x : GeneralLinear n E∞) (q : Places) :
      Matrix.GeneralLinearGroup.map (infiniteSplitActualCoefficient K L a q) x =
        infiniteSplitMatrixCoordinates K L a n m c x (p q) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact h (x i j) q
  funext x
  simp only [infiniteSplitActualTensor, hm]
  exact Fintype.prod_equiv p _ _ fun _ => rfl

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

/-- At an infinite base place unramified in the cyclic extension, the tensor over the
actual upper completions and the corresponding ordered convolution downstairs are
concordant. Their positive smoothing powers remain concordant for the same measures. -/
def InfiniteActualFactorConcordanceStatement (σ : L ≃ₐ[K] L) (m : ℕ)
    (μF : Measure (GeneralLinear n F∞)) [μF.IsHaarMeasure]
    (f : C_c(GeneralLinear n F∞, ℂ)) : Prop :=
  IsCyclicAlgebra σ (m + 1) →
  let φ := infiniteSplitActualTensor K L a n f
  let b := positiveConvolutionPower μF f m
  let θ : E∞ ≃ₐ[F∞] E∞ :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F∞ ≃ₐ[F∞] F∞) σ :
      (F∞ ⊗[K] L) ≃ₐ[F∞] (F∞ ⊗[K] L))
  ∃ (μE : Measure (GeneralLinear n E∞)) (hμE : μE.IsHaarMeasure),
    letI := hμE
    (Continuous φ ∧ HasCompactSupport φ) ∧ (Continuous b ∧ HasCompactSupport b) ∧
    ∀ k : ℕ,
      AreConcordant θ (m + 1) μF μE
        (positiveConvolutionPower μE φ k) (positiveConvolutionPower μF b k)

theorem infiniteActualFactorConcordance (σ : L ≃ₐ[K] L) (m : ℕ)
    (μF : Measure (GeneralLinear n F∞)) [μF.IsHaarMeasure]
    (f : C_c(GeneralLinear n F∞, ℂ)) :
    InfiniteActualFactorConcordanceStatement K L a n σ m μF f := by
  intro hσ
  obtain ⟨c, hc⟩ := unramifiedInfiniteCyclicSplit K L σ (m + 1) hσ a
  have h := infiniteSplitSmoothingPowers K L a σ n m c hc μF f f.continuous f.hasCompactSupport
  let κ := infiniteSplitMatrixCoordinates K L a n m c
  let μE := Measure.map κ.symm (Measure.pi fun _ : Fin (m + 1) => μF)
  obtain ⟨hμE, hφ, hb, hmatch⟩ := h
  refine ⟨μE, hμE, ?_⟩
  rw [infiniteSplitActualTensor_eq_cyclic K L a n m c f]
  exact ⟨hφ, hb, hmatch⟩

end ActualFactors

end Langlands.TraceFormula
