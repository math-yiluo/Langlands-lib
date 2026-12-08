import Langlands.BaseChange.CyclicInductionArchimedeanKernel
import Langlands.TraceFormula.ArchimedeanTensorSmooth
import Langlands.TraceFormula.CyclicInductionSplitSquareTests

/-! # Split archimedean squares at infinite places of number fields -/

noncomputable section

open MeasureTheory Topology ComplexConjugate
open scoped CompactlySupported ContDiff Manifold Matrix.Norms.Operator
open scoped Langlands.TraceFormula.PlaceCompletion TensorProduct NumberField.LiesOver

namespace Langlands.TraceFormula

open NumberField NumberField.InfinitePlace
open Langlands.Archimedean Langlands.BaseChange Langlands.GeneralLinear Langlands.JacquetLanglands
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicFunctoriality

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

section Coordinates

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (m : ℕ)

private def infiniteWeilRegroup :
    (∀ w : InfinitePlace L, GeneralLinear m w.Completion) ≃ₜ*
      ∀ p : InfinitePlace K, ∀ q : InfinitePlacesAbove L p, GeneralLinear m q.1.Completion := by
  let res (w : InfinitePlace L) := w.comap (algebraMap K L)
  let above (w : InfinitePlace L) : InfinitePlacesAbove L (res w) := ⟨w, ⟨rfl⟩⟩
  exact
    { toFun := fun f _ w => f w.1
      invFun := fun f w => f (res w) (above w)
      left_inv := fun _ => rfl
      right_inv := by
        intro f
        funext p q
        obtain ⟨w, hw⟩ := q
        have he : res w = p := InfinitePlace.LiesOver.comap_eq w p
        change f (res w) (above w) = f p ⟨w, hw⟩
        subst p
        rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun _ => continuous_pi fun q => continuous_apply q.1
      continuous_invFun := continuous_pi fun w =>
        (continuous_apply (above w)).comp (continuous_apply (res w)) }

/-- The infinite upper adelic group in its completed Weil coordinates, grouped
over the infinite places of the base. -/
def infiniteWeilProductCoordinates : InfiniteAdelicGL L m ≃ₜ*
    ∀ p : InfinitePlace K, GeneralLinear m (LocalBaseChangeAlgebra K L (.inl p)) := by
  let e (p : InfinitePlace K) := (infiniteWeilMatrixCoordinates K L p m).symm
  let ePi : (∀ p : InfinitePlace K, ∀ q : InfinitePlacesAbove L p, GeneralLinear m q.1.Completion)
      ≃ₜ* ∀ p : InfinitePlace K, GeneralLinear m (LocalBaseChangeAlgebra K L (.inl p)) :=
    { toMulEquiv := MulEquiv.piCongrRight fun p => (e p).toMulEquiv
      continuous_toFun := continuous_pi fun p => (e p).continuous.comp (continuous_apply p)
      continuous_invFun := continuous_pi fun p => (e p).symm.continuous.comp (continuous_apply p) }
  exact (infiniteAdelicGLCoordinates L m).trans ((infiniteWeilRegroup K L m).trans ePi)

@[simp] theorem infiniteWeilProductCoordinates_apply (g : InfiniteAdelicGL L m)
    (p : InfinitePlace K) :
    infiniteWeilProductCoordinates K L m g p = infiniteLocalGL K L m p g := rfl

end Coordinates

section Place

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ} (p : InfinitePlace K)

set_option hygiene false in local notation "Fᵥ" => placeCompletion K (Sum.inl p)
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inl p)
set_option hygiene false in local notation "Gᵥ" => GeneralLinear (m * d) Fᵥ
set_option hygiene false in local notation "Hᵥ" => GeneralLinear m Eᵥ

private local instance modelGLMeasurable (A : Type) [RCLike A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance modelGLBorel (A : Type) [RCLike A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

variable [MeasurableSpace Gᵥ] [BorelSpace Gᵥ] [MeasurableSpace Hᵥ] [BorelSpace Hᵥ]

/-- At an infinite place where the cyclic algebra splits, the weighted matched
tests can be chosen smooth with an upper correlation kernel having a positive
slice supported inside any given identity neighborhood. -/
def CyclicInductionInfiniteSplitSquareStatement
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (σ : L ≃ₐ[K] L) (e₀ : L) (ϖ : Gᵥ →* Circle) : Prop :=
  0 < m → IsCyclicAlgebra σ d → χ.HasPrescribedInfinityComponent 1 →
  (∃ e : Eᵥ ≃ₐ[Fᵥ] (Fin d → Fᵥ), ∀ z, e (tensorFactorAut Fᵥ σ z) = splitCyclicShift Fᵥ d (e z)) →
  e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ → (∀ g, ϖ g = 1) →
  ∀ (μG : Measure Gᵥ) [μG.IsHaarMeasure] (μH : Measure Hᵥ) [μH.IsHaarMeasure]
    (W : Set Hᵥ), W ∈ 𝓝 (1 : Hᵥ) →
  ∃ (φ : C_c(Gᵥ, ℂ)) (f : C_c(Hᵥ, ℂ))
    (P : Type) (_ : TopologicalSpace P) (_ : T2Space P) (_ : SecondCountableTopology P)
    (_ : MeasurableSpace P) (_ : BorelSpace P) (ν : Measure P)
    (_ : IsFiniteMeasureOnCompacts ν) (_ : ν.IsOpenPosMeasure) (_ : SigmaFinite ν)
    (β : C_c(P × Hᵥ, ℂ)) (q : P) (s : ℝ),
    0 < s ∧ IsSmoothInfiniteLocalTest p φ ∧
    (fun g => f (infiniteLocalGL K L m p g)) ∈ ArchimedeanGL.smoothFunctions L m ∧
    AreWeightedTransferMatching
      (algebraRestrictionEmbedding (show Module.Basis (Fin d) Fᵥ Eᵥ from b.baseChange Fᵥ) m)
      ϖ (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl p)) μG μH φ f ∧
    (∀ x, f x = (s : ℂ) * ∫ z : P × Hᵥ, conj (β z) * β (z.1, z.2 * x) ∂ν.prod μH) ∧
    (∀ x, 0 ≤ (β (q, x)).re ∧ (β (q, x)).im = 0) ∧
    0 < (β (q, (1 : Hᵥ))).re ∧ (∀ x ∉ W, β (q, x) = 0)

set_option maxHeartbeats 3200000 in
private theorem infiniteSplitSquare_of_ringEquiv {A : Type} [RCLike A]
    [CompactSpace (unitaryCompact A (m * d))] (hm : 0 < m)
    (a : Fᵥ ≃+* A) (ha : Continuous a) (ha' : Continuous a.symm)
    (hHaar : ∀ (μG : Measure (GeneralLinear (m * d) A)) [μG.IsHaarMeasure]
      (μM : Measure ((cyclicInductionSplitBlockShape m d hm).Levi A)) [μM.IsHaarMeasure],
      ArchimedeanParabolicHaarDataStatement (cyclicInductionSplitBlockShape m d hm) μG μM)
    (haF : ∀ x : Fᵥ, cyclicInductionPlaceAbs (.inl p) x = |Algebra.norm ℝ (a x)|)
    (hSmooth : ∀ φ : C_c(Gᵥ, ℂ),
      ContMDiff (matrixModel A (m * d)) 𝓘(ℝ, ℂ) ∞
        (fun g => φ ((generalLinearRingEquiv (n := m * d) a ha ha').symm g)) →
      IsSmoothInfiniteLocalTest p φ)
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχArch : χ.HasPrescribedInfinityComponent 1) (σ : L ≃ₐ[K] L) (hσ : IsCyclicAlgebra σ d)
    (e : Eᵥ ≃ₐ[Fᵥ] (Fin d → Fᵥ))
    (heShift : ∀ z, e (tensorFactorAut Fᵥ σ z) = splitCyclicShift Fᵥ d (e z))
    (e₀ : L) (he₀ : e₀ ≠ 0) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (ϖ : Gᵥ →* Circle) (hϖ : ∀ g, ϖ g = 1)
    (μG : Measure Gᵥ) [μG.IsHaarMeasure] (μH : Measure Hᵥ) [μH.IsHaarMeasure]
    (W : Set Hᵥ) (hW : W ∈ 𝓝 (1 : Hᵥ)) :
    ∃ (φ : C_c(Gᵥ, ℂ)) (f : C_c(Hᵥ, ℂ))
      (P : Type) (_ : TopologicalSpace P) (_ : T2Space P) (_ : SecondCountableTopology P)
      (_ : MeasurableSpace P) (_ : BorelSpace P) (ν : Measure P)
      (_ : IsFiniteMeasureOnCompacts ν) (_ : ν.IsOpenPosMeasure) (_ : SigmaFinite ν)
      (β : C_c(P × Hᵥ, ℂ)) (q : P) (s : ℝ),
      0 < s ∧ IsSmoothInfiniteLocalTest p φ ∧
      (fun g => f (infiniteLocalGL K L m p g)) ∈ ArchimedeanGL.smoothFunctions L m ∧
      AreWeightedTransferMatching
        (algebraRestrictionEmbedding (show Module.Basis (Fin d) Fᵥ Eᵥ from b.baseChange Fᵥ) m)
        ϖ (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl p)) μG μH φ f ∧
      (∀ x, f x = (s : ℂ) * ∫ z : P × Hᵥ, conj (β z) * β (z.1, z.2 * x) ∂ν.prod μH) ∧
      (∀ x, 0 ≤ (β (q, x)).re ∧ (β (q, x)).im = 0) ∧
      0 < (β (q, (1 : Hᵥ))).re ∧ (∀ x ∉ W, β (q, x) = 0) := by
  let : IsTopologicalRing Fᵥ := inferInstanceAs (IsTopologicalRing p.Completion)
  let κF := cyclicInductionPlaceCharacter χ hχ (.inl p)
  have hκ (x : Fᵥˣ) : κF x = 1 := by
    apply Circle.ext
    change (χ.infiniteComponent p x : ℂ) = 1
    rw [χ.infiniteComponent_eq_one_of_hasPrescribedInfinityComponent_one hχArch p]
    rfl
  let σᵥ : Eᵥ ≃ₐ[Fᵥ] Eᵥ := tensorFactorAut Fᵥ σ
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hσᵥ : IsCyclicAlgebra σᵥ d := hσ.scalarExtension Fᵥ
  let e₀ᵥ : Eᵥ := Algebra.TensorProduct.includeRight e₀
  have he₀ᵥ : IsUnit e₀ᵥ :=
    (isUnit_iff_ne_zero.mpr he₀).map (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ)
  have hEigᵥ : σᵥ e₀ᵥ = (-1) ^ (m * (d - 1)) * e₀ᵥ := by
    change (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ) (σ e₀) = _
    rw [hEig, map_mul, map_pow, map_neg, map_one]
  let aF : p.Completion →* ℝ :=
    { toFun := cyclicInductionPlaceAbs (.inl p)
      map_one' := by change ‖(1 : p.Completion)‖ ^ p.mult = 1; simp
      map_mul' x y := by change ‖x * y‖ ^ p.mult = ‖x‖ ^ p.mult * ‖y‖ ^ p.mult; rw [norm_mul, mul_pow] }
  have he := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hTests := cyclicInductionSplitSquareTests (F := Fᵥ) (E := Eᵥ) (A := A)
    hm a ha ha' e he he' (b.baseChange Fᵥ) ϖ hHaar σᵥ hσᵥ
    heShift e₀ᵥ he₀ᵥ hEigᵥ aF haF κF hκ hϖ
  have h := hTests μG μH W hW
  obtain ⟨φ, f, β, κ, s, hκHaar, hs, hMatch, hφ, hf, hCorr, hPos, hOne, hSupp⟩ := h
  let C := unitaryCompact A (m * d)
  let : SecondCountableTopology (Matrix (Fin (m * d)) (Fin (m * d)) A) :=
    inferInstanceAs (SecondCountableTopology (Fin (m * d) → Fin (m * d) → A))
  let : SecondCountableTopology (GeneralLinear (m * d) A) :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology _
  let : BorelSpace C := inferInstanceAs (BorelSpace (unitaryCompact A (m * d)))
  let : κ.IsHaarMeasure := hκHaar
  let : IsFiniteMeasure κ := inferInstance
  exact ⟨φ, f, C × C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    κ.prod κ, inferInstance, inferInstance, inferInstance, β, (1, 1), s, hs, hSmooth φ hφ,
    mem_smoothFunctions_infiniteLocalGL hm p a ha ha' e he he' f hf, hMatch, hCorr, hPos,
    hOne, hSupp⟩

set_option maxHeartbeats 4500000 in
theorem cyclicInductionInfiniteSplitSquare
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (σ : L ≃ₐ[K] L) (e₀ : L) (ϖ : Gᵥ →* Circle) :
    CyclicInductionInfiniteSplitSquareStatement p b χ hχ σ e₀ ϖ := by
  intro hm hσ hχArch hSplit he₀ hEig hϖ μG _ μH _ W hW
  obtain ⟨e, heShift⟩ := hSplit
  rcases p.isReal_or_isComplex with hp | hp
  · let a : Fᵥ ≃+* ℝ := Completion.ringEquivRealOfIsReal hp
    let aIso := Completion.isometryEquivRealOfIsReal hp
    refine infiniteSplitSquare_of_ringEquiv p hm a aIso.continuous aIso.symm.continuous
      (fun μ _ ν _ => realArchimedeanParabolicHaarData _ μ ν) ?_ ?_ b χ hχ hχArch σ hσ
      e heShift e₀ he₀ hEig ϖ hϖ μG μH W hW
    · intro x
      have hnorm : ‖a x‖ = ‖(show p.Completion from x)‖ :=
        aIso.isometry.norm_map_of_map_zero (map_zero a) x
      change ‖(show p.Completion from x)‖ ^ p.mult = |Algebra.norm ℝ (a x)|
      rw [Algebra.norm_self, MonoidHom.id_apply, ← Real.norm_eq_abs, hnorm,
        InfinitePlace.mult, ite_eq_left hp, pow_one]
    · intro φ hφ
      exact ⟨fun _ => hφ, fun hc => (not_isReal_iff_isComplex.mpr hc hp).elim⟩
  · let a : Fᵥ ≃+* ℂ := Completion.ringEquivComplexOfIsComplex hp
    let aIso := Completion.isometryEquivComplexOfIsComplex hp
    refine infiniteSplitSquare_of_ringEquiv p hm a aIso.continuous aIso.symm.continuous
      (fun μ _ ν _ => complexArchimedeanParabolicHaarData _ μ ν) ?_ ?_ b χ hχ hχArch σ hσ
      e heShift e₀ he₀ hEig ϖ hϖ μG μH W hW
    · intro x
      have hnorm : ‖a x‖ = ‖(show p.Completion from x)‖ :=
        aIso.isometry.norm_map_of_map_zero (map_zero a) x
      change ‖(show p.Completion from x)‖ ^ p.mult = |Algebra.norm ℝ (a x)|
      rw [Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _),
        Complex.normSq_eq_norm_sq, hnorm, InfinitePlace.mult,
        ite_eq_right (not_isReal_iff_isComplex.mpr hp)]
    · intro φ hφ
      exact ⟨fun hr => (not_isReal_iff_isComplex.mpr hp hr).elim, fun _ => hφ⟩

end Place

end Langlands.TraceFormula
