import Langlands.Automorphic.LocalDeterminantCharacter
import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers
import Langlands.BaseChange.CyclicKappaGlobalCharacter
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.Global.Arithmetic.CyclicFiniteLocalNormKernel
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof
import Langlands.Global.Arithmetic.UnramifiedInfiniteNormCharacter
import Langlands.Global.Factors.HeckeFiniteRamification
import Langlands.TraceFormula.GeneralLinearDeterminantCuspidalTrace

/-! # Global and local parameters for the cyclic induction trace comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicGroupPoints
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe uF uE

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {χ : HeckeCharacter F}

/-- The finite component of a norm-kernel Hecke character, with values in the circle. -/
def normKernelFinitePlaceCircle (hχ : χ.HasNormKernel E) (v : FinitePlace F) :
    (FiniteCompletion F v)ˣ →ₜ* Circle :=
  finiteOrderCircleCharacter (χ.finiteComponent v) (N := Module.finrank F E) Module.finrank_pos
    (fun a => by
      have h := congrArg (fun ξ : HeckeCharacter F => ξ (finiteClassInclusion F v a))
        (hχ.isTrivialOnNorm.pow_finrank_eq_one E)
      change χ (finiteClassInclusion F v a) ^ Module.finrank F E = 1
      simpa only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun, Pi.one_apply]
        using h)

@[simp]
theorem toUnits_normKernelFinitePlaceCircle (hχ : χ.HasNormKernel E) (v : FinitePlace F)
    (a : (FiniteCompletion F v)ˣ) :
    Circle.toUnits (normKernelFinitePlaceCircle hχ v a) = χ.finiteComponent v a :=
  toUnits_finiteOrderCircleCharacter _ _ _ a

/-- The circle-valued restriction has kernel the actual local norm group. -/
theorem normKernelFinitePlaceCircle_ker [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
    (hχ : χ.HasNormKernel E) (v : FinitePlace F) (w : FinitePlace E)
    [w.asIdeal.LiesOver v.asIdeal] :
    (normKernelFinitePlaceCircle hχ v).toMonoidHom.ker =
      LocalClassField.normSubgroup (FiniteCompletion F v) (FiniteCompletion E w) := by
  ext a
  have hn := SetLike.ext_iff.mp (HeckeCharacter.finiteComponent_ker_eq_localNorm v w hχ) a
  change normKernelFinitePlaceCircle hχ v a = 1 ↔
    a ∈ LocalClassField.normSubgroup (FiniteCompletion F v) (FiniteCompletion E w)
  rw [← circleToUnits_injective.eq_iff, toUnits_normKernelFinitePlaceCircle, map_one]
  exact hn

private local instance traceParametersAffine (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance traceParametersSmooth (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The local determinant weight in matrix coordinates uses the same circle character. -/
theorem adelicUnitaryDeterminant_ofPlace_eq_normKernelFinitePlaceCircle
    (hχ : χ.HasNormKernel E) (n : ℕ) (v : FinitePlace F)
    (g : PlaceGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F))
      (.inr v)) :
    adelicUnitaryDeterminant F n χ hχ.hasFiniteOrder (ofPlace F _ (.inr v) g) =
      normKernelFinitePlaceCircle hχ v
        (GeneralLinear.determinant (localGLHomeomorph F n (.inr v) g)) := by
  apply Circle.coe_injective
  refine (adelicUnitaryDeterminant_ofPlace F n χ hχ.hasFiniteOrder v g).trans ?_
  let x : FiniteLocalGL F n v := localGLHomeomorph F n (.inr v) g
  have h := χ.finiteLocalDeterminant_eq_finiteComponent_det n v x
  exact (congrArg Units.val h).trans
    (congrArg Units.val (toUnits_normKernelFinitePlaceCircle hχ v
      (GeneralLinear.determinant x))).symm

/-- Choose rational parameters and a common norm-kernel character for the trace
comparison. At each unique finite place the sign equation is preserved by completion. -/
def CyclicInductionTraceParametersStatement [IsUnramifiedAtInfinitePlaces F E]
    (σ : E ≃ₐ[F] E) (l n : ℕ) (hcyc : IsCyclicAlgebra σ l) : Prop :=
  letI : Module.Finite F E := hcyc.1
  letI : IsGalois F E := hcyc.isGalois_and_zpowers.1
  ∃ (χ : HeckeCharacter F) (_ : χ.HasNormKernel E)
    (_ : Module.Basis (Fin l) F E) (e₀ : E) (S : Finset (FinitePlace F)),
    χ.HasPrescribedInfinityComponent 1 ∧ (∀ v ∉ S, χ.IsUnramifiedAt v) ∧
    e₀ ≠ 0 ∧ σ e₀ = (-1) ^ (n * (l - 1)) * e₀ ∧
    ∀ (v : FinitePlace F) (w : FinitePlacesAbove E v) (hw : ∀ w', w' = w),
      let a := algebraMap E (FiniteCompletion E w.1) e₀
      a ≠ 0 ∧ uniquePlaceCompletionAutEquiv w hw σ a = (-1) ^ (n * (l - 1)) * a

theorem cyclicInductionTraceParameters [IsUnramifiedAtInfinitePlaces F E]
    (σ : E ≃ₐ[F] E) (l n : ℕ) (hcyc : IsCyclicAlgebra σ l) :
    CyclicInductionTraceParametersStatement σ l n hcyc := by
  let : Module.Finite F E := hcyc.1
  let : IsGalois F E := hcyc.isGalois_and_zpowers.1
  let : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨σ, eq_top_iff.mpr (fun η _ => hcyc.isGalois_and_zpowers.2 η)⟩
  obtain ⟨⟨χ, hχ⟩, -⟩ := HeckeCharacter.cyclicNormKernelCharacter F E
  let b := (Module.finBasis F E).reindex (finCongr hcyc.2.1)
  obtain ⟨e₀, he₀, hσe₀⟩ := exists_ne_zero_sign_eigenvector hcyc n
  obtain ⟨S, hS⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt F χ
  refine ⟨χ, hχ, b, e₀, S, hχ.isTrivialOnNorm.hasPrescribedInfinityComponent_one,
    hS, he₀, hσe₀, ?_⟩
  intro v w hw
  refine ⟨(map_ne_zero (algebraMap E (FiniteCompletion E w.1))).2 he₀, ?_⟩
  rw [uniquePlaceCompletionAutEquiv_algebraMap, hσe₀, map_mul, map_pow, map_neg, map_one]

end Langlands.TraceFormula
