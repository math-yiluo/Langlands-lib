import Langlands.Global.NormOneIdeleClassCompact
import Langlands.Global.PrincipalAdelesDiscreteProof
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.LinearAlgebra.Basis.Defs

/-! # Diagonal kernel and geometric coefficients of the one-dimensional split torus -/

noncomputable section

namespace Langlands.TraceFormula.Ordinary.SplitTorus

open Langlands.Global Langlands.Global.NormOneIdeleClass MeasureTheory
open scoped BigOperators

variable (F : Type) [Field F] [NumberField F]

/-- Compact continuous tests on the kernel of the idèle norm. -/
abbrev Test := CompactlySupportedContinuousMap (normOneIdeles F) ℂ

local instance classMeasurable : MeasurableSpace (NormOneIdeleClasses F) :=
  borel (NormOneIdeleClasses F)

local instance classBorel : BorelSpace (NormOneIdeleClasses F) := ⟨rfl⟩

variable {F}

private def principalValue (γ : normOnePrincipal F) : principalAdeles F :=
  ⟨γ.val.val.val, by
    have h : γ.val.val ∈ principalIdeles F := γ.property
    obtain ⟨x, hx⟩ := h
    exact ⟨x.val, congrArg Units.val hx⟩⟩

/-- The principal idèles that contribute are already finite before integration. -/
theorem finite_support (f : Test F) :
    (Function.support fun γ : normOnePrincipal F => f γ.val).Finite := by
  let _ := principalAdeles_discreteTopology F
  let v : normOneIdeles F → Adeles F := fun x => x.val.val
  have hv : Continuous v := Units.continuous_val.comp continuous_subtype_val
  have hc : IsCompact (v '' tsupport f) := f.hasCompactSupport.isCompact.image hv
  have hr := (principalAdeles_isClosed F).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hi : Function.Injective (principalValue (F := F)) := by
    intro a b he
    exact Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val he)))
  apply Set.Finite.of_finite_image _ hi.injOn
  apply hr.finite_of_discrete.subset
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨γ.val, subset_tsupport f hγ, rfl⟩

/-- The contribution of one principal idèle at a point of the quotient. -/
def summand (f : Test F) (γ : normOnePrincipal F) (x : NormOneIdeleClasses F) : ℂ :=
  f (x.out⁻¹ * γ.val * x.out)

theorem summand_eq (f : Test F) (γ : normOnePrincipal F) (x : NormOneIdeleClasses F) :
    summand f γ x = f γ.val := by
  simp [summand, mul_comm _ γ.val, mul_assoc]

/-- Diagonal of the automorphic kernel before integration. -/
def diagonal (f : Test F) (x : NormOneIdeleClasses F) : ℂ :=
  ∑' γ : normOnePrincipal F, summand f γ x

variable (μ : Measure (NormOneIdeleClasses F))

/-- The distribution attached to one rational conjugacy class. -/
def orbitalTerm (γ : normOnePrincipal F) : Test F →ₗ[ℂ] ℂ where
  toFun f := ∫ x, summand f γ x ∂μ
  map_add' f g := by simp [summand_eq, integral_const, smul_add]
  map_smul' z f := by simp [summand_eq, integral_const, mul_left_comm]

theorem orbitalTerm_apply (γ : normOnePrincipal F) (f : Test F) :
    orbitalTerm μ γ f = (μ.real Set.univ : ℂ) * f γ.val := by
  simp [orbitalTerm, summand_eq, integral_const, Complex.real_smul]

/-- No normalization to probability measure is made. -/
theorem diagonal_integrable [Measure.IsHaarMeasure μ] (f : Test F) :
    Integrable (diagonal f) μ := by
  let _ := compactSpace_normOneIdeleClasses F
  unfold diagonal
  simp only [summand_eq]
  exact integrable_const _

theorem volume_pos [Measure.IsHaarMeasure μ] : 0 < μ.real Set.univ := by
  let _ := compactSpace_normOneIdeleClasses F
  exact measureReal_univ_pos

/-- The geometric expansion is a finite sum on every test. -/
theorem integral_diagonal (f : Test F) :
    (∫ x, diagonal f x ∂μ) = ∑ γ ∈ (finite_support f).toFinset, orbitalTerm μ γ f := by
  classical
  simp only [diagonal, summand_eq, integral_const, orbitalTerm_apply, Complex.real_smul,
    ← Finset.mul_sum]
  congr 1
  apply tsum_eq_sum
  intro γ hγ
  simpa [Set.Finite.mem_toFinset, Function.mem_support] using hγ

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {Γ : Type*}
  {U : Submodule ℂ (H →ₗ[ℂ] ℂ)} (A : Module.Basis Γ ℂ U)
  (E : H →ₗ[ℂ] Test F) (γ : normOnePrincipal F)

/-- Evaluation on the adelic extension of a test, without the quotient volume. -/
def evalAt : H →ₗ[ℂ] ℂ where
  toFun f := E f γ.val
  map_add' f g := by simp
  map_smul' z f := by simp

/-- Coordinates of the single rational term in a distribution fibre. -/
def fibreCoefficient (h : evalAt E γ ∈ U) : Γ →₀ ℂ :=
  A.repr ((μ.real Set.univ : ℂ) • (⟨evalAt E γ, h⟩ : U))

theorem fibreCoefficient_apply (h : evalAt E γ ∈ U) (i : Γ) :
    fibreCoefficient μ A E γ h i =
      (μ.real Set.univ : ℂ) * A.repr ⟨evalAt E γ, h⟩ i := by
  rw [fibreCoefficient, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem fibreCoefficient_reconstruct (h : evalAt E γ ∈ U) :
    (A.repr.symm (fibreCoefficient μ A E γ h)).val = (orbitalTerm μ γ).comp E := by
  ext f
  simp [fibreCoefficient, orbitalTerm_apply, evalAt]

end Langlands.TraceFormula.Ordinary.SplitTorus
