import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylTensor
import Langlands.Representation.Plancherel.ActualCommonLeviV3PreservationExtension

/-! # Factorization at all unitary parameters -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open Langlands.Plancherel Langlands.Aubert.General Langlands.Induction
open ActualCommonLeviCoherence

open StandardIntertwining DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor ActualCommonLeviRationalTensor
open ActualCommonLeviV3 UnramifiedOperatorFamily

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

section Tensor

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

private def contractRight (b : Module.Dual ℂ Y) : X ⊗[ℂ] Y →ₗ[ℂ] X :=
  (TensorProduct.rid ℂ X).toLinearMap ∘ₗ b.lTensor X

private def contractLeft (a : Module.Dual ℂ X) : X ⊗[ℂ] Y →ₗ[ℂ] Y :=
  (TensorProduct.lid ℂ Y).toLinearMap ∘ₗ a.rTensor Y

private def entry (a : Module.Dual ℂ X) (b : Module.Dual ℂ Y) : Module.Dual ℂ (X ⊗[ℂ] Y) :=
  a.comp (contractRight b)

private theorem entry_tmul (a : Module.Dual ℂ X) (b : Module.Dual ℂ Y) (x : X) (y : Y) :
    entry a b (x ⊗ₜ[ℂ] y) = a x * b y := by
  simp only [entry, contractRight, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul, smul_eq_mul, mul_comm]

private theorem contractLeft_eval (a : Module.Dual ℂ X) (b : Module.Dual ℂ Y) (z : X ⊗[ℂ] Y) :
    b (contractLeft a z) = entry a b z := by
  suffices b.comp (contractLeft a) = entry a b from DFunLike.congr_fun this z
  apply TensorProduct.ext'
  intro x y
  simp [entry_tmul, contractLeft]

private theorem entry_ext {z z' : X ⊗[ℂ] Y}
    (h : ∀ a b, entry a b z = entry a b z') : z = z' := by
  let B := Module.Free.chooseBasis ℂ X
  let D := Module.Free.chooseBasis ℂ Y
  apply (B.tensorProduct D).repr.injective
  ext ⟨i, j⟩
  have hc : (B.tensorProduct D).coord (i, j) = entry (B.coord i) (D.coord j) := by
    apply TensorProduct.ext'
    intro x y
    simp [entry_tmul, mul_comm]
  change (B.tensorProduct D).coord (i, j) z = (B.tensorProduct D).coord (i, j) z'
  rw [hc, h]

/-- Vanishing of the two by two minors of the scalar entries persists on the
closure. A single nonzero entry then gives both factors by contraction. -/
theorem tensorMap_of_dense {Z : Type*} [TopologicalSpace Z] {S : Set Z} (hS : Dense S)
    (T : Z → V ⊗[ℂ] W →ₗ[ℂ] X ⊗[ℂ] Y)
    (hc : ∀ (L : Module.Dual ℂ (X ⊗[ℂ] Y)) v, Continuous fun z => L (T z v))
    (hs : ∀ z ∈ S, ∃ (f : V →ₗ[ℂ] X) (g : W →ₗ[ℂ] Y), T z = TensorProduct.map f g)
    (z : Z) : ∃ (f : V →ₗ[ℂ] X) (g : W →ₗ[ℂ] Y), T z = TensorProduct.map f g := by
  classical
  by_cases h : ∃ v w a b, entry a b (T z (v ⊗ₜ[ℂ] w)) ≠ 0
  · obtain ⟨v₀, w₀, a₀, b₀, h₀⟩ := h
    let c := entry a₀ b₀ (T z (v₀ ⊗ₜ[ℂ] w₀))
    let f := contractRight b₀ ∘ₗ T z ∘ₗ (TensorProduct.mk ℂ V W).flip w₀
    let g := contractLeft a₀ ∘ₗ T z ∘ₗ TensorProduct.mk ℂ V W v₀
    refine ⟨c⁻¹ • f, g, TensorProduct.ext' fun v w => entry_ext fun a b => ?_⟩
    have hm : (fun u => entry a₀ b₀ (T u (v₀ ⊗ₜ[ℂ] w₀)) * entry a b (T u (v ⊗ₜ[ℂ] w))) =
        (fun u => entry a b₀ (T u (v ⊗ₜ[ℂ] w₀)) * entry a₀ b (T u (v₀ ⊗ₜ[ℂ] w))) := by
      apply Continuous.ext_on hS ((hc _ _).mul (hc _ _)) ((hc _ _).mul (hc _ _))
      intro u hu
      obtain ⟨f', g', he⟩ := hs u hu
      simp only [Pi.mul_apply, he, TensorProduct.map_tmul, entry_tmul]
      ring
    rw [TensorProduct.map_tmul, entry_tmul, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_assoc]
    change _ = c⁻¹ * (entry a b₀ (T z (v ⊗ₜ[ℂ] w₀)) * b (contractLeft a₀ (T z (v₀ ⊗ₜ[ℂ] w))))
    rw [contractLeft_eval, ← congrFun hm z, inv_mul_cancel_left₀ h₀]
  · push Not at h
    refine ⟨0, 0, TensorProduct.ext' fun v w => entry_ext fun a b => ?_⟩
    simp [h]

end Tensor

set_option maxHeartbeats 5000000 in
theorem weylTensor : WeylTensorStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ χ hG A C _ hC _ _ mu _ _ hsq hi K hK P Q T hT z
  obtain ⟨p, q, -, hd, -, hR, hag, -, -⟩ := hT
  let Tc := compactValue χ hG A K hK P.cocharacter P.centralizer_eq P.iwasawa
    Q.cocharacter Q.centralizer_eq Q.iwasawa T
  have hfac := tensorMap_of_dense hd.2.2.1 Tc
    (fun L u => hR.continuous_compactValue_postcomp χ hG A K hK P.cocharacter P.centralizer_eq
      P.iwasawa Q.cocharacter Q.centralizer_eq Q.iwasawa p q T L u)
  have hm : ∃ f g, Tc z = TensorProduct.map f g := by
    apply hfac
    intro y hy
    let ξ := unitaryParameter χ y
    suffices Tc y = compactComparison χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
        Q.cocharacter Q.centralizer_eq Q.iwasawa A p q ⟨ξ, hy⟩ by
      unfold compactComparison at this
      exact ⟨_, _, this⟩
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := (compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq
      P.iwasawa A ξ).surjective v
    unfold Tc ξ
    rw [compactValue_compactTensorEquiv, hag y hy]
    exact compactComparison_square χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
      Q.cocharacter Q.centralizer_eq Q.iwasawa A p q ⟨ξ, hy⟩ w
  obtain ⟨f, g, hfg⟩ := hm
  let ξ := unitaryParameter χ z
  let a := compactEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa ξ A
  let b := dualCompactEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A ξ
  let a' := compactEquiv χ hG K hK Q.cocharacter Q.centralizer_eq Q.iwasawa ξ A
  let b' := dualCompactEquiv χ hG K hK Q.cocharacter Q.centralizer_eq Q.iwasawa A ξ
  refine ⟨a'.symm.toLinearMap ∘ₗ f ∘ₗ a.toLinearMap, b'.symm.toLinearMap ∘ₗ g ∘ₗ b.toLinearMap,
    fun v w => ?_⟩
  apply (compactTensorEquiv χ hG K hK Q.cocharacter Q.centralizer_eq Q.iwasawa A ξ).injective
  unfold Tc at hfg
  simp only [ξ, Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap,
    LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← compactValue_compactTensorEquiv χ hG A K hK P.cocharacter P.centralizer_eq P.iwasawa
    Q.cocharacter Q.centralizer_eq Q.iwasawa T z, hfg, compactTensorEquiv_tmul,
    TensorProduct.map_tmul, compactTensorEquiv_tmul]
  exact congrArg₂ (TensorProduct.tmul ℂ) (a'.apply_symm_apply _).symm (b'.apply_symm_apply _).symm

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
