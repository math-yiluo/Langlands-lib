import Langlands.Stabilization.TwistedElliptic.SpecialUniversal

/-! # Constant values of geometric regular functions on a compact adelic set -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.SpecialSupport

open GroupScheme Global Langlands.AlgebraicGeometry.PointTopology
universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] [NumberField F]

private theorem finite_scalars {C : Set 𝔸[F]} (hC : IsCompact C) :
    (algebraMap F 𝔸[F] ⁻¹' C).Finite := by
  let := principalAdeles_discreteTopology F
  let i : F → principalAdeles F := fun a => ⟨algebraMap F 𝔸[F] a, a, rfl⟩
  have hi : Function.Injective i := fun _ _ h =>
    NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F
      (congrArg Subtype.val h)
  change (i ⁻¹' (Subtype.val ⁻¹' C)).Finite
  exact ((principalAdeles_isClosed F).isClosedEmbedding_subtypeVal.isCompact_preimage
    hC).finite_of_discrete.preimage hi.injOn

section Tensor

variable {K A : Type u} [Field K] [Algebra F K] [CommRing A] [Algebra F A]

/-- Apply a linear functional to the left tensor factor. -/
private def project (φ : Module.Dual F K) : K ⊗[F] 𝔸[F] →ₗ[F] 𝔸[F] :=
  (TensorProduct.lid F 𝔸[F]).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id

private theorem project_tmul (φ : Module.Dual F K) (k : K) (a : 𝔸[F]) :
    project φ (k ⊗ₜ[F] a) = algebraMap F 𝔸[F] (φ k) * a := by
  simp [project, Algebra.smul_def]

variable {X : Type u} [TopologicalSpace X] (f : X → (A →ₐ[F] 𝔸[F]))

private theorem finite_coordinates {I : Type u} (b : Module.Basis I F K)
    (hf : ∀ a, Continuous fun x => f x a) (t : K ⊗[F] A) :
    ∃ s : Finset I, ∀ i, (Continuous fun x => project (b.coord i) (specialize f x t)) ∧
      (i ∉ s → ∀ x, project (b.coord i) (specialize f x t) = 0) := by
  classical
  induction t using TensorProduct.inductionOn with
  | tmul k a =>
    refine ⟨(b.repr k).support, fun i => ?_⟩
    simp only [specialize, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, project_tmul]
    refine ⟨continuous_const.mul (hf a), fun hi x => ?_⟩
    have hz : b.coord i k = 0 := Finsupp.notMem_support_iff.mp hi
    rw [hz, map_zero, zero_mul]
  | add t u ht hu =>
    obtain ⟨s, hs⟩ := ht
    obtain ⟨r, hr⟩ := hu
    refine ⟨s ∪ r, fun i => ?_⟩
    simp only [map_add]
    refine ⟨(hs i).1.add (hr i).1, fun hi x => ?_⟩
    rw [(hs i).2 (fun h => hi (Finset.mem_union_left _ h)) x,
      (hr i).2 (fun h => hi (Finset.mem_union_right _ h)) x, add_zero]

/-- Only finitely many elements of `K` can occur as constant values of the
specializations of a single tensor over a compact set. -/
theorem finite_constant_values (hf : ∀ a, Continuous fun x => f x a)
    (t : K ⊗[F] A) {C : Set X} (hC : IsCompact C) :
    {k : K | ∃ x ∈ C, specialize f x t = k ⊗ₜ[F] (1 : 𝔸[F])}.Finite := by
  classical
  let b := Module.Free.chooseBasis F K
  obtain ⟨s, hs⟩ := finite_coordinates f b hf t
  let S := {k : K | ∃ x ∈ C, specialize f x t = k ⊗ₜ[F] (1 : 𝔸[F])}
  let T := fun i => algebraMap F 𝔸[F] ⁻¹' ((fun x => project (b.coord i) (specialize f x t)) '' C)
  have ht (i) : (T i).Finite := finite_scalars (hC.image (hs i).1)
  have hmem (k : S) (i) : b.coord i k.val ∈ T i := by
    obtain ⟨x, hx, he⟩ := k.property
    exact ⟨x, hx, by simp only [he, project_tmul, mul_one]⟩
  have hzero (k : S) (i) (hi : i ∉ s) : b.coord i k.val = 0 := by
    obtain ⟨x, hx, he⟩ := k.property
    have h := (hs i).2 hi x
    rw [he, project_tmul, mul_one] at h
    exact NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F
      (h.trans (map_zero _).symm)
  let : ∀ i : s, Finite (T i.val) := fun i => Set.finite_coe_iff.mpr (ht i.val)
  let g : S → ∀ i : s, T i.val := fun k i => ⟨_, hmem k i.val⟩
  change S.Finite
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective g
  intro k l he
  apply Subtype.ext
  apply b.repr.injective
  ext i
  change b.coord i k.val = b.coord i l.val
  by_cases hi : i ∈ s
  · exact congrArg Subtype.val (congrFun he ⟨i, hi⟩)
  · rw [hzero k i hi, hzero l i hi]

end Tensor

end Langlands.Stabilization.TwistedElliptic.SpecialSupport
