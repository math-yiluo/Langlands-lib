import Langlands.TraceFormula.Ordinary.MainRadius
import Langlands.Stabilization.Spectral.CasimirTraceGram
import Mathlib.Algebra.Lie.TraceForm

/-! # Signed tangent bases and the Cartan Gram matrix -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open Langlands.Stabilization.Spectral Langlands.Algebra.LieCasimir
open LieModule LieAlgebra Matrix
open scoped TensorProduct ComplexOrder
open CategoryTheory AlgebraicGeometry

namespace Langlands.TraceFormula.Ordinary

namespace CartanFrame

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (C : CartanFrame L)

/-- All adjoint weights along each vector of the real Cartan frame are real. -/
theorem ad_realWeights (i : Fin C.n) :
    CartanCasimir.RealWeights (ad ℂ L (C.basis i).val) := by
  apply top_unique
  rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr C.split.iSup_weightSpace_eq_top]
  refine iSup_le fun χ => ?_
  by_cases hχ : weightSpace L χ = ⊥
  · simp [hχ]
  refine le_trans ?_ (le_iSup _ (χ (C.basis i)).re)
  intro x hx
  have he : ((χ (C.basis i)).re : ℂ) = χ (C.basis i) := by
    apply Complex.ext <;> simp [C.real_roots χ hχ i]
  rw [Module.End.mem_eigenspace_iff, ad_apply, he]
  change x ∈ weightSpace L χ at hx
  rw [mem_weightSpace] at hx
  exact hx (C.basis i)

variable [FiniteDimensional ℂ L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Gram matrix of the Killing form in the real Cartan frame. -/
def killingGram : Matrix (Fin C.n) (Fin C.n) ℂ :=
  Matrix.of fun i j => killingForm ℂ L (C.basis i).val (C.basis j).val

/-- The restriction of the Killing form has positive semidefinite Gram matrix,
including when the Lie algebra has centre. -/
theorem killingGram_posSemidef : C.killingGram.PosSemidef := by
  refine CartanCasimir.trace_posSemidef (fun i => ad ℂ L (C.basis i).val) ?_ C.ad_realWeights
  intro i j _
  let := C.split.isLieAbelian
  have hz : ⁅(C.basis i).val, (C.basis j).val⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero C.H C.H (C.basis i) (C.basis j))
  have h := congrArg (ad ℂ L) hz
  rw [LieHom.map_lie, map_zero, Ring.lie_def, sub_eq_zero] at h
  exact h

/-- A sum of squares of real Cartan coordinates can account for central
characters invisible to the adjoint representation. -/
theorem gram_posSemidef_of_killing_add (B : LinearMap.BilinForm ℂ L)
    {m : ℕ} (W : Fin m → Fin C.n → ℝ)
    (he : ∀ i j, B (C.basis i).val (C.basis j).val =
      killingForm ℂ L (C.basis i).val (C.basis j).val +
      ∑ k, (W k i : ℂ) * (W k j : ℂ)) :
    (Matrix.of fun i j => B (C.basis i).val (C.basis j).val).PosSemidef := by
  let T := Matrix.of fun k i => (W k i : ℂ)
  have h : (Matrix.of fun i j => B (C.basis i).val (C.basis j).val) =
      (Matrix.of fun i j => killingForm ℂ L (C.basis i).val (C.basis j).val) + Tᴴ * T := by
    ext i j
    simp [T, Matrix.mul_apply, he]
  rw [h]
  exact C.killingGram_posSemidef.add (posSemidef_conjTranspose_mul_self _)

variable {n : ℕ}

/-- A signed orthonormal basis identifies the central Casimir with the signed
sum of squares of the corresponding enveloping algebra generators. -/
theorem element_eq_signed (B : CartanCasimir C.H) (b : Module.Basis (Fin n) ℂ L)
    (J : Finset (Fin n))
    (hp : ∀ i j, B.form (b i) (b j) = if i = j then (if i ∈ J then -1 else 1) else 0) :
    B.element.val = (∑ i, UniversalEnvelopingAlgebra.ι ℂ (b i) ^ 2) -
      (2 : ℂ) • ∑ i ∈ J, UniversalEnvelopingAlgebra.ι ℂ (b i) ^ 2 := by
  let ε : Fin n → ℂ := fun i => if i ∈ J then -1 else 1
  have hd (i : Fin n) : B.form.dualBasis B.nondegenerate b i = ε i • b i := by
    apply (B.form.dualBasis B.nondegenerate b).repr.injective
    ext j
    rw [Module.Basis.repr_self, LinearMap.BilinForm.dualBasis_repr_apply,
      LinearMap.BilinForm.smul_left, hp, Finsupp.single_apply]
    by_cases h : i = j
    · subst h
      by_cases hi : i ∈ J <;> simp [ε, hi]
    · simp [h]
  change casimir B.form B.nondegenerate = _
  rw [casimir_eq_sum B.form B.nondegenerate b, ← Langlands.Algebra.SignedCartanCasimir.sum_signed_eq J]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd, map_smul, mul_smul_comm, pow_two]

/-- The signed Gram matrix already implies nondegeneracy. -/
theorem signed_nondegenerate (B : LinearMap.BilinForm ℂ L)
    (b : Module.Basis (Fin n) ℂ L) (J : Finset (Fin n))
    (hp : ∀ i j, B (b i) (b j) = if i = j then (if i ∈ J then -1 else 1) else 0) :
    B.Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  apply b.repr.injective
  ext i
  have hi := hx (b i)
  rw [← b.sum_repr x, map_sum, LinearMap.sum_apply] at hi
  by_cases hj : i ∈ J <;>
    simpa [map_smul, LinearMap.smul_apply, hp, hj] using hi

end CartanFrame

open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d n : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}

local notation "M" => InfiniteAdelicGroupPoints F G
local notation "I" => 𝓘(ℝ, smoothModel F d)
local notation "L" => ℂ ⊗[ℝ] GroupLieAlgebra I M

/-- The signed squares of a real tangent basis are compatible with the radius
if the complexified invariant form has nonnegative Cartan Gram matrix. -/
theorem HasRadiusCasimir.of_signedBasis (C : ArchCartanFrame F G hs) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
    ∀ (b : Module.Basis (Fin n) ℝ (smoothModel F d)) (J : Finset (Fin n)),
    ∀ B : LinearMap.BilinForm ℂ (L), B.IsSymm →
      (∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) →
      (∀ i j, B ((1 : ℂ) ⊗ₜ[ℝ] b i) ((1 : ℂ) ⊗ₜ[ℝ] b j) =
        if i = j then (if i ∈ J then -1 else 1) else 0) →
      (Matrix.of fun i j => B (C.basis i).val (C.basis j).val).PosSemidef →
      HasRadiusCasimir C b J := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let : FiniteDimensional ℂ (L) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F d))
  intro b J B hS hI hp hg
  let c : Module.Basis (Fin n) ℂ (L) := b.baseChange ℂ
  have he (i : Fin n) : c i = (1 : ℂ) ⊗ₜ[ℝ] (b i : GroupLieAlgebra I M) :=
    b.baseChange_apply ℂ i
  have hc : ∀ i j, B (c i) (c j) = if i = j then (if i ∈ J then -1 else 1) else 0 := by
    intro i j
    rw [he, he]
    exact hp i j
  let D := CartanCasimir.ofInvariant B (CartanFrame.signed_nondegenerate B c J hc) hS hI C.split
  refine ⟨D, ?_, D.nonnegative_of_gram C.basis ?_⟩
  · have h := C.element_eq_signed D c J hc
    simp only [he] at h
    exact h
  · have eq : D.gram C.basis = Matrix.of fun i j => B (C.basis i).val (C.basis j).val := by
      ext i j
      rw [CartanCasimir.gram, LinearMap.BilinForm.toMatrix_apply]
      rfl
    exact eq.symm ▸ hg

/-- For a signed orthonormal tangent basis for the Killing form, the real
root condition alone supplies the Cartan positivity. -/
theorem HasRadiusCasimir.of_killing (C : ArchCartanFrame F G hs) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
    letI : FiniteDimensional ℂ (L) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F d))
    ∀ (b : Module.Basis (Fin n) ℝ (smoothModel F d)) (J : Finset (Fin n)),
    (∀ i j, killingForm ℂ (L) ((1 : ℂ) ⊗ₜ[ℝ] b i) ((1 : ℂ) ⊗ₜ[ℝ] b j) =
      if i = j then (if i ∈ J then -1 else 1) else 0) → HasRadiusCasimir C b J := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let : FiniteDimensional ℂ (L) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F d))
  intro b J hp
  exact of_signedBasis C b J (killingForm ℂ (L)) ⟨traceForm_comm ℂ (L) (L)⟩
    (traceForm_apply_lie_apply ℂ (L) (L)) hp C.killingGram_posSemidef

end Langlands.TraceFormula.Ordinary
