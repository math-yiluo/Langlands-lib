import Langlands.TraceFormula.Ordinary.TwistCasimir
import Langlands.TraceFormula.Ordinary.SectionPairing

/-! # Iterating the Casimir on level tests for the split trace integral -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000

open AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.RealReductive Langlands.Stabilization.Spectral
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F]

section Arch

open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  (C : ArchCartanFrame F G hs) {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : I → E) (z : I → ℂ)

/-- Casimir scalars at the imaginary translates of a fixed parameter, using
one Cartan form and the archimedean frame of the discrete spectrum. -/
def TwistScalars : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  letI := smoothLieGroup F G hs
  letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
  letI : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F d))
  ∃ (B : CartanCasimir C.H) (f : C.H →ₗ[ℂ] ℂ) (u : E →ₗ[ℝ] (C.H →ₗ[ℂ] ℂ)),
    B.Nonnegative C.basis ∧ Function.Injective u ∧ (∀ x i, (u x (C.basis i)).re = 0) ∧
    ∀ j, ∃ χ : TwistedDiscrete.CanonicalInfinitesimalCharacter F G hs,
      IsHarishChandraParameter C.H (f + u (p j)) χ ∧ χ B.element = z j

theorem TwistScalars.offset {C : ArchCartanFrame F G hs} {p : I → E} {z : I → ℂ}
    [FiniteDimensional ℝ E] (h : TwistScalars C p z) :
    ∃ a : ℝ, ∀ j, 1 + ‖p j‖ ≤ ‖(a : ℂ) - z j‖ := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
  let : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F d))
  obtain ⟨B, f, u, hp, hu, hi, hχ⟩ := h
  obtain ⟨a, ha⟩ := (CasimirAxis.of_imaginary (C := C) (B := B) hp f u hu hi).exists_offset
  refine ⟨a, fun j => ?_⟩
  obtain ⟨χ, hpar, he⟩ := hχ j
  rw [← he]
  exact ha (p j) χ hpar

end Arch

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {S : LeviSystem F} {B : LeviInputs S} {L : B.Level}
  [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {M K N : S.Levi}
  (A : SectionFamily.{v,w} C N) (D : OutsideData C) (h : M ≤ N) (σ : C.Spherical M)

/-- One operation on level tests implementing the Casimir on the induced family. -/
structure CasimirAction where
  op : Module.End ℂ (L.Tests N)
  value : L.RelativeTwists h → ℂ
  scalars : TwistScalars (C.component N).data.frame (D.parameter h) value
  action : ∀ η g, (A.system.atLevel M h σ.val η).action (op g) =
    value η • (A.system.atLevel M h σ.val η).action g

namespace CasimirAction

variable {A D h σ} (Z : A.CasimirAction D h σ)

/-- Apply the shifted operator repeatedly, staying in the same test space. -/
def test (f : L.Tests N) : ℕ → L.Tests N
  | 0 => f
  | n + 1 => (Z.scalars.offset.choose : ℂ) • test f n - Z.op (test f n)

theorem action_test (f : L.Tests N) (n : ℕ) (η : L.RelativeTwists h) :
    (A.system.atLevel M h σ.val η).action (Z.test f n) =
      ((Z.scalars.offset.choose : ℂ) - Z.value η) ^ n •
        (A.system.atLevel M h σ.val η).action f := by
  induction n with
  | zero => rw [test, pow_zero, one_smul]
  | succ n ih => rw [test, map_sub, map_smul, Z.action, ← sub_smul, ih, smul_smul, pow_succ']

/-- Construct the derivative bounds from one Casimir action and estimates
for the normalized weight. The trace pairing constants are computed by sampling. -/
def bounds (U : A.CompactModel M h) (hp : (C.component M).FiniteProfiles t)
    (W : A.LocalWeights) (i : M ≤ K) (k : K ≤ N) (f : L.Tests N)
    (degree : ℕ) (scale : ℝ)
    (growth : ∀ η, ‖W M h i k σ η‖ ≤ scale * (1 + ‖D.parameter h η‖)^degree)
    (hm : StronglyMeasurable ((A.intertwining W M h).localTrace f i k σ)) :
    (A.intertwining W M h).DerivativeBounds D f i k σ where
  symbol η := (Z.scalars.offset.choose : ℂ) - Z.value η
  lower := Z.scalars.offset.choose_spec
  test := Z.test f
  derivative := Z.action_test f
  bound n := U.pairingBound ⟨σ.val.val, σ.val.property.1⟩ ((L.atLevi N).lift (Z.test f n))
  uniform n := U.uniform_level hp σ (Z.test f n)
  degree := degree
  scale := scale
  growth := growth
  measurable := hm

end CasimirAction
end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
