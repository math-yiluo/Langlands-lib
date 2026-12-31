import Langlands.TraceFormula.Ordinary.RelativeShift
import Langlands.TraceFormula.Ordinary.SectionRays
import Mathlib.Data.Matrix.Basis

/-! # Estimating the canonical weight from normalized matrix ratios -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Langlands.GMFamily Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace Langlands.TraceFormula.Ordinary

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] {p : X → Y}

theorem MatrixRay.linear {ι κ : Type*} [Fintype ι] [Fintype κ] {A : X → ℝ → Matrix ι κ ℂ}
    (h : MatrixRay p A) (L : Matrix ι κ ℂ →ₗ[ℂ] ℂ) :
    Nonempty (RayControl p (fun x t => L (A x t))) := by
  have he (B : Matrix ι κ ℂ) :
      L B = ∑ i, ∑ j, B i j * L (Matrix.single i j 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [show (fun x t => L (A x t)) =
    (fun x t => ∑ i, ∑ j, A x t i j * L (Matrix.single i j 1)) from
    funext fun x => funext fun t => he (A x t)]
  refine RayControl.sum Finset.univ (fun i x t =>
    ∑ j, A x t i j * L (Matrix.single i j 1)) (fun i _ => ?_)
  exact RayControl.sum Finset.univ (fun j x t => A x t i j * L (Matrix.single i j 1))
    (fun j _ => ⟨(h i j).some.mul (RayControl.const p _)⟩)

namespace ChamberSplitting

open OutsideSplitting WeightedCharacter

/-- A scalar observation of a finite matrix ratio, in fixed coordinates. -/
structure FiniteRatio (p : X → Y) where
  n : ℕ
  matrix : X → ℝ → Matrix (Fin n) (Fin n) ℂ
  controlled : MatrixRay p matrix
  unitary : ∀ x, matrix x 0 ∈ Matrix.unitaryGroup (Fin n) ℂ
  observe : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ

def FiniteRatio.entry (A : FiniteRatio p) (x : X) (t : ℝ) : ℂ :=
  A.observe ((A.matrix x 0)⁻¹ * A.matrix x t)

theorem FiniteRatio.control (A : FiniteRatio p) : Nonempty (RayControl p A.entry) :=
  (A.controlled.ratio A.unitary).linear A.observe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a U : Submodule ℝ E} {r : ChamberRay R U}

/-- Representatives of the directional quotients, before the matrix comparison. -/
structure RayFactors (p : X → Y) (a : Submodule ℝ E) (r : ChamberRay R U) where
  base : Finset E
  valid : base ∈ parabolics R a
  shifts : X → ShiftRatios base
  quotient : ∀ α ∈ base, ∃ f : X → ℝ → ℂ, Nonempty (RayControl p f) ∧
    (∀ x, ‖f x 0‖ = 1) ∧ ∀ x, (fun t => (f x 0)⁻¹ * f x t) =ᶠ[𝓝 0]
      fun t : ℝ => let v := extendParam U a (t • r.dir) (restrictedRoot a α)
                   (shifts x).neg α (v / 2) / (shifts x).pos α (v / 2)

namespace RayFactors

variable (F : RayFactors p a r)

/-- On the selected twists the input chambers are the fixed scalar times
an entry of the ratio of normalized intertwining matrices. -/
def Represents (s : Set X) (c : X → Family a) : Prop :=
  ∀ Q ∈ parabolics R a, ∃ A : FiniteRatio p, ∀ x ∈ s,
    (fun t : ℝ => c x Q (extendParam U a (t • r.dir))) =ᶠ[𝓝 0]
      fun t : ℝ => (F.shifts x).fixed a Q (extendParam U a (t • r.dir)) * A.entry x t

theorem controlled (hR : IsRootSet R) (ha : IsLeviSpace R a) (hU : U ∈ leviSpaces R a)
    {s : Set X} (hs : MeasurableSet s) {c : X → Family a} (hc : ∀ x, IsFamily R a (c x))
    (hz : ∀ x ∉ s, c x = 0) (he : F.Represents s c) :
    ControlledScalar p (fun x => inducedValue R a (c x) U) := by
  refine r.controlled_corrected hR ha hU hc (fun x => (F.shifts x).jet hR F.valid) ?_
  intro Q hQ
  obtain ⟨A, hA⟩ := he Q hQ
  obtain ⟨D⟩ := ShiftRatios.relative_control r F.shifts F.quotient Q
  refine ⟨(D.mul A.control.some).cut hs ?_ ?_⟩
  · intro x hx
    have ht : Tendsto (fun t : ℝ => extendParam U a (t • r.dir)) (𝓝 0) (𝓝 0) := by
      have hl : Tendsto (extendParam U a) (𝓝 0) (𝓝 0) := by
        simpa only [map_zero, coe_extendParamL] using (extendParamL U a).continuous.tendsto 0
      have hd : Tendsto (fun t : ℝ => t • r.dir) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).smul
          (tendsto_const_nhds (x := r.dir))
      exact hl.comp hd
    filter_upwards [hA x hx, ht.eventually ((F.shifts x).jet_fixed hR F.valid)] with t ht hj
    rw [← hj Q hQ]
    unfold RootJet.act correct
    rw [ht, mul_assoc]
  · intro x hx
    funext t
    simp [RootJet.act, correct, hz x hx]

end RayFactors
end ChamberSplitting

namespace LeviInputs.Level.SectionFamily.ParabolicFactorization.RegularDomain

open OutsideSplitting OutsideRatios ChamberSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {A : SectionFamily.{v,w} C N} {T : A.ParabolicFactorization D}
  (U : T.RegularDomain) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)

/-- Scalar shifts and finite matrix comparisons on height-twisted sections. -/
structure NormalizedRay where
  height : A.HeightModel (i.trans k) ⟨σ.val.val, σ.val.property.1⟩
  ray : ChamberRay (subsystem D.R (D.a N)) (D.a K)
  factors : RayFactors (D.parameter (i.trans k)) (D.a M) ray
  represents : ∀ x y : (A.selected M (i.trans k) σ.val 1).sections,
    factors.Represents (U.keep M (i.trans k) σ) (fun η =>
      (T.normalized M (i.trans k) σ η).matrix (height.unitary η x.val) (height.unitary η y.val))

namespace NormalizedRay

variable {U i k σ} (Z : U.NormalizedRay i k σ)
  (hb : ∀ M : S.Levi, M ≤ N → Set.BijOn D.a (Set.Icc M N)
    ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M)))

include hb in
theorem entries (x y : (A.selected M (i.trans k) σ.val 1).sections) :
    ControlledScalar (D.parameter (i.trans k)) (fun η =>
      ⟪Z.height.unitary η x.val, U.restrict.chambers.localWeights M (i.trans k) i k σ η
        (Z.height.unitary η y.val)⟫_ℂ) := by
  obtain ⟨hR, ha, _⟩ := subsystem_geometry D.roots (D.levi M) (D.above (i.trans k))
  have hK : D.a K ∈ leviSpaces (subsystem D.R (D.a N)) (D.a M) :=
    (hb M (i.trans k)).mapsTo (show K ∈ Set.Icc M N from ⟨i, k⟩)
  let c := fun η => (U.restrict.normalized M (i.trans k) σ η).matrix
    (Z.height.unitary η x.val) (Z.height.unitary η y.val)
  have he (η : L.RelativeTwists (i.trans k)) :=
    (U.restrict.normalized M (i.trans k) σ η).inner_induced hR ha
      (U.family_all (i.trans k) σ η) hK (Z.height.unitary η x.val) (Z.height.unitary η y.val)
  unfold ChamberFactorization.localWeights chambers
  simp_rw [he]
  refine Z.factors.controlled hR ha hK (U.measurable M (i.trans k) σ)
    (c := c) (fun η => U.family_all _ σ η _ _) ?_ ?_
  · intro η hη
    funext Q Λ
    simp [c, Operators.matrix, restrict, hη]
  · intro Q hQ
    obtain ⟨V, hV⟩ := Z.represents x y Q hQ
    refine ⟨V, fun η hη => ?_⟩
    simp only [c, U.normalized_eq _ σ hη]
    exact hV η hη

def bounds : PictureBounds U.restrict.chambers.localWeights D i k σ :=
  Z.height.bounds U.restrict.chambers.localWeights D (Z.entries hb)

def testBlocks (R : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
    U.NormalizedRay i k σ) (V : ∀ M h, A.CompactModel M h)
    (hp : ∀ M, (C.component M).FiniteProfiles t) (f : L.Tests N) :
    TestBlocks U.restrict.chambers.localWeights D f :=
  PictureBounds.testBlocks (fun M K i k σ => (R M K i k σ).bounds hb) V hp f

end NormalizedRay
end LeviInputs.Level.SectionFamily.ParabolicFactorization.RegularDomain
end Langlands.TraceFormula.Ordinary
