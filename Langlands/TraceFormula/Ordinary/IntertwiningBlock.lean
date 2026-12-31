import Langlands.TraceFormula.Ordinary.UnitaryBlock

/-! # A normalized matrix ratio from a forward intertwining operator -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter
open scoped Topology InnerProductSpace

namespace Langlands.TraceFormula.Ordinary

universe v

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Common source coordinates for one vector `y`. On `s`, the forward
operator on the block is represented by `matrix`. The vector `z x t` is
specified by its image under the forward operator at the center. -/
structure IntertwiningBlock (p : X → Y) (s : Set X) (g : X → ℝ → ℂ)
    (y : H) (z : X → ℝ → H) where
  n : ℕ
  matrix : X → ℝ → Matrix (Fin n) (Fin n) ℂ
  block : UnitaryBlock p matrix
  source : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H
  vector : EuclideanSpace ℂ (Fin n)
  input : source vector = y
  K : Type v
  [add : AddCommGroup K]
  [module : Module ℂ K]
  target : X → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] K
  forward : X → ℝ → H →ₗ[ℂ] K
  injective : ∀ x ∈ s, Function.Injective (forward x 0)
  onBlock : ∀ x ∈ s, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u,
    forward x t (source u) = target x (Matrix.toEuclideanLin (matrix x t) u)
  action : ∀ x ∈ s, ∀ᶠ t in 𝓝 (0 : ℝ), forward x 0 (z x t) = g x t • forward x t y

namespace IntertwiningBlock

attribute [local instance] add module

variable {p : X → Y} {s : Set X} {g : X → ℝ → ℂ} {y : H} {z : X → ℝ → H}
  (B : IntertwiningBlock p s g y z)

theorem ratio (x : X) (hx : x ∈ s) :
    ∀ᶠ t in 𝓝 (0 : ℝ), z x t = g x t • B.source
      (Matrix.toEuclideanLin ((B.matrix x 0)⁻¹ * B.matrix x t) B.vector) := by
  have h₀ := (B.onBlock x hx).self_of_nhds
  have hi : B.matrix x 0 * (B.matrix x 0)⁻¹ = 1 := by
    rw [Matrix.inv_eq_left_inv (B.block.unitary x).1]
    exact (B.block.unitary x).2
  filter_upwards [B.action x hx, B.onBlock x hx] with t ht hm
  apply B.injective x hx
  rw [ht, map_smul, h₀, ← congrArg (B.forward x t) B.input, hm]
  have hmul (A C : Matrix (Fin B.n) (Fin B.n) ℂ) :
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin C B.vector) =
        Matrix.toEuclideanLin (A * C) B.vector := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hmul, ← Matrix.mul_assoc, hi, one_mul]

/-- Pair with an arbitrary fixed test vector. Only the input vector has to
be in the given finite block. -/
def coefficient (w : H) : ChamberSplitting.FiniteRatio p :=
  B.block.observe
    { toFun := fun A => ⟪w, B.source (Matrix.toEuclideanLin A B.vector)⟫_ℂ
      map_add' := fun A C => by simp only [map_add, LinearMap.add_apply, inner_add_right]
      map_smul' := fun c A => by
        simp only [map_smul, LinearMap.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul] }

theorem inner (w : H) (x : X) (hx : x ∈ s) :
    (fun t => ⟪w, z x t⟫_ℂ) =ᶠ[𝓝 0] fun t => g x t * (B.coefficient w).entry x t := by
  filter_upwards [B.ratio x hx] with t ht
  rw [ht, inner_smul_right]
  rfl

end IntertwiningBlock

namespace LeviInputs.Level.SectionFamily.ParabolicFactorization.RegularDomain

open Langlands.GMFamily OutsideSplitting OutsideRatios ChamberSplitting WeightedCharacter
open scoped Classical

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {A : SectionFamily.{v,w} C N} {T : A.ParabolicFactorization D}

/-- Forward blocks in the common section picture provide the comparison
for all matrix coefficients of the canonical family. -/
def NormalizedRay.ofBlocks (U : T.RegularDomain) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)
    (b : A.HeightModel (i.trans k) ⟨σ.val.val, σ.val.property.1⟩)
    (r : ChamberRay (subsystem D.R (D.a N)) (D.a K))
    (d : RayFactors (D.parameter (i.trans k)) (D.a M) r)
    (blocks : ∀ y : (A.selected M (i.trans k) σ.val 1).sections,
      ∀ Q ∈ parabolics (subsystem D.R (D.a N)) (D.a M),
      IntertwiningBlock (D.parameter (i.trans k)) (U.keep M (i.trans k) σ)
        (fun η u => (d.shifts η).fixed (D.a M) Q
          (extendParam (D.a K) (D.a M) (u • r.dir))) y.val
        (fun η u => (b.unitary η).symm (T.normalized M (i.trans k) σ η Q
          (extendParam (D.a K) (D.a M) (u • r.dir)) (b.unitary η y.val)))) :
    U.NormalizedRay i k σ where
  height := b
  ray := r
  factors := d
  represents x y Q hQ := by
    let V := blocks y Q hQ
    refine ⟨V.coefficient x.val, fun η hη => ?_⟩
    refine Filter.EventuallyEq.trans ?_ (V.inner x.val η hη)
    exact Eventually.of_forall fun u => (b.unitary η).inner_map_eq_flip _ _

end LeviInputs.Level.SectionFamily.ParabolicFactorization.RegularDomain
end Langlands.TraceFormula.Ordinary
