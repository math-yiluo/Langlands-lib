import Langlands.Stabilization.TwistedElliptic.SpecialTransport
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Transport of trace charts under geometric conjugacy -/

noncomputable section

open MeasureTheory Topology Filter ContinuousLinearMap

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

universe u v w

variable {B C : Type v} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  {K : Type u} [NontriviallyNormedField K] {R : Type w} [CommRing R] [Algebra K R]
  {n d : ℕ} {S : Subgroup B} {T : Subgroup C}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin n) (Fin n) K}

namespace Chart

variable (c : Chart S M d) (f : S ≃ₜ* T) (A : (Matrix (Fin n) (Fin n) R)ˣ)
  (hA : ∀ g : S, (algebraMap K R).mapMatrix (N (f g).val) =
    A.val * (algebraMap K R).mapMatrix (M g.val) * (A⁻¹).val)

private theorem project_conjugate (l : Module.Dual K R) (X : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) :
    l ((A.val * (algebraMap K R).mapMatrix X * (A⁻¹).val) i j) =
      ∑ k, ∑ a, l (A.val i a * (A⁻¹).val k j) * X a k := by
  simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show A.val i a * algebraMap K R (X a k) * (A⁻¹).val k j =
    X a k • (A.val i a * (A⁻¹).val k j) by rw [Algebra.smul_def]; ring]
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem project_algebraMap (l : Module.Dual K R) (x : K) :
    l (algebraMap K R x) = l 1 * x := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]

include hA in
private theorem projected_strict (l : Module.Dual K R) (i j : Fin n) :
    HasStrictFDerivAt (fun x => l 1 * N (f (c.param x)).val i j)
      (∑ k, ∑ a, l (A.val i a * (A⁻¹).val k j) • c.deriv a k) 0 := by
  have he (x) : l 1 * N (f (c.param x)).val i j =
      ∑ k, ∑ a, l (A.val i a * (A⁻¹).val k j) * M (c.param x).val a k := by
    rw [← project_algebraMap, ← project_conjugate, ← hA]
    rfl
  simp only [he]
  exact HasStrictFDerivAt.fun_sum fun k _ =>
    HasStrictFDerivAt.fun_sum fun a _ => (c.strict a k).const_mul _

/-- Transfer the parametrization by the isomorphism and extract the
matrix derivative with a linear functional taking one to one. -/
def transfer (hA : ∀ g : S, (algebraMap K R).mapMatrix (N (f g).val) =
    A.val * (algebraMap K R).mapMatrix (M g.val) * (A⁻¹).val)
    (l : Module.Dual K R) (hl : l 1 = 1) : Chart T N d where
  param x := f (c.param x)
  origin := by rw [c.origin, map_one]
  radius := c.radius
  positive := c.positive
  chart := f.toHomeomorph.isOpenEmbedding.comp c.chart
  deriv i j := ∑ k, ∑ a, l (A.val i a * (A⁻¹).val k j) • c.deriv a k
  strict i j := by simpa only [hl, one_mul] using c.projected_strict f A hA l i j

variable (l : Module.Dual K R) (hl : l 1 = 1)

theorem transfer_tangent (i : Fin d) :
    (algebraMap K R).mapMatrix ((c.transfer f A hA l hl).tangent i) =
      A.val * (algebraMap K R).mapMatrix (c.tangent i) * (A⁻¹).val := by
  ext a b
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro w
  rw [map_sub, sub_eq_zero, project_conjugate, RingHom.mapMatrix_apply, Matrix.map_apply,
    project_algebraMap]
  let c' := c.transfer f A hA l hl
  have hw := (c'.strict a b).const_mul (w 1)
  have heq := hw.hasFDerivAt.unique (c.projected_strict f A hA w a b).hasFDerivAt
  have ht := congrArg (fun L => L (Pi.single i 1)) heq
  simpa only [tangent, Matrix.of_apply, sum_apply, smul_apply, smul_eq_mul] using ht

theorem transfer_gram [Nontrivial R] : (c.transfer f A hA l hl).gram = c.gram := by
  ext i j
  apply (algebraMap K R).injective
  simp only [gram, Matrix.of_apply, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply,
    map_mul, transfer_tangent]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [Matrix.trace_mul_comm]
  simp [mul_assoc]

theorem transfer_tube (r : ℝ) :
    (Subtype.val : T → C) ⁻¹' (c.transfer f A hA l hl).tube {1} r =
      f '' ((Subtype.val : S → B) ⁻¹' c.tube {1} r) := by
  ext g
  simp only [tube, transfer, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    exists_eq_left, mul_one, Set.mem_image]
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨_, ⟨x, hx, rfl⟩, Subtype.ext he.symm⟩
  · rintro ⟨g, ⟨x, hx, he⟩, rfl⟩
    exact ⟨x, hx, congrArg (fun a => (f a).val) (Subtype.ext he)⟩

end Chart
end Langlands.Stabilization.TwistedElliptic.TraceDensity
