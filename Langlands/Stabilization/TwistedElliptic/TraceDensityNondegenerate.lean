import Langlands.Stabilization.TwistedElliptic.TraceDensityTorus
import Langlands.Stabilization.TwistedElliptic.TraceDensityGram
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan
import Langlands.GroupScheme.MatrixRepresentation.Pullback
import Langlands.GroupScheme.Reductive.SelfAdjointRealizationProof
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Nondegeneracy over the coefficient field and its extensions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {n d : ℕ}
  (ρ : MatrixRepresentation G (Fin n)) (K : Type u) [Field K] [Algebra k K]

/-- The bilinear form used for the Lie algebra Gram determinant. -/
def tangentTrace : LinearMap.BilinForm K (Additive (lieKernel G K)) :=
  LinearMap.mk₂ K (fun x y => Matrix.trace (ρ.kernelDifferential K x * ρ.kernelDifferential K y))
    (by intro x y z; rw [map_add, add_mul, Matrix.trace_add])
    (by intro c x y; rw [map_smul, smul_mul_assoc, Matrix.trace_smul])
    (by intro x y z; rw [map_add, mul_add, Matrix.trace_add])
    (by intro c x y; rw [map_smul, mul_smul_comm, Matrix.trace_smul])

theorem tangentTrace_det_iff (b : Module.Basis (Fin d) K (Additive (lieKernel G K))) :
    (tangentTrace ρ K).Nondegenerate ↔
      (gramOf (fun i => ρ.kernelDifferential K (b i))).det ≠ 0 := by
  have he : LinearMap.BilinForm.toMatrix b (tangentTrace ρ K) =
      gramOf (fun i => ρ.kernelDifferential K (b i)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b, he]

theorem map_gramOf_basis [LocallyOfFiniteType G.X.hom]
    (b : Module.Basis (Fin d) k (Additive (lieKernel G k))) :
    algebraMap k K (gramOf (fun i => ρ.kernelDifferential k (b i))).det =
      (gramOf (fun i => ρ.kernelDifferential K (kernelBaseChangeBasis G K b i))).det := by
  rw [RingHom.map_det, map_gramOf]
  congr 2
  funext i
  rw [kernelBaseChangeBasis_apply]
  exact (ρ.tangentMatrix_naturality (Algebra.ofId k K) (b i).toMul).symm

variable [CharZero k]

theorem nondegenerate_of_isSepClosed [IsSepClosed k] (hG : IsConnectedReductive G)
    (hρ : IsClosedSubgroup ρ) : (tangentTrace ρ k).Nondegenerate := by
  have h : ∀ x ∈ traceRadical ρ k, x = 0 := by
    rw [traceRadical_eq_bot_of_isSepClosed hG ρ hρ]
    exact fun x => (Submodule.mem_bot _).mp
  refine ⟨fun x hx => h x hx, fun y hy => h y fun x => ?_⟩
  rw [Matrix.trace_mul_comm]
  exact hy x

theorem gramOf_det_ne_zero (hG : IsConnectedReductive G) (hρ : IsClosedSubgroup ρ)
    (b : Module.Basis (Fin d) k (Additive (lieKernel G k))) :
    (gramOf (fun i => ρ.kernelDifferential k (b i))).det ≠ 0 := by
  let := hG.smooth
  let E := AlgebraicClosure k
  let GE := (GroupScheme.baseChange (algebraBaseMap k E)).obj G
  have he : IsConnectedReductive GE := hG.baseChange_toAlgebraicClosure
  let : IsAffineHom GE.X.hom := he.isAffineHom
  let τ : MatrixRepresentation GE (Fin n) := ρ.pullAlong (algebraBaseMap k E)
  have hτ : IsClosedSubgroup τ := ρ.isClosedSubgroup_baseChange _ hρ
  let e := kernelBaseChangeLinearEquiv k E G E
  let a := (kernelBaseChangeBasis G E b).map e.symm
  have ha := (tangentTrace_det_iff τ E a).mp (nondegenerate_of_isSepClosed τ he hτ)
  have hmap : (fun i => τ.kernelDifferential E (a i)) =
      fun i => ρ.kernelDifferential E (kernelBaseChangeBasis G E b i) := by
    funext i
    refine (ρ.kernelDifferential_pullAlong (S := E) E (a i)).trans ?_
    exact congrArg (ρ.kernelDifferential E) (e.apply_symm_apply _)
  rw [hmap, ← map_gramOf_basis] at ha
  exact fun hz => ha (by rw [hz, map_zero])

theorem tangentTrace_nondegenerate (hG : IsConnectedReductive G) (hρ : IsClosedSubgroup ρ) :
    (tangentTrace ρ K).Nondegenerate := by
  let := hG.smooth
  let b := Module.finBasis k (Additive (lieKernel G k))
  rw [tangentTrace_det_iff ρ K (kernelBaseChangeBasis G K b), ← map_gramOf_basis]
  exact (map_ne_zero (algebraMap k K)).mpr (gramOf_det_ne_zero ρ hG hρ b)

local notation "Gₖ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

theorem tangentTrace_pullAlong_nondegenerate [IsAffineHom (Gₖ).X.hom]
    (hG : IsConnectedReductive G) (hρ : IsClosedSubgroup ρ) :
    (tangentTrace (ρ.pullAlong (algebraBaseMap k K)) K).Nondegenerate := by
  let := hG.smooth
  let b := kernelBaseChangeBasis G K (Module.finBasis k (Additive (lieKernel G k)))
  let e := kernelBaseChangeLinearEquiv k K G K
  rw [tangentTrace_det_iff _ K (b.map e.symm)]
  have he : (fun i => (ρ.pullAlong (algebraBaseMap k K)).kernelDifferential K
      ((b.map e.symm) i)) = fun i => ρ.kernelDifferential K (b i) := by
    funext i
    refine (ρ.kernelDifferential_pullAlong (S := K) K _).trans ?_
    exact congrArg (ρ.kernelDifferential K) (e.apply_symm_apply _)
  rw [he]
  exact (tangentTrace_det_iff ρ K b).mp (tangentTrace_nondegenerate ρ K hG hρ)

end Langlands.Stabilization.TwistedElliptic.TraceDensity
