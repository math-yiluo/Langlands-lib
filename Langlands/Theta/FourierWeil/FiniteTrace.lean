import Langlands.Theta.FourierWeil.FiniteCoordinates
import Langlands.Theta.FourierWeil.TraceModel

/-! # Restriction of scalars for the finite Fourier–Weil representation -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup WittGauss
open Langlands.LinearMap.BilinForm (isometryGroup)
open Multiplicative (ofAdd)
attribute [local instance] Langlands.trivialCoefficientAction

universe u v w

variable {k K V : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V]
  [Invertible (2 : k)] [Invertible (2 : K)] [Finite k] [Finite K] [Finite V]
  {η : LinearMap.BilinForm K V} {L : Submodule K V}
  {ψ : AddChar k ℂ} {Ψ : AddChar K ℂ} (compat : ∀ t, Ψ t = ψ (Algebra.trace k K t))

include compat in
theorem trace_graphIndex (hψ : ψ ≠ 1) (hΨ : Ψ ≠ 1) (g h : isometryGroup η) :
    gammaTildeEight hψ (ofAdd (graphIndex (tracePairing k η)
      (traceIsometry k η g) (traceIsometry k η h))) = gammaTildeEight hΨ (ofAdd (graphIndex η g h)) := by
  apply Subtype.ext
  apply Units.ext
  unfold graphIndex
  rw [← tracePairing_doubled]
  exact congrArg (fun z : Circle => (z : ℂ)) (trace_maslovPhase compat (doubled η) hψ hΨ
    (graph (1 : isometryGroup η)) (graph g) (graph (g * h)))

include compat in
theorem trace_graphComparison (hψ : ψ ≠ 1) (hΨ : Ψ ≠ 1) (L : Submodule K V) (g : isometryGroup η) :
    gammaTilde hψ (ofAdd (graphComparison (tracePairing k η) (L.restrictScalars k)
      (traceIsometry k η g))) = gammaTilde hΨ (ofAdd (graphComparison η L g)) := by
  simp only [graphComparison, maslovPolygon_four, ofAdd_add, map_mul,
    ← tracePairing_doubled]
  exact congrArg₂ (· * ·)
    (trace_maslovPhase compat (doubled η) hψ hΨ (L.prod L) (graph (1 : isometryGroup η)) (graph g))
    (trace_maslovPhase compat (doubled η) hψ hΨ (L.prod L) (graph g) (L.prod (translate g L)))

variable [FiniteDimensional k K] [Algebra.IsSeparable k K]
  (hτ : MaslovIdentities.{u}) (ha : η.IsAlt) (hn : η.Nondegenerate)

/-- Restriction in graph coordinates fixes the first coordinate. -/
def traceGraphMap (hψ : ψ ≠ 1) (hΨ : Ψ ≠ 1) :
    GraphExtension hτ ha hn (gammaTildeEight hΨ) →*
    GraphExtension hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn)
      (gammaTildeEight hψ) where
  toFun x := ⟨x.left, traceIsometry k η x.right⟩
  map_one' := rfl
  map_mul' x y := by
    refine NormalizedTwoCocycle.Extension.ext ?_ rfl
    rw [graph_mul_left hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn)]
    exact (graph_mul_left hτ ha hn (gammaTildeEight hΨ) x y).trans
      (congrArg (x.left * y.left * ·) (trace_graphIndex compat hψ hΨ x.right y.right).symm)

variable {hψ : ψ ≠ 1} {hΨ : Ψ ≠ 1} (D : WeilFactor.{u,v} hΨ) (E : WeilFactor.{u,w} hψ)

/-- The lift of restriction of scalars to the quotient pushouts. -/
def traceCover : D.Cover hτ ha hn →*
    E.Cover hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn) :=
  (E.coords hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn)).symm.toMonoidHom.comp
    ((traceGraphMap compat hτ ha hn hψ hΨ).comp (D.coords hτ ha hn).toMonoidHom)

@[simp] theorem coords_traceCover (x : D.Cover hτ ha hn) :
    E.coords hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn)
      (traceCover compat hτ ha hn D E x) = traceGraphMap compat hτ ha hn hψ hΨ (D.coords hτ ha hn x) :=
  (E.coords hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn)).apply_symm_apply _

@[simp] theorem traceCover_center (z : rootsOfUnity 8 ℂ) :
    traceCover compat hτ ha hn D E (D.center hτ ha hn z) =
      E.center hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn) z := by
  apply (E.coords hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn)).injective
  rw [coords_traceCover, WeilFactor.coords_center, WeilFactor.coords_center]
  rfl

@[simp] theorem proj_traceCover (x : D.Cover hτ ha hn) :
    E.proj hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn)
      (traceCover compat hτ ha hn D E x) = traceIsometry k η (D.proj hτ ha hn x) := by
  rw [← WeilFactor.coords_right, coords_traceCover, ← D.coords_right]
  rfl

theorem traceCover_injective : Function.Injective (traceCover compat hτ ha hn D E) := by
  intro x y h
  have e := congrArg (E.coords hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn)) h
  rw [coords_traceCover, coords_traceCover] at e
  have el := congrArg NormalizedTwoCocycle.Extension.left e
  have er := congrArg NormalizedTwoCocycle.Extension.right e
  apply (D.coords hτ ha hn).injective
  exact NormalizedTwoCocycle.Extension.ext el (traceIsometry_injective k η er)

variable (hL : IsLagrangian η L)

theorem traceModel_weil (x : D.Cover hτ ha hn) (f : lagrangianEquivariantSubmodule η Ψ L) :
    traceModel compat η L (D.weil hτ ha hn hL x f) =
      E.weil hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn) (hL.trace k)
        (traceCover compat hτ ha hn D E x) (traceModel compat η L f) := by
  rw [WeilFactor.weil_apply, WeilFactor.weil_apply, map_smul, map_smul, traceModel_rotation,
    coords_traceCover, proj_traceCover, trace_graphComparison compat hψ hΨ]
  rfl

/-- Pulling back along `traceCover` identifies the two Fourier–Weil representations. -/
def traceWeilEquiv : Representation.Equiv (D.weil hτ ha hn hL)
    ((E.weil hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn) (hL.trace k)).comp
      (traceCover compat hτ ha hn D E)) :=
  Representation.Equiv.mk (traceModel compat η L)
    (fun x => LinearMap.ext (traceModel_weil compat hτ ha hn D E hL x))

/-- On the semidirect product the map uses the field trace on the Heisenberg center. -/
def traceJacobi : Jacobi (D.proj hτ ha hn) →*
    Jacobi (E.proj hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn)) :=
  SemidirectProduct.map (traceHeisenberg k η) (traceCover compat hτ ha hn D E) (by
    intro x
    apply MonoidHom.ext
    intro y
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, proj_traceCover]
    exact traceHeisenberg_action (D.proj hτ ha hn x) y)

theorem traceModel_jacobi (x : Jacobi (D.proj hτ ha hn)) (f : lagrangianEquivariantSubmodule η Ψ L) :
    traceModel compat η L (D.jacobiRep hτ ha hn hL x f) =
      E.jacobiRep hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn) (hL.trace k)
        (traceJacobi compat hτ ha hn D E x) (traceModel compat η L f) := by
  rw [WeilFactor.jacobiRep_apply, WeilFactor.jacobiRep_apply, map_smul, map_smul, traceModel_heis,
    traceModel_rotation, traceJacobi, SemidirectProduct.map_left, SemidirectProduct.map_right,
    coords_traceCover, proj_traceCover, trace_graphComparison compat hψ hΨ]
  rfl

/-- The same model map intertwines the full Fourier–Heisenberg–Weil representations. -/
def traceJacobiEquiv : Representation.Equiv (D.jacobiRep hτ ha hn hL)
    ((E.jacobiRep hτ (tracePairing_isAlt k ha) (tracePairing_nondegenerate k hn) (hL.trace k)).comp
      (traceJacobi compat hτ ha hn D E)) :=
  Representation.Equiv.mk (traceModel compat η L)
    (fun x => LinearMap.ext (traceModel_jacobi compat hτ ha hn D E hL x))

end Langlands.Theta.FourierWeil
