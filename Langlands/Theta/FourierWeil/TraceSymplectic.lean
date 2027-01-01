import Langlands.LinearAlgebra.Witt.MaslovOrbit
import Mathlib.RingTheory.Trace.Basic

/-! # Symplectic restriction of scalars -/

noncomputable section

namespace Langlands.Witt

open Langlands.LinearMap.BilinForm (isometryGroup)

universe u

variable (k : Type u) {K V : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V]
  {η : LinearMap.BilinForm K V} {L : Submodule K V}

/-- Restrict both arguments and apply the field trace to the value. -/
def tracePairing (η : LinearMap.BilinForm K V) : LinearMap.BilinForm k V :=
  (η.restrictScalars₁₂ k k).compr₂ (Algebra.trace k K)

@[simp] theorem tracePairing_apply (η : LinearMap.BilinForm K V) (x y : V) :
    tracePairing k η x y = Algebra.trace k K (η x y) := rfl

theorem tracePairing_isAlt (ha : η.IsAlt) : (tracePairing k η).IsAlt := by
  intro x
  rw [tracePairing_apply, ha x, map_zero]

theorem tracePairing_doubled (η : LinearMap.BilinForm K V) :
    tracePairing k (doubled η) = doubled (tracePairing k η) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  change Algebra.trace k K (-η x.1 y.1 + η x.2 y.2) =
    -Algebra.trace k K (η x.1 y.1) + Algebra.trace k K (η x.2 y.2)
  rw [map_add, map_neg]

/-- The original isometry acting by the same function on the restricted space. -/
def traceIsometry (η : LinearMap.BilinForm K V) : isometryGroup η →* isometryGroup (tracePairing k η) where
  toFun g := ⟨g.val.restrictScalars k, fun x y => congrArg (Algebra.trace k K) (g.property x y)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem traceIsometry_injective (η : LinearMap.BilinForm K V) :
    Function.Injective (traceIsometry k η) := by
  intro g h e
  apply Subtype.ext
  ext x
  exact congrArg (fun f : isometryGroup (tracePairing k η) => f.val x) e

@[simp] theorem traceIsometry_apply (g : isometryGroup η) (x : V) :
    (traceIsometry k η g).val x = g.val x := rfl

theorem trace_translate (g : isometryGroup η) (L : Submodule K V) :
    translate (traceIsometry k η g) (L.restrictScalars k) = (translate g L).restrictScalars k := rfl

theorem trace_graph (g : isometryGroup η) :
    graph (traceIsometry k η g) = (graph g).restrictScalars k := rfl

variable [FiniteDimensional k K] [Algebra.IsSeparable k K]

theorem tracePairing_nondegenerate (hn : η.Nondegenerate) : (tracePairing k η).Nondegenerate := by
  constructor
  · intro x hx
    apply hn.1 x
    intro y
    apply (traceForm_nondegenerate k K).2
    intro a
    change Algebra.trace k K (a * η x y) = 0
    simpa only [tracePairing_apply, map_smul, smul_eq_mul] using hx (a • y)
  · intro x hx
    apply hn.2 x
    intro y
    apply (traceForm_nondegenerate k K).2
    intro a
    change Algebra.trace k K (a * η y x) = 0
    simpa only [tracePairing_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] using hx (a • y)

theorem trace_orthogonal (η : LinearMap.BilinForm K V) (L : Submodule K V) :
    (L.restrictScalars k).orthogonalBilin (tracePairing k η) = (L.orthogonalBilin η).restrictScalars k := by
  apply le_antisymm
  · intro x hx y hy
    apply (traceForm_nondegenerate k K).2
    intro a
    change Algebra.trace k K (a * η y x) = 0
    have h : tracePairing k η (a • y) x = 0 := hx _ (L.smul_mem a hy)
    simpa only [tracePairing_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] using h
  · intro x hx y hy
    rw [show tracePairing k η y x = Algebra.trace k K (η y x) from rfl, hx y hy, map_zero]

theorem IsLagrangian.trace (hL : IsLagrangian η L) :
    IsLagrangian (tracePairing k η) (L.restrictScalars k) := by
  unfold IsLagrangian at *
  rw [trace_orthogonal, hL]

end Langlands.Witt
