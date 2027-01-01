import Langlands.Theta.FourierWeil.TraceSymplectic
import Langlands.Theta.FourierWeil.FiniteTransport

/-! # Fourier operators in a trace model -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup
open Langlands.LinearMap.BilinForm (isometryGroup)

universe u

variable {k K V : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V]
  {η : LinearMap.BilinForm K V} {L M : Submodule K V}
  {ψ : AddChar k ℂ} {Ψ : AddChar K ℂ} (compat : ∀ t, Ψ t = ψ (Algebra.trace k K t))

include compat in
theorem traceChar_ne_one [FiniteDimensional k K] [Algebra.IsSeparable k K] (hψ : ψ ≠ 1) : Ψ ≠ 1 := by
  intro h
  apply hψ
  ext x
  obtain ⟨y, rfl⟩ := Algebra.trace_surjective k K x
  rw [← compat, h]
  rfl

variable [Invertible (2 : k)] [Invertible (2 : K)]

theorem trace_half_mul (k : Type u) [Field k] [Algebra k K] [Invertible (2 : k)] (t : K) :
    Algebra.trace k K (⅟2 * t) = ⅟2 * Algebra.trace k K t := by
  simpa only [Algebra.smul_def, invOf_eq_inv, map_inv₀, map_ofNat, smul_eq_mul] using
    (Algebra.trace k K).map_smul (⅟(2 : k)) t

include compat in
theorem traceChar_half (t : K) : Ψ (⅟2 * t) = ψ (⅟2 * Algebra.trace k K t) := by
  rw [compat, trace_half_mul]

/-- The trace homomorphism is the identity on vectors and takes the trace on the center. -/
def traceHeisenberg (k : Type u) [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
    [Invertible (2 : k)] (η : LinearMap.BilinForm K V) :
    HeisenbergGroup η →* HeisenbergGroup (tracePairing k η) where
  toFun x := ⟨x.vec, Algebra.trace k K x.cen⟩
  map_one' := HeisenbergGroup.ext rfl (map_zero _)
  map_mul' x y := by
    refine HeisenbergGroup.ext rfl ?_
    change Algebra.trace k K (x.cen + y.cen + ⅟2 * η x.vec y.vec) =
      Algebra.trace k K x.cen + Algebra.trace k K y.cen + ⅟2 * Algebra.trace k K (η x.vec y.vec)
    rw [map_add, map_add, trace_half_mul]

theorem traceHeisenberg_surjective [FiniteDimensional k K] [Algebra.IsSeparable k K] :
    Function.Surjective (traceHeisenberg k η) := by
  intro x
  obtain ⟨t, ht⟩ := Algebra.trace_surjective k K x.cen
  exact ⟨⟨x.vec, t⟩, HeisenbergGroup.ext rfl ht⟩

theorem traceHeisenberg_action (g : isometryGroup η) (x : HeisenbergGroup η) :
    traceHeisenberg k η (isometryAction η g x) =
      isometryAction (tracePairing k η) (traceIsometry k η g) (traceHeisenberg k η x) := rfl

/-- Identify the two models by the identity on functions. -/
def traceModel (η : LinearMap.BilinForm K V) (L : Submodule K V) :
    lagrangianEquivariantSubmodule η Ψ L ≃ₗ[ℂ]
      lagrangianEquivariantSubmodule (tracePairing k η) ψ (L.restrictScalars k) where
  toFun f := ⟨f.val, fun a ha w => by
    rw [f.property a ha w, traceChar_half compat, tracePairing_apply]⟩
  invFun f := ⟨f.val, fun a ha w => by
    rw [f.property a ha w, traceChar_half compat, tracePairing_apply]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem traceModel_val (f : lagrangianEquivariantSubmodule η Ψ L) :
    (traceModel compat η L f).val = f.val := rfl

theorem traceModel_heis (ha : η.IsAlt) (x : HeisenbergGroup η)
    (f : lagrangianEquivariantSubmodule η Ψ L) :
    traceModel compat η L (heis ha Ψ L x f) =
      heis (tracePairing_isAlt k ha) ψ (L.restrictScalars k) (traceHeisenberg k η x)
        (traceModel compat η L f) := by
  ext z
  rw [traceModel_val, heis_apply, heis_apply, traceChar_half compat, compat x.cen]
  rfl

theorem traceModel_transport (g : isometryGroup η) (f : lagrangianEquivariantSubmodule η Ψ L) :
    traceModel compat η (translate g L) (transport Ψ g L f) =
      transport ψ (traceIsometry k η g) (L.restrictScalars k) (traceModel compat η L f) := rfl

variable [Finite V]

theorem traceModel_pair (f g : lagrangianEquivariantSubmodule η Ψ L) :
    modelPair (traceModel compat η L f) (traceModel compat η L g) = modelPair f g := rfl

include compat in
theorem trace_raw (η : LinearMap.BilinForm K V) (M : Submodule K V) (f : V → ℂ) :
    raw (tracePairing k η) ψ (M.restrictScalars k) f = raw η Ψ M f := by
  let _ := Fintype.ofFinite M
  let _ : Fintype (M.restrictScalars k) := Fintype.ofFinite M
  funext z
  rw [raw_apply, raw_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [traceChar_half compat, tracePairing_apply]

include compat in
theorem trace_tripleSum (η : LinearMap.BilinForm K V) (L M N : Submodule K V) :
    tripleSum (tracePairing k η) ψ (L.restrictScalars k) (M.restrictScalars k)
      (N.restrictScalars k) = tripleSum η Ψ L M N := by
  let _ := Fintype.ofFinite (L × M × N)
  let _ : Fintype (L.restrictScalars k × M.restrictScalars k × N.restrictScalars k) :=
    Fintype.ofFinite (L × M × N)
  rw [tripleSum_apply, tripleSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  erw [traceChar_half compat, maslovForm_apply, maslovForm_apply η L M N x, map_add, map_add]
  rfl

include compat in
theorem trace_maslovPhase [Finite k] [Finite K] (η : LinearMap.BilinForm K V)
    (hψ : ψ ≠ 1) (hΨ : Ψ ≠ 1) (L M N : Submodule K V) :
    maslovPhase (tracePairing k η) hψ (L.restrictScalars k) (M.restrictScalars k)
      (N.restrictScalars k) = maslovPhase η hΨ L M N := by
  apply Subtype.ext
  rw [maslovPhase_eq, maslovPhase_eq, trace_tripleSum compat]

variable [FiniteDimensional k K] [Algebra.IsSeparable k K]

theorem traceModel_fourier (ha : η.IsAlt) (hM : IsLagrangian η M)
    (f : lagrangianEquivariantSubmodule η Ψ L) :
    traceModel compat η M (fourier ha Ψ hM L f) =
      fourier (tracePairing_isAlt k ha) ψ (hM.trace k) (L.restrictScalars k)
        (traceModel compat η L f) := by
  apply Subtype.ext
  rw [traceModel_val, fourier_val, fourier_val, traceModel_val, trace_raw compat]
  rfl

theorem traceModel_rotation (ha : η.IsAlt) (hL : IsLagrangian η L) (g : isometryGroup η)
    (f : lagrangianEquivariantSubmodule η Ψ L) :
    traceModel compat η L (rotation ha Ψ hL g f) =
      rotation (tracePairing_isAlt k ha) ψ (hL.trace k) (traceIsometry k η g) (traceModel compat η L f) :=
  traceModel_fourier compat ha hL (transport Ψ g L f)

end Langlands.Theta.FourierWeil
