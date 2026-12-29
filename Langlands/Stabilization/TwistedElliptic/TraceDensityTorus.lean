import Langlands.Stabilization.TwistedElliptic.TraceDensityRadical
import Langlands.GroupScheme.Lie.AdjointDominance
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Torus.ZeroDifferential
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Nondegeneracy on split torus directions -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

/-- Multiplicity of an idempotent in the trace calculation. -/
def multiplicity (P : Matrix (Fin n) (Fin n) k) : ℕ :=
  Module.finrank k (LinearMap.range (Matrix.toLin' P))

omit [CharZero k] in
theorem trace_of_projector {P : Matrix (Fin n) (Fin n) k} (h : P * P = P) :
    P.trace = (multiplicity P : k) := by
  have he : IsIdempotentElem (Matrix.toLin' P) := by
    change (Matrix.toLin' P).comp (Matrix.toLin' P) = _
    rw [← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq]
  exact LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he)

theorem multiplicity_ne_zero {P : Matrix (Fin n) (Fin n) k} (h : P * P = P) (hp : P ≠ 0) :
    multiplicity P ≠ 0 := by
  have he : IsIdempotentElem (Matrix.toLin' P) := by
    change (Matrix.toLin' P).comp (Matrix.toLin' P) = _
    rw [← Matrix.toLin'_mul, h]
  intro hz
  apply hp
  apply Matrix.toLin'.injective
  rw [map_zero]
  apply (LinearMap.IsIdempotentElem.trace_eq_zero_iff he).mp
  rw [Matrix.trace_toLin'_eq, trace_of_projector h, hz, Nat.cast_zero]

theorem sum_projectors_eq_zero {J : Type v} [DecidableEq J] (s : Finset J)
    (P : J → Matrix (Fin n) (Fin n) k)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0)
    (a : J → k)
    (h : ∀ f : Module.Dual ℚ k, Matrix.trace
      ((∑ i ∈ s, a i • P i) * ∑ i ∈ s, (f (a i) : k) • P i) = 0) :
    ∑ i ∈ s, a i • P i = 0 := by
  have hid (i : J) : P i * P i = P i := by simp [hP]
  have ht (f : Module.Dual ℚ k) :
      ∑ i ∈ s, ((multiplicity (P i) : ℚ) * f (a i)) • a i = 0 := by
    refine Eq.trans ?_ (h f)
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [smul_mul_assoc, mul_smul_comm, hid, Matrix.trace_smul, Matrix.trace_smul,
        trace_of_projector (hid i), smul_eq_mul, smul_eq_mul, Rat.smul_def]
      push_cast
      ring
    · intro j _ hji
      rw [smul_mul_assoc, mul_smul_comm, hP, ite_eq_right (Ne.symm hji), smul_zero, smul_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hp : P i = 0
  · rw [hp, smul_zero]
  have ha : a i = 0 := by
    by_contra hn
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hn
    have he := congrArg f (ht f)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, mul_assoc] at he
    have hpos (j : J) (_ : j ∈ s) : 0 ≤ (multiplicity (P j) : ℚ) * (f (a j) * f (a j)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp he i hi
    rw [hf, one_mul, mul_one, Nat.cast_eq_zero] at hz
    exact multiplicity_ne_zero (hid i) hp hz
  rw [ha, zero_smul]

open splitTorus CharacterRestrictionFiniteIndex

variable {G : GroupScheme (Spec (CommRingCat.of k))}

omit [CharZero k] in
theorem torus_differential (ρ : MatrixRepresentation G (Fin n))
    (I : Type u) [Fintype I] [DecidableEq I]
    (j : splitTorus (Spec (CommRingCat.of k)) I ⟶ G) (v : I → k) :
    ρ.tangentMatrix k (targetMap j k (infinitesimalPoint I k v)) =
      ∑ m ∈ weightSupport ρ I j, (∑ i, (m i : k) * v i) • weight ρ I j m := by
  rw [tangentMatrix_splitTorus_weight_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [infinitesimalPoint, MulEquiv.apply_symm_apply, exponentValue]
  change (∏ i, infinitesimalUnit k (v i) ^ m i).val.snd • _ = _
  simp_rw [infinitesimalUnit_zpow]
  rw [prod_infinitesimalUnit]
  rfl

theorem torus_differential_eq_zero (ρ : MatrixRepresentation G (Fin n))
    (I : Type u) [Fintype I] [DecidableEq I]
    (j : splitTorus (Spec (CommRingCat.of k)) I ⟶ G) (v : I → k)
    (h : ∀ w : I → k, Matrix.trace
      (ρ.tangentMatrix k (targetMap j k (infinitesimalPoint I k v)) *
        ρ.tangentMatrix k (targetMap j k (infinitesimalPoint I k w))) = 0) :
    ρ.tangentMatrix k (targetMap j k (infinitesimalPoint I k v)) = 0 := by
  rw [torus_differential]
  refine sum_projectors_eq_zero (weightSupport ρ I j) (weight ρ I j) (weight_mul_weight ρ I j)
    (fun m => ∑ i, (m i : k) * v i) ?_
  intro f
  let w : I → k := fun i => (f (v i) : k)
  have hw (m : I → ℤ) : (f (∑ i, (m i : k) * v i) : k) = ∑ i, (m i : k) * w i := by
    rw [map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast]
  have H := h w
  rw [torus_differential, torus_differential] at H
  simp_rw [hw]
  exact H

theorem traceRadical_eq_bot_of_isSepClosed [IsSepClosed k] [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (ρ : MatrixRepresentation G (Fin n)) (hρ : IsClosedSubgroup ρ) :
    traceRadical ρ k = ⊥ := by
  classical
  refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot _).mpr ?_
  obtain ⟨I, hI, j, X, hX⟩ := torus_factor_of_trace_eq_zero hG ρ hρ x hx
  obtain ⟨v, hv⟩ := infinitesimalLinear_surjective (R := CommRingCat.of k) I k (Additive.ofMul X)
  have hv' : infinitesimalPoint (R := CommRingCat.of k) I k v = X :=
    congrArg Additive.toMul hv
  have hxv : targetMap j k (infinitesimalPoint I k v) = x.toMul := by rw [hv', hX]
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  have hinj : Mono ρ.hom.hom := Over.mono_of_mono_left _
  refine kernelDifferential_injective (A := k) ρ hinj (a₁ := x) (a₂ := 0) ?_
  rw [map_zero, MatrixRepresentation.kernelDifferential_apply, ← hxv]
  apply torus_differential_eq_zero ρ I j v
  intro w
  rw [hxv]
  exact hx (Additive.ofMul (targetMap j k (infinitesimalPoint I k w)))

end Langlands.Stabilization.TwistedElliptic.TraceDensity
