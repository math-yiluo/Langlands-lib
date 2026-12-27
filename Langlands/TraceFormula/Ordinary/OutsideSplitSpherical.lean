import Langlands.TraceFormula.Ordinary.OutsideSphericalStar
import Langlands.TraceFormula.Ordinary.OutsideSplitStar
import Langlands.Global.Factors.HeckeThetaCoefficients

/-! # The local spherical transform of the split torus of SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical Langlands.Stabilization.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.Global Langlands.Global.CompletionPadic Langlands.LocalFactor.PadicAbelian
open Langlands.Endoscopy.Data.SL2EllipticTorus Langlands.ClassFieldTheory.Global
open scoped ComplexConjugate CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

variable {K : Type} [Field K] [NumberField K]

private theorem singleton_transversal (v : FinitePlace K) (g : Points v) :
    IsDoubleCosetTransversal (level v).toSubgroup g {g} := by
  let H := (level v).toSubgroup
  refine ⟨fun x hx => ⟨1, H.one_mem, 1, H.one_mem, by simpa using hx⟩, ?_⟩
  intro k hk l hl
  refine ⟨g, ⟨Finset.mem_singleton_self _, ?_⟩, fun x hx => Finset.mem_singleton.mp hx.1⟩
  have e : k * g = g * k := (coordinate v).injective (by rw [map_mul, map_mul, mul_comm])
  rw [e, mul_assoc, inv_mul_cancel_left]
  exact H.mul_mem hk hl

/-- The point of the split torus with coordinate a uniformizer. -/
def primePoint (v : FinitePlace K) : Points v :=
  (coordinate v).symm (uniformizerUnit (topologicalData v))

theorem level_remainder (v : FinitePlace K) (g : Points v) :
    (primePoint v ^ (topologicalData v).ord (coordinate v g : FiniteCompletion K v))⁻¹ * g ∈
      level v := by
  apply (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
    (K := K) (v := v) (a := coordinate v _)).mpr
  apply (unitsExponent_eq_one_iff v _).mp
  rw [map_mul, map_inv, map_zpow, primePoint, ContinuousMulEquiv.apply_symm_apply]
  have h := ord_uniformizerUnit_zpow_inv_mul (topologicalData v) (coordinate v g)
  rw [HeckeDivisor.ord_eq_neg_unitsExponent] at h
  exact Multiplicative.toAdd.injective (neg_eq_zero.mp h)

theorem eigen_of_trivial_level (v : FinitePlace K) (f : Points v →* ℂ)
    (hf : ∀ k ∈ level v, f k = 1) :
    eigen v (parameter (f.toHomUnits (primePoint v))) = f := by
  ext g
  let n := (topologicalData v).ord (coordinate v g : FiniteCompletion K v)
  have h : (f.toHomUnits (primePoint v) ^ n)⁻¹ * f.toHomUnits g = 1 := by
    rw [← map_zpow, ← map_inv, ← map_mul]
    exact Units.ext (hf _ (level_remainder v g))
  change (parameter.symm (parameter (f.toHomUnits (primePoint v))) : ℂ) ^ n = _
  rw [Equiv.symm_apply_apply, ← Units.val_zpow_eq_zpow_val, (inv_mul_eq_one.mp h)]
  rfl

theorem satake_surjective (K : Type) [Field K] [NumberField K] : (spectrum K).SatakeSurjective := by
  intro v _ f hf
  change IsSphericalCharacter (level v).toSubgroup f at hf
  obtain ⟨_, φ, h1, hK, he⟩ := hf
  have h (x y : Points v) : φ (y * x) = f x * φ y := by
    simpa only [Finset.sum_singleton] using he x _ (singleton_transversal v x) y
  have heq (x) : φ x = f x := by simpa only [one_mul, h1, mul_one] using h x 1
  let ψ : Points v →* ℂ := {
    toFun := φ
    map_one' := h1
    map_mul' x y := by rw [h, heq y, mul_comm] }
  have hψ : ∀ k ∈ level v, ψ k = 1 := by
    intro k hk
    change φ k = 1
    simpa only [mul_one, h1] using hK 1 k hk 1 (level v).one_mem
  refine ⟨parameter (ψ.toHomUnits (primePoint v)), ?_⟩
  change ⇑(eigen v _) = f
  rw [eigen_of_trivial_level v ψ hψ]
  exact funext heq

theorem eigen_star (v : FinitePlace K) (z : ℂˣ) (g : Points v) :
    eigen v (parameter ((star z)⁻¹)) g = conj (eigen v (parameter z) g⁻¹) := by
  have hi := congrArg (Units.val : ℂˣ → ℂ) (map_inv (eigen v (parameter z)).toHomUnits g)
  rw [Units.val_inv_eq_inv_val, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits] at hi
  rw [hi]
  simp [eigen, Units.coe_star, Units.val_inv_eq_inv_val]

theorem hermitian_transform (K : Type) [Field K] [NumberField K] :
    Satake.HermitianTransform (spectrum K) := by
  intro v _ c
  obtain ⟨z, rfl⟩ := parameter.surjective c
  refine ⟨lift z, lift ((star z)⁻¹), rfl, ?_, fun g =>
    ⟨{g}, {g⁻¹}, singleton_transversal v g, singleton_transversal v g⁻¹, ?_⟩⟩
  · change torus ((star z)⁻¹) = (star (torus z))⁻¹
    rw [star_torus, map_inv]
  · simp only [Finset.card_singleton, Nat.cast_one, one_mul]
    exact eigen_star v z g

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
