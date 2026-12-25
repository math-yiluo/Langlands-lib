import Langlands.Stabilization.StandardModel.PlaneWeights
import Langlands.Stabilization.StandardModel.FiniteWeights
import Langlands.Stabilization.StandardModel.SigmaApplicationProof

/-! # Computation of the barred plane coefficients -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization
open MokComponents ParameterImage Coefficient

universe u v i

private theorem card_double {I : Type i} [Fintype I] {D : Signs I} {q r : ℕ}
    (hq : q ≤ r) (tag : Fin r → I) (hi : Function.Injective tag)
    (hd : ∀ i, D.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < q) :
    Nat.card {i // D.mult i = 2} = q := by
  let f : Fin q → {i // D.mult i = 2} := fun k =>
    ⟨tag (k.castLE hq), (hd _).2 ⟨k.castLE hq, rfl, k.isLt⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro j k hjk
      exact Fin.ext (congrArg (@Fin.val r) (hi (congrArg Subtype.val hjk)))
    · rintro ⟨i, hi'⟩
      obtain ⟨k, hk, hlt⟩ := (hd i).1 hi'
      exact ⟨⟨k.val, hlt⟩, Subtype.ext hk⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

theorem planeWeights : PlaneWeightsStatement.{u,v,i} := by
  intro critical signs torus h W _ L P _ ψ I _ D d
  obtain ⟨ρ, hρ, _, hB⟩ := critical signs torus ψ d
  refine ⟨ρ, hρ, ?_⟩
  intro B hfin rot
  obtain ⟨hell, he, _, hlab⟩ := hB B hfin rot
  have coeff (y : ψ.Components) :
      B.iPsi h.1 (ψ.barredEquiv B y) =
        (if y ∈ ψ.ellipticSet B then 1 / 2 ^ Nat.card {i // D.mult i = 2} else 0) := by
    obtain ⟨a, ha⟩ := hρ.1 (Additive.ofMul y)
    have hy : (ρ a).toMul = y := congrArg Additive.toMul ha
    rw [← hy, ← Rat.cast_inj (α := ℝ), (sigmaApplication h ψ B _).1,
      he h.1 h.constants a, h.constants_bot, if_congr (hell a) rfl rfl]
    split <;> simp [one_div]
  refine ⟨hell, fun y => ⟨coeff y, (sigmaApplication h ψ B y).1.symm⟩, ?_⟩
  intro mok weights q r hq tag labels hd
  obtain ⟨loc, hloc, set_eq⟩ := hlab mok q r tag labels hd
  refine ⟨loc, hloc, set_eq, ?_⟩
  intro z
  have mem : loc z ∈ ψ.ellipticSet B ↔ z ∈ ell1 q r := by
    rw [set_eq, Finset.mem_coe, Finset.mem_map]
    exact ⟨fun ⟨w, hw, hwz⟩ => loc.injective hwz ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  have hi : B.iPsi h.1 (ψ.barredEquiv B (loc z)) = torusWeight (doubleSigns hq z) := by
    rw [coeff, weights.2.1, card_double hq tag labels.2.1 hd,
      if_congr (mem.trans (weights.2.2 q r hq z).1.symm) rfl rfl]
  exact ⟨hi, by rw [hi, ← Nat.card_congr loc.toEquiv]; rfl⟩

end Langlands.Stabilization.StandardModel
