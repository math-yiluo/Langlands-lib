import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaSteps
import Langlands.Stabilization.TwistedElliptic.StripCovolume

/-! # Reduction of the connected Tamagawa characterization to its arithmetic inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Adelic

universe u

/-- The distinguished class of `H¹(F, G)` is locally trivial, so the localization kernel
is nonempty. -/
theorem shaOne_nonempty {F : Type u} [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) : Nonempty (ShaOne G) :=
  ⟨⟨GaloisH1.neutral G,
    ⟨⟨⟨fun _ => 1, fun _ _ => by simp⟩, IsLocallyConstant.const 1⟩, 1, rfl, fun σ => by simp⟩⟩⟩

/-- **Reduction.** Finiteness of `ker¹(F, G)`, existence of a resolution of the identity and
finiteness and independence of the order of the ambient class group imply the connected
Tamagawa characterization. -/
theorem connectedTamagawaReduction : ConnectedTamagawaReductionStatement.{u} := by
  intro hA hB hC F _ _ G hG
  have := hG.smooth
  have := hG.isAffineHom
  have hSha : Finite (ShaOne G) := hA hG
  obtain ⟨R₀⟩ := hB hG
  have hR := hC hG
  refine ⟨hSha, ⟨R₀⟩, hR, ?_⟩
  have hpos : 0 < (Nat.card R₀.AmbientClassH1 : ℝ) / Nat.card (ShaOne G) := by
    have := (hR R₀).1
    have : Nonempty R₀.AmbientClassH1 := inferInstance
    have := shaOne_nonempty G
    apply div_pos <;> exact_mod_cast Nat.card_pos
  obtain ⟨m, hm, huniq⟩ := connected_existsUnique_isCovolume hG hpos
  refine ⟨m, ⟨hG, _, hm, R₀, rfl⟩, ?_⟩
  rintro m' ⟨_, t', hcov, hord⟩
  unfold HasConnectedOrder at hord
  obtain ⟨R', ht'⟩ := hord
  apply huniq
  have ht : t' = (Nat.card R₀.AmbientClassH1 : ℝ) / Nat.card (ShaOne G) := by
    rw [ht', (hR R').2 R₀]
  rw [← ht]
  exact hcov

end Langlands.Stabilization.TwistedElliptic
