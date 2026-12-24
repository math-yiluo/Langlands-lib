import Langlands.Stabilization.Vanishing.GlobalVanishing
import Langlands.Stabilization.Vanishing.GlobalSplittingProof

/-! # Proof of geometric and spectral vanishing for a missing Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

section Auxiliary

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
  {R : GroupScheme (Spec (CommRingCat.of F))}

/-- Vanishing on every extension, before choosing a section of restriction. -/
theorem StableInduction.total_zero {r : R ⟶ S.twist.star.G} (missing : ¬ ComesFrom S.twist r)
    {D : LeviDatum ζ V r} {J : SourceTests S ζ V} {C : ZCover S} {P : Marking D J C}
    {α : Type} (B : StableInduction P α) (L : StableSplitting B) (a : α) (f : J.Test) :
    B.total a f = 0 := by
  obtain ⟨U, _, cancel, exchange⟩ := (globalSplitting r missing B L).2.2
  rw [exchange a f]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨_, _, _, _, zero⟩ := cancel i
  rw [zero a f, mul_zero]

end Auxiliary

theorem globalVanishing {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
    {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ S.twist.star.G)
    (inner : ¬ S.G.toMultipleGroup.IsQuasiSplit) (missing : ¬ ComesFrom S.twist r)
    {D : LeviDatum ζ V r} {J : SourceTests S ζ V} {T : GeometricTests ζ V}
    {C : ZCover S} {P : Marking D J C} (H : GlobalTests J T) :
    GlobalVanishingStatement r inner missing (P := P) H :=
  ⟨fun B L σ f => B.total_zero missing L σ (H.extend f),
    fun B L ψ f => B.total_zero missing L ψ (H.extend f)⟩

end Langlands.Stabilization.Vanishing
