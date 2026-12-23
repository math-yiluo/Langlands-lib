import Langlands.Stabilization.Vanishing.GlobalSplitting

/-! # Global vanishing for a Levi without correspondence -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

/-- Arthur, *A stable trace formula I*, Theorem 9.1 and Corollary 9.4.
The two induction and splitting hypotheses are independent. -/
def GlobalVanishingStatement {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
    {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ S.twist.star.G)
    (_inner : ¬ S.G.toMultipleGroup.IsQuasiSplit) (_missing : ¬ ComesFrom S.twist r)
    {D : LeviDatum ζ V r} {J : SourceTests S ζ V} {T : GeometricTests ζ V}
    {C : ZCover S} {P : Marking D J C} (H : GlobalTests J T) : Prop :=
  (∀ (B : GeometricInduction P) (_ : StableSplitting B) (σ : ↥D.indices.geometric.Δ)
    (f : T.space), geometricForm H B σ f = 0) ∧
  (∀ (B : SpectralInduction P) (_ : StableSplitting B) (ψ : ↥D.indices.spectral.Φ)
    (f : T.space), spectralForm H B ψ f = 0)

end Langlands.Stabilization.Vanishing
