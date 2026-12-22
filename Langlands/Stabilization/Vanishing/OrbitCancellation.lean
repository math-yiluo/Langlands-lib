import Langlands.Stabilization.Vanishing.LeviTranslation
import Langlands.Stabilization.Vanishing.LiftOrbits

/-! # Stable forms on a fibre of the Levi projection -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted Langlands.Endoscopy.LocalDuality

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
  {Λ T : Type*} {J : SourceTests S ζ V} {ambient : Λ → Ambient S ζ}
  {R : GroupScheme (Spec (CommRingCat.of F))} {r : R ⟶ S.twist.star.G}
  {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

/-- One choice of auxiliary embedding and stable orbital coordinates for an
entire fibre. The admissible subspace may be smaller than all functions. -/
structure LeviFibre (J : SourceTests S ζ V) (ambient : Λ → Ambient S ζ) where
  L : LeviRows S V
  descent : ∀ i, (L.atPlace i).Descent
  terms : LeviTerms L
  X : ∀ x, Restriction L (ambient x)
  W : Submodule ℂ (L.Row → ℂ)
  mem : ∀ x f, (X x).transfer J f ∈ W

namespace LeviFibre

variable (Y : LeviFibre J ambient)

/-- Evaluation of a stable distribution on the modified constant term. -/
def evaluate (d : Y.W →ₗ[ℂ] ℂ) (x : Λ) : J.Test →ₗ[ℂ] ℂ :=
  d.comp (((Y.X x).transfer J).codRestrict Y.W (Y.mem x))

/-- The local character and comparison laws for a corresponding tuple,
using the images of representatives from the intersection of centres. -/
def Compatible [CommGroup T] (C : ZCover S) (pos : Λ → T)
    (A : LeviCentres D Γ V) (q : SplittingAction F Γ) (B : LeviArithmetic A q S.twist r)
    (shift : A.quotient →* T) : Prop :=
  Y.L.Corresponds → ∃ P : LeviPullbacks A q B,
    ∀ x y (z : A.joint), pos y = pos x * shift (A.classOf z) →
      Shift C Y.terms (Y.X x) (Y.X y) (localValue A q P)
        (fun i => ⟨z.val, (iInf_le A.central i) z.property⟩)

end LeviFibre

/-- Support, the positive character law for inverse translation, and
cancellation on each full orbit in a projection fibre. -/
def OrbitCancellationStatement {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
    {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ S.twist.star.G)
    (_hr : IsLeviIn r) (_missing : ¬ ComesFrom S.twist r) (_hv : V.Nonempty)
    {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] (A : LeviCentres D Γ V)
    (q : SplittingAction F Γ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : E →ₗ[ℝ] DualDirections D) (_hs : A.Splits E c) (B : LeviArithmetic A q S.twist r)
    {Λ T : Type*} [CommGroup T] (pos : Λ → T) (shift : A.quotient →* T)
    {J : SourceTests S ζ V} {ambient : Λ → Ambient S ζ} (Y : LeviFibre J ambient)
    (C : ZCover S) (_comp : Y.Compatible C pos A q B shift) : Prop :=
  (¬ Y.L.Corresponds → ∀ x, (Y.X x).transfer J = 0) ∧
  (Y.L.Corresponds → ∃ (P : LeviPullbacks A q B) (ψ : A.quotient →* ℂˣ), ψ ≠ 1 ∧
    (∀ z : A.joint, ψ (A.classOf z) =
      ∏ i, localValue A q P i ⟨z.val, (iInf_le A.central i) z.property⟩) ∧
    ∀ x y a, pos y = pos x * shift a⁻¹ → Transforms J (Y.X x) (Y.X y) (ψ a)) ∧
  ∀ [Fintype A.quotient] (x : A.quotient → Λ),
    (∀ a, pos (x a) = pos (x 1) * shift a) →
    ∀ (d : Y.W →ₗ[ℂ] ℂ) (f : J.Test), ∑ a, Y.evaluate d (x a) f = 0

end Langlands.Stabilization.Vanishing
