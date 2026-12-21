import Langlands.Stabilization.StandardModel.ComponentSigns
import Langlands.Stabilization.StandardModel.SigmaApplication
import Langlands.Stabilization.StandardModel.TorusElliptic

/-! # Elliptic components in determinant coordinates -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization Coefficient
open MokComponents

universe u v i

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {I : Type i} [Fintype I] {D : Signs I}

namespace ParameterImage

/-- Classes containing an elliptic element in the central quotient. -/
def ellipticSet (ψ : ParameterImage L P) (B : Barred ψ.centralizer (fixedG L.untwisted)) :
    Set ψ.Components :=
  {x | ∃ y ∈ B.component (ψ.barredEquiv B x), Elliptic B.group y}

variable {ψ : ParameterImage L P}

/-- The rotations of the doubled blocks before division by the fixed centre.
The determinant bit of a plane describes conjugation on its rotations. -/
structure Rotations (d : Determinants D ψ) where
  rot : ({i // D.mult i = 2} → ℂˣ) →* ψ.centralizer
  continuous : Continuous rot
  injective : Function.Injective rot
  image : rot.range = d.det.ker
  action : ∀ g z, g * rot z = rot (fun i =>
    if (d.det g).toAdd.val i.val = 1 then (z i)⁻¹ else z i) * g

/-- The actual component of any raw determinant vector. -/
def ReadsDeterminants (d : Determinants D ψ) (ρ : D.raw →+ Additive ψ.Components) : Prop :=
  Function.Surjective ρ ∧
  (∀ a, ρ a = 0 ↔ ∃ b : Bit, ∀ i, a.val i = b * D.z i) ∧
  ∀ g, (ρ (d.det g).toAdd).toMul = ψ.proj g

/-- Read a raw vector using the indicated labeling of the unitary group. -/
def ReadsLabels (ρ : D.raw →+ Additive ψ.Components) {κ : Type} (odd : κ → Bool)
    (tag : κ → I) (loc : MokComponents.Components odd ≃* ψ.Components) : Prop :=
  ∀ a, (ρ a).toMul = loc (QuotientGroup.mk' _ (Signs.mokSignsOf tag a))

end ParameterImage
open ParameterImage

/-- Read components in every regime. In the rotation case identify the
geometric elliptic subset, the endoscopic weight and the connected term. -/
def CriticalComponentsStatement : Prop :=
  ComponentSignsStatement.{u,v,i} → TorusEllipticStatement.{i} →
  ∀ {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) {I : Type i} [Fintype I] {D : Signs I} (d : Determinants D ψ),
    ∃ ρ : D.raw →+ Additive ψ.Components, ReadsDeterminants d ρ ∧
    (MokSignsStatement.{i,i} → ∀ {κ : Type} (odd : κ → Bool) (tag : κ → I),
      D.MokLabels odd tag → ∃ loc, ReadsLabels ρ odd tag loc) ∧
    ∀ (B : Barred ψ.centralizer (fixedG L.untwisted)), Finite ψ.scalars → Rotations d →
      (∀ a, (ρ a).toMul ∈ ψ.ellipticSet B ↔ ∀ i, D.mult i = 2 → a.val i = 1) ∧
      (∀ (h : SigmaEnumerations) (σ : Sigma) a,
        B.ePsi h σ (ψ.barredEquiv B (ρ a).toMul) =
          if ∀ i, D.mult i = 2 → a.val i = 1 then
            ((2 : ℝ) ^ Nat.card {i // D.mult i = 2})⁻¹ * σ (n := B.m) ⊥ else 0) ∧
      ((∃ i, D.mult i = 2) → ∀ σ : Sigma, SigmaSupport σ → B.sigmaPsi σ = 0) ∧
      (MokSignsStatement.{i,i} → ∀ (q r : ℕ) (tag : Fin r → I),
        D.MokLabels (odd1 q r) tag → (∀ i, D.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < q) →
        ∃ loc, ReadsLabels ρ (odd1 q r) tag loc ∧
          ψ.ellipticSet B = ↑((ell1 q r).map loc.toEquiv.toEmbedding))

end Langlands.Stabilization.StandardModel
