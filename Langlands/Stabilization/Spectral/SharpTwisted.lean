import Langlands.Stabilization.Spectral.SharpOrdinary
import Langlands.Stabilization.Spectral.SharpTorus

/-! # Twisted elliptic coordinates of the trivial sharp projection -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open GroupScheme Endoscopy.SimultaneousTransfer

universe u w

namespace Sharp

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {D : Diagram.{u,u,w}} {A : LocalAction θ D}

/-- Split abelian duality on the subgroup of parameters under consideration.
The class of the central lift is paired with the sharp group by I.2.7. -/
structure SplitCharacter (P : LocalTransfer A 1) (e : D.E) where
  lift : SplitLift (P.datum e)
  identifies : IsEmpty lift.B.simple → IsTorus G
  parameters : Subgroup (P.W → Local.DualTwist.Sharp lift.B lift.twist)
  belongs : lift.parameter ∈ parameters
  pairing : parameters →* (Points θ →* ℂˣ)
  faithful : Function.Injective pairing
  transfer : pairing ⟨lift.parameter, belongs⟩ = (P.omegaSharp e).val

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Ordinary realization of a target with trivial inner twist. `stable`
passes from the invariant space of the ordinary group to the stable target. -/
structure OrdinaryTarget (P : LocalTransfer A 1) (e : D.E) where
  H : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine H.X.left]
  [finiteType : LocallyOfFiniteType H.X.hom]
  commutes : IsTorus H → ∀ x ∈ (P.datum e).dual, ∀ y ∈ (P.datum e).dual, x * y = y * x
  diagram : Diagram.{u,u,w}
  action : LocalAction (Iso.refl H) diagram
  compact : Subgroup (rationalPoints H)
  spectrum : OrdinarySpectrum action compact
  stable : diagram.source.Q →ₗ[ℂ] (D.stable (D.top e)).Q
  invariant : ∀ a f, stable (action.act a f) = stable f

attribute [instance] OrdinaryTarget.affine OrdinaryTarget.finiteType

variable {P : LocalTransfer A 1} {e : D.E}

/-- A stable linear form whose ordinary pullback factors through the
elliptic Fourier restriction. -/
def OrdinaryTarget.IsElliptic (B : OrdinaryTarget P e)
    (l : (D.stable (D.top e)).Q →ₗ[ℂ] ℂ) : Prop :=
  ∃ φ : (B.spectrum.Triplet → ℂ) →ₗ[ℂ] ℂ, ∀ f, l (B.stable f) = φ (B.spectrum.elliptic f)

/-- The split presentation, the spherical fundamental lemma and the spectral
transfer expansion of a family of twisted elliptic coordinates. -/
structure TwistedSpectrum (P : LocalTransfer A 1) (K : Subgroup (rationalPoints G)) where
  character : ∀ e, SplitCharacter P e
  target : ∀ e, OrdinaryTarget P e
  spherical : ∀ f, A.Spherical K f → ∀ e, P.T f e = 0 ∨
    ∃ g, (target e).action.Spherical (target e).compact g ∧ (target e).stable g = P.T f e
  Triplet : Type w
  row : Triplet → D.source.Q →ₗ[ℂ] ℂ
  component : Triplet → ∀ e, (D.stable (D.top e)).Q →ₗ[ℂ] ℂ
  elliptic_component : ∀ i e, (target e).IsElliptic (component i e)
  expansion : ∀ i f, row i f = ∑ᶠ e, component i e (P.T f e)

variable {K : Subgroup (rationalPoints G)}

def TwistedSpectrum.elliptic (B : TwistedSpectrum P K) (f : D.source.Q) :
    B.Triplet → ℂ := fun i => B.row i f

end Sharp

open Sharp

/-- MW X.6.1(iii), including the projected expansion of X.6.1(1) and the
unit specialization in the split case. -/
def SharpTwistedStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {θ : G ≅ G} {D : Diagram.{u,u,w}} {A : LocalAction θ D}
    {P : LocalTransfer A 1} {K : Subgroup (rationalPoints G)}
    (B : TwistedSpectrum P K) (s : A.Representatives) (f : D.source.Q),
    (∀ ξ : Extension θ 1, ∀ i, B.elliptic (A.project s ξ f) i =
      ∑ᶠ e, if P.omegaSharp e = ξ then B.component i e (P.T f e) else 0) ∧
    (¬ IsTorus G → ∀ e, P.omegaSharp e = trivialExtension θ → ¬ IsTorus (B.target e).H) ∧
    (¬ IsTorus G → A.Spherical K f →
      B.elliptic (A.project s (trivialExtension θ) f) = 0) ∧
    (¬ IsTorus G → A.IsUnit K f →
      B.elliptic (A.project s (trivialExtension θ) f) = 0)

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpTwistedStatement
