import Langlands.Stabilization.Spectral.SharpPoints
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.Endoscopy.Data.Basic

/-! # The local sharp characters and the projections of invariant tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.Data Endoscopy.Generic
  Endoscopy.Parameter

universe u w

namespace Sharp

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Local characters that restrict to `ω`, including the quotient characters when `ω = 1`. -/
abbrev Extension (θ : G ≅ G) (ω : rationalPoints G →* ℂˣ) :=
  {ξ : Points θ →* ℂˣ // ξ.comp (rational θ) = ω}

/-- A local invariant test space with the conjugation action and a presentation
of the finite quotient of the sharp group by the image of rational points. -/
structure LocalAction (θ : G ≅ G) (D : Diagram.{u,u,w}) where
  Q : Type u
  [group : CommGroup Q]
  [finite : Fintype Q]
  quotientMap : Points θ →* Q
  onto : Function.Surjective quotientMap
  kernel : quotientMap.ker = (rational θ).range
  point : D.source.Index → Regular θ
  value : D.source.Test →ₗ[ℂ] (rationalPoints G → ℂ)
  faithful : Function.Injective value
  act : Points θ →* Module.End ℂ D.source.Q
  pullback : ∀ a f, ∃ g, (∀ p q, Conjugates θ a p q → value g p = value f q) ∧
    D.source.classOf g = act a (D.source.classOf f)

attribute [instance] LocalAction.group LocalAction.finite

variable {θ : G ≅ G} {D : Diagram.{u,u,w}} {ω : rationalPoints G →* ℂˣ}

namespace LocalAction

variable (A : LocalAction θ D)

abbrev Representatives := {s : A.Q → Points θ // Function.RightInverse s A.quotientMap}

/-- Normalized average with the character itself, in the convention of X.6.1. -/
def project (s : A.Representatives) (ξ : Extension θ ω) (f : D.source.Q) : D.source.Q :=
  (Fintype.card A.Q : ℂ)⁻¹ • ∑ q, (ξ.val (s.val q) : ℂ) • A.act (s.val q) f

/-- The class of the characteristic function in a chart with origin in `K̃`. -/
def IsUnit (K : Subgroup (rationalPoints G)) (f : D.source.Q) : Prop :=
  ∃ g, D.source.classOf g = f ∧ A.value g = (K : Set (rationalPoints G)).indicator (fun _ => 1)

/-- Setwise invariance of `K̃` in the chosen chart. -/
def Preserves (K : Subgroup (rationalPoints G)) (Ksharp : Subgroup (Points θ)) : Prop :=
  ∀ a ∈ Ksharp, ∀ p q, Conjugates θ a p q → (p ∈ K ↔ q ∈ K)

end LocalAction

/-- Regular transfer factors, with the fixed measure normalizations in the
matching rows. Conjugation permutes the matching classes up to a rational
change of representative. The orbital forms carry the corresponding weight. -/
structure LocalTransfer (A : LocalAction θ D) (ω : rationalPoints G →* ℂˣ) where
  W : Type w
  [group : Group W]
  [topology : TopologicalSpace W]
  L : TwistedMatrixLGroup W
  cocycle : W → ComplexGL L.n
  datum : D.E → EndoscopicDatum L cocycle
  elliptic : ∀ e, (datum e).IsElliptic
  m : D.Rows
  T : D.source.Q →ₗ[ℂ] D.Elliptic
  transfers : D.Transfers m T
  separates : Function.Injective T
  determines : ∀ e, (m e).Determines
  Δ : ∀ e, (m e).regular → Regular θ → ℂ
  coeff : ∀ e j i, i ∈ ((m e).coeff j).support → (m e).coeff j i = Δ e j (A.point i)
  omegaSharp : D.E → Extension θ ω
  factor : ∀ e j a (p q : Regular θ), Conjugates θ a p.val q.val →
    Δ e j q = ((omegaSharp e).val a : ℂ) * Δ e j p
  transport : ∀ e j a, ∃ b : Equiv.Perm ↥((m e).coeff j).support,
    ∀ i, ∃ (q : Regular θ) (g : rationalPoints G),
      Conjugates θ a (A.point i.val).val q.val ∧
      Conjugates θ (rational θ g) q.val (A.point (b i).val).val ∧
      ∀ f, D.source.eval i.val (A.act a f) = (ω g : ℂ) * D.source.eval (b i).val f

attribute [instance] LocalTransfer.group LocalTransfer.topology

namespace LocalTransfer

variable {A : LocalAction θ D} (P : LocalTransfer A ω)

/-- All the distinct characters supplied by the elliptic transfer factors. -/
def characters : Finset (Extension θ ω) :=
  letI := Fintype.ofFinite D.E
  Finset.univ.image P.omegaSharp

/-- In a pinned unramified presentation the distinguished lift of inertia
is contained in the subgroup of the datum. -/
def Unramified (I : Subgroup P.W) (e : D.E) : Prop :=
  ∀ i ∈ I, ((1 : ComplexGL P.L.n), i) ∈ (P.datum e).group

/-- The unit support and character implications of VII.2.1. -/
def UnitTransfer (I : Subgroup P.W) (Ksharp : Subgroup (Points θ)) (f : D.source.Q) : Prop :=
  (∀ e, ¬ P.Unramified I e → P.T f e = 0) ∧
    ∀ e, P.Unramified I e → Ksharp ≤ (P.omegaSharp e).val.ker

end LocalTransfer

end Sharp

open Sharp

/-- X.6.1(i), the eigencharacter of the projected test and X.6.2(i). -/
def SharpProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {θ : G ≅ G} {D : Diagram.{u,u,w}} {ω : rationalPoints G →* ℂˣ}
    (A : LocalAction θ D) (P : LocalTransfer A ω) (s : A.Representatives) (f : D.source.Q),
    (∀ a e, P.T (A.act a f) e = ((P.omegaSharp e).val a : ℂ)⁻¹ • P.T f e) ∧
    (∑ ξ ∈ P.characters, A.project s ξ f) = f ∧
    ∀ ξ : Extension θ ω,
      (∀ e, P.T (A.project s ξ f) e = if P.omegaSharp e = ξ then P.T f e else 0) ∧
      (∀ t, A.project s ξ f = A.project t ξ f) ∧
      (∀ a, A.act a (A.project s ξ f) = (ξ.val a : ℂ)⁻¹ • A.project s ξ f) ∧
      (A.project s ξ f ≠ 0 → ∃ e, P.omegaSharp e = ξ ∧ P.T f e ≠ 0) ∧
      ∀ (K : Subgroup (rationalPoints G)) (Ksharp : Subgroup (Points θ)) (I : Subgroup P.W),
        K.map (rational θ) ≤ Ksharp → A.IsUnit K f →
        (LocalAction.Preserves K Ksharp ∨ P.UnitTransfer I Ksharp f) →
        A.project s ξ f ≠ 0 → Ksharp ≤ ξ.val.ker

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpProjectionStatement
