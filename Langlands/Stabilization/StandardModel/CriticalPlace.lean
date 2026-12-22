import Langlands.Stabilization.StandardModel.ComponentForms
import Langlands.Stabilization.StandardModel.TwoPlaceProduct
import Langlands.Stabilization.StandardModel.LiftedPacket

/-! # The expansion at the place of the kernel condition -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization
open Coefficient Global Global.HeckeData ParameterImage

universe u v i t r k y w b l

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F} {q : Place F}

/-- The selected place, its local packet, and the independent products for
the operator and endoscopic terms. The auxiliary finite place is kept distinct. -/
structure CriticalPlace (X : ComponentForms ψ D σ p) (q : Place F) where
  distinct : (.inr p : Place F) ≠ q
  split : D.Splits σ q
  op : ψ.Components → TwoPlaceForms G p q
  endo : ψ.Components → TwoPlaceForms G p q
  volume : HaarData (PlaceGroupPoints F G q)
  packet : LiftedPacket.{t,r,k,y} volume (D.localTests σ q)
  loc : ψ.Components →* packet.S

namespace CriticalPlace

variable {X : ComponentForms ψ D σ p} (V : CriticalPlace.{u,v,t,r,k,y} X q)

/-- Identify the original factors at the auxiliary place and the two local
forms at the selected place, before expanding in the basis of triples. -/
def Realizes : Prop :=
  ∀ x, X.opHere x = (V.op x).atAux D σ ∧ X.opAway x = (V.op x).awayAux D σ ∧
    X.endoHere x = (V.endo x).atAux D σ ∧ X.endoAway x = (V.endo x).awayAux D σ ∧
    ∀ f, (V.op x).atPlaceForm D σ f = V.packet.op (V.loc x) f ∧
      (V.endo x).atPlaceForm D σ f = V.packet.endo (V.loc x) f

/-- The action on the real coordinates of the doubled planes has no
nonzero fixed vector. -/
def WeylRegular {I : Type i} [Fintype I] {B : Signs I} (a : B.raw) : Prop :=
  ∀ z : {i // B.mult i = 2} → ℝ,
    (∀ j, (if a.val j.val = 1 then -z j else z j) = z j) → z = 0

/-- The kernel condition (c) on the two successive local maps, pulled back
to representatives of the component group. -/
def KernelCondition {I : Type i} [Fintype I] {B : Signs I} (d : Determinants B ψ) : Prop :=
  ∀ g, V.packet.image (V.loc (ψ.proj g)) = 1 → ¬ WeylRegular (d.det g).toAdd

variable (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})

/-- The expansion uses the actual local tests, lifted traces, and the
complementary linear forms obtained by contraction at the auxiliary place. -/
def expansion (ε : V.packet.Pi → V.packet.R →* ℂˣ) :
    PlaceExpansion.{0,0,0,0,t,r,k} (X.terms hs ha) where
  Hv := ↥(D.localTests σ q)
  Hw := ↥(D.awayTests σ q)
  prod := D.prodAt σ q V.split
  opv := fun x => (V.op x).atPlaceForm D σ
  endov := fun x => (V.endo x).atPlaceForm D σ
  opw := fun x => (V.op x).away D σ
  endow := fun x => (V.endo x).away D σ
  T := V.packet.T
  Θ := fun τ => (V.packet.basis τ).value
  trivialR := fun τ => (V.packet.basis τ).lift ∈ (V.packet.basis τ).Z
  R := V.packet.R
  rv := fun x => V.packet.image (V.loc x)
  Pi := V.packet.Pi
  triple := V.packet.triple
  a := fun π x => V.packet.coeff π (V.loc x)
  a' := fun π x => (ε π (V.packet.image (V.loc x))).val * V.packet.coeff π (V.loc x)

/-- When the Hecke space is a member of a compatible family there is no
change of tests or of the representatives of triples. -/
def atMember {U : Type w} [Group U] [TopologicalSpace U]
    {N : TwistedMatrixLGroup U} {a : U → ComplexGL N.n}
    (A : FamilySystem.{w,b,l} D N a) (e : A.E)
    {Y : ComponentForms ψ (A.H e) (A.σ e) p}
    (V : CriticalPlace.{u,v,t,r,k,y} Y q) (ε : V.packet.Pi → V.packet.R →* ℂˣ) :
    A.AtPlace e q (V.expansion hs ha ε) where
  split := V.split
  test := Equiv.refl _
  here := Equiv.refl _
  away := Equiv.refl _
  product := fun _ _ => rfl
  volume := V.volume
  basis := V.packet.basis
  theta := fun _ _ => rfl
  trivial := fun _ => Iff.rfl

end CriticalPlace

/-- Produce all four place properties from the separated factors, local
classification inputs, determinant action, and condition (c). -/
def CriticalPlaceStatement : Prop :=
  TwoPlaceProductStatement → LiftedPacketStatement.{t,r,k,y} →
  OperatorTraceLinearityStatement.{y} → CriticalComponentsStatement.{u,v,i} →
  ComponentSignsStatement.{u,v,i} → TorusEllipticStatement.{i} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ D σ p) (V : CriticalPlace.{u,v,t,r,k,y} X q)
    {I : Type i} [Fintype I] {B : Signs I} (d : Determinants B ψ),
    X.Identities hs ha → V.Realizes → V.packet.Spectrum → V.packet.RelativeLabels →
    Finite ψ.scalars → Rotations d → V.KernelCondition d →
    ∃ ε, V.packet.Expansions ε ∧ (V.expansion hs ha ε).Factorizes ∧
      (V.expansion hs ha ε).Expands ∧ (V.expansion hs ha ε).TrivialOnlyAtOne ∧
        (V.expansion hs ha ε).Regular (X.terms hs ha).ell

end Langlands.Stabilization.StandardModel
