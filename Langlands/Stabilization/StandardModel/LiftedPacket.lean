import Langlands.Stabilization.Global.SupplementaryTraces
import Langlands.Analysis.OperatorTraceStatement

/-! # Two expansions of a local packet in lifted traces -/

noncomputable section
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Langlands.Stabilization.Global

universe t r p y

variable {H : Type} [Group H] [TopologicalSpace H]

/-- A local Levi packet with a choice of lifted trace on each orbit of triples.
The group `S` maps onto the local R-group. `pair` extends the Levi pairing,
and `label` is the character from local endoscopic classification. -/
structure LiftedPacket (M : HaarData H) (Q : Submodule ℂ (H → ℂ)) where
  T : Type t
  basis : T → LiftedTrace.{y} M Q
  S : Type
  [sGroup : Group S]
  R : Type r
  [rGroup : Group R]
  image : S →* R
  onto : Function.Surjective image
  square : ∀ r : R, r ^ 2 = 1
  Pi : Type p
  [finite : Fintype Pi]
  triple : Pi → R → T
  project : ∀ π r, (basis (triple π r)).extension →* R
  kernel : ∀ π r, (project π r).ker = (basis (triple π r)).Z
  orbit : ∀ π r, IsConj (project π r (basis (triple π r)).lift) r
  phase : Pi → R → ℂˣ
  pair : Pi → S →* ℂˣ
  J : Pi → Type
  [parts : ∀ π, Fintype (J π)]
  constituent : ∀ π, J π → TestAction.{y} M Q
  eigen : ∀ π, J π → R →* ℂˣ
  label : ∀ π, J π → S →* ℂˣ

attribute [instance] LiftedPacket.sGroup LiftedPacket.rGroup LiftedPacket.finite LiftedPacket.parts

namespace LiftedPacket

variable {M : HaarData H} {Q : Submodule ℂ (H → ℂ)} (P : LiftedPacket.{t,r,p,y} M Q)

/-- The normalized intertwiner in the chosen representative, including the
scalar due to the choice of lift. -/
def twisted (π : P.Pi) (r : P.R) (f : Q) : ℂ :=
  let B := P.basis (P.triple π r)
  operatorTrace (((P.phase π r).val • B.R B.lift) ∘L B.induction.act f)

def character (π : P.Pi) (j : P.J π) (f : Q) : ℂ :=
  operatorTrace ((P.constituent π j).act f)

/-- Trace decomposition of each induced action by its R-eigencharacters. -/
def Spectrum : Prop :=
  ∀ π r f, P.twisted π r f = ∑ j, (P.eigen π j r).val * P.character π j f

/-- Restriction to the Levi and compatibility of the relative labels on each
fibre. No base point for the endoscopic labeling is prescribed. -/
def RelativeLabels : Prop :=
  ∀ π, ∃ j₀ : P.J π, (∀ s ∈ P.image.ker, P.label π j₀ s = P.pair π s) ∧
    ∀ j s, P.label π j s = P.label π j₀ s * P.eigen π j (P.image s)

def op (s : P.S) (f : Q) : ℂ :=
  ∑ π, (P.pair π s).val * P.twisted π (P.image s) f

def endo (s : P.S) (f : Q) : ℂ :=
  ∑ π, ∑ j, (P.label π j s).val * P.character π j f

def coeff (π : P.Pi) (s : P.S) : ℂ :=
  (P.pair π s).val * (P.phase π (P.image s)).val

def theta (π : P.Pi) (r : P.R) (f : Q) : ℂ := (P.basis (P.triple π r)).value f

/-- Both forms in the same basis with a sign character on each Levi fibre. -/
def Expansions (ε : P.Pi → P.R →* ℂˣ) : Prop :=
  (∀ π r, ε π r = 1 ∨ ε π r = -1) ∧
  ∀ s f,
    P.op s f = ∑ π, P.coeff π s * P.theta π (P.image s) f ∧
    P.endo s f = ∑ π, ((ε π (P.image s)).val * P.coeff π s) * P.theta π (P.image s) f

end LiftedPacket

/-- Identify classes with trivial R-coordinate, and descend the ambiguity of
local labeling to a sign on the R-group to compute both expansions. -/
def LiftedPacketStatement : Prop :=
  OperatorTraceLinearityStatement.{y} →
  ∀ {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} (P : LiftedPacket.{t,r,p,y} M Q),
    (∀ π r, (P.basis (P.triple π r)).lift ∈ (P.basis (P.triple π r)).Z ↔ r = 1) ∧
    (P.Spectrum → P.RelativeLabels → ∃ ε, P.Expansions ε)

end Langlands.Stabilization.StandardModel
