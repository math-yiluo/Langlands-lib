import Langlands.Endoscopy.Tempered.WeakAssembly
import Langlands.Endoscopy.Tempered.WeakComponents

/-! # Determinant and block parity at simple sites -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Parameter.GlobalGL Endoscopy.Tempered.WeakGlobalization

universe i w u j v
namespace SiteParity

/-- The determinant character is written additively. In the unitary setting
one can take the trivial group and distinguish the two embeddings by parity. -/
structure Data (C : CuspidalData.{u}) (J : Type j) (Ω : Type v) [AddCommGroup Ω] where
  det : FormalSum C.Class →+ Ω
  det_dual : ∀ s, det (dual C s) = -det s
  character : J → Ω
  target : J → Bool
  distinguish : ∀ a b, character a = character b → target a = target b → a = b

variable {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
  {D : LocalData I W} {C : CuspidalData.{u}} {J : Type j} {Ω : Type v} [AddCommGroup Ω]
  (P : Data C J Ω) (A : D.Simple C)

/-- The parity test restricted to the fixed simple blocks of the assembly. -/
def Allows (A : D.Simple C) (p : Bool) (s : FormalSum C.Class) : Prop :=
  ∀ a, D.sign a ≠ p → Even (s.count (A.entry a))

def Data.Supports (P : Data C J Ω) (A : D.Simple C) (b : J) (s : FormalSum C.Class) : Prop :=
  P.det s = P.character b ∧ Allows A (P.target b) s

/-- For a product the two determinants multiply and both parities are the
one required at the receiving site. A general linear pair contributes neither
an extra character nor an odd multiplicity on a fixed block. -/
structure Closed : Prop where
  product : ∀ (b : J) (s r : FormalSum C.Class),
    P.det s + P.det r = P.character b → Allows A (P.target b) s → Allows A (P.target b) r →
      P.Supports A b (s + r)
  levi : ∀ (b : J) (s r : FormalSum C.Class), P.Supports A b r →
    P.Supports A b (s + dual C s + r)

/-- The only possible second site. The sum of the inducing multiplicities
is the full number of simple blocks. -/
structure Second (e b : J) (regime : Regime) : Prop where
  different : P.target b ≠ D.target
  unique : ∀ c, c ≠ e → P.Supports A c A.param → c = b
  double : ∀ a, D.mult a = 2
  inducing : ∀ a, D.gl a = 1 ∧ D.rem a = 0 ∧ A.glPart.count (A.entry a) = 1
  empty : A.residual = 0
  trivial : P.det A.param = 0 ∧ P.character e = 0 ∧ P.character b = 0
  rank : ∑ a, D.gl a = Fintype.card I
  cases : (regime = .regular ∧ ∀ a, D.sign a = D.target ∧ D.sign a ≠ P.target b) ∨
    (regime = .symplecticDouble ∧ Fintype.card I = 1 ∧
      ∀ a, D.sign a ≠ D.target ∧ D.sign a = P.target b)
  many : 2 ≤ Fintype.card I → regime = .regular ∧ 2 ≤ ∑ a, D.gl a

end SiteParity
open SiteParity

/-- Restrictions on the simple sites that can support a critical parameter. -/
def SiteParityStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
    {D : LocalData I W} {C : CuspidalData.{u}} {J : Type j} {Ω : Type v} [AddCommGroup Ω]
    (P : Data C J Ω) (A : D.Simple C), Closed P A ∧
    ∀ (e : J) (regime : Regime), A.Assembled → D.signs.Pattern regime →
      P.target e = D.target → P.det A.param = P.character e →
      P.Supports A e A.param ∧ ∀ b, b ≠ e →
        (P.Supports A b A.param ↔ Second P A e b regime)

end Langlands.Stabilization.StandardModel
