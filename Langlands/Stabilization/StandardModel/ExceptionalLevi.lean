import Langlands.Stabilization.StandardModel.ExceptionalFamilies
import Langlands.Stabilization.StandardModel.CompanionTrace

/-! # The proper Levi packet in the exceptional correction -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Tempered Global ExceptionalFamilies

universe m k z

namespace ExceptionalLevi

/-- Proper Levi labels and the positive multiplicity of a member selected by
its packet character. The indexing may be infinite. -/
structure Packet (C : ComponentTerms.{0,0}) where
  S : Type
  [group : CommGroup S]
  [finite : Fintype S]
  toLevi : C.S ≃* S
  epsilon : S →* ℤˣ
  sign : ∀ x, C.sign x = epsilon (toLevi x)
  I : Type k
  pairing : I → S →* ℤˣ
  m : ℕ
  positive : 0 < m

attribute [instance] Packet.group Packet.finite

variable {C : ComponentTerms.{0,0}} (P : Packet.{k} C)

/-- The multiplicity rule on the lower-degree packet. -/
def multiplicity (i : P.I) : ℕ := if P.pairing i = P.epsilon then P.m else 0

/-- The factor multiplying the normalized difference of traces with
coefficient one eighth. Here `c` already includes the trace-formula weight. -/
def scale (c : ℚ) (i : P.I) : ℝ :=
  8 * (c : ℝ) * Fintype.card P.S * multiplicity P i / P.m

def value (i : P.I) (x : C.S) : ℂ := ((P.pairing i (P.toLevi x) : ℤ) : ℂ)

variable (Q : MokSummed.GlobalFamilies.{0,0,m,m} C)
    {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {D : Submodule ℂ (H → ℂ)} (T : P.I → CompanionAction.{z} M D) (test : Q.Fam → D)

/-- The two expansions before inserting the shift in the component sum.
The endoscopic expansion uses the adjunction to the induced character. -/
structure Expansions : Prop where
  operator : ∀ x Y, C.op x (Q.member Y) = ∑' i, value P i x * (T i).twisted (test Y)
  endoscopic : ∀ x Y, C.endo x (Q.member Y) =
    ∑' i, value P i (C.sPsi * x) * (T i).levi (test Y)

/-- Only finitely many induced test operators are nonzero on any one family. -/
def Supported : Prop := ∀ Y, ∃ U : Finset P.I, ∀ i ∉ U, (T i).induction.act (test Y) = 0

/-- The weighted sum before decomposing the negative spaces. -/
def contribution (c : ℚ) (Y : Q.Fam) (i : P.I) : ℂ :=
  (scale P c i : ℂ) * ((1 / 8 : ℂ) * ((T i).levi (test Y) - (T i).twisted (test Y)))

end ExceptionalLevi

open ExceptionalLevi

/-- The lower-degree multiplicity projection and its application to the
exceptional component sum on compatible families. -/
def ExceptionalLeviStatement : Prop :=
  ∀ {C : ComponentTerms.{0,0}} (P : Packet.{k} C) (c : ℚ), 0 < c →
    (∀ i, (multiplicity P i : ℂ) = (P.m : ℂ) / Fintype.card P.S *
      ∑ x : C.S, ((C.sign x : ℤ) : ℂ) * value P i x) ∧
    (∀ i, 0 ≤ scale P c i) ∧
    ∀ (Q : MokSummed.GlobalFamilies.{0,0,m,m} C)
      {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
      {D : Submodule ℂ (H → ℂ)} (T : P.I → CompanionAction.{z} M D) (test : Q.Fam → D),
      Expansions P Q T test → Supported P Q T test →
      ∀ Y, HasSum (contribution P Q T test c Y) (correction Q c Y)

end Langlands.Stabilization.StandardModel
