import Langlands.TraceFormula.Ordinary.RadiusSelection
import Langlands.TraceFormula.Ordinary.WeylFamily
import Langlands.TraceFormula.Ordinary.Normalized
import Langlands.Stabilization.Spectral.ProperRemainder
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.RealizedStandardTermsProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Torsor

/-! # The ordinary discrete family from rational parabolics -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi

universe w

variable (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Ad" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Rat" => AdelicGroupPoints.rationalSubgroup F G
local notation "idAd" => MulEquiv.refl (AdelicGroupPoints F G)

/-- Coordinates, Cartan metric, and a finite presentation by rational parabolics.
The height conditions ensure the quotient determinants use the conjugation action. -/
structure DiscreteData where
  induction : InductionData F G
  rank : ℕ
  coordinates : RealCharacterDual F G ≃L[ℝ] EuclideanSpace ℝ (Fin rank)
  frame : ArchCartanFrame F G induction.hsmooth
  Index : Type w
  [indexFinite : Fintype Index]
  parabolics : ProperFamily induction (ordinaryDatum induction.hG coordinates) Index
  height_proper : ∀ l, (parabolics.levi l).IsProper
  height_action : ∀ l, ∀ g ∈ twistedNormalizer Rat (parabolics.levi l).MF idAd,
    ∃! B, LeviHeight.IsAction (parabolics.P l) idAd g B
  weyl_finite : ∀ l, Finite (WeylGroup Rat (parabolics.levi l).MF)

namespace DiscreteData

attribute [instance] indexFinite

variable {F G} (D : DiscreteData.{w} F G)

abbrev levi (l : D.Index) : LeviDatum Ad Rat idAd := D.parabolics.levi l

abbrev Pair := Σ l, RegularClass (D.levi l)

theorem isAction (i : D.Pair) : LeviHeight.IsAction (D.parabolics.P i.1) idAd i.2.rep
    ((D.levi i.1).act i.2.rep) :=
  LeviHeight.action_spec _ (D.height_action i.1 i.2.rep i.2.val.out.property)

/-- Finiteness passes from the rational Weyl group to the regular classes. -/
instance regularFinite (l : D.Index) : Fintype (RegularClass (D.levi l)) := by
  let := D.weyl_finite l
  let hfin : Finite (RegularClass (D.levi l)) := by
    by_cases h : Nonempty (RegularClass (D.levi l))
    · let q := h.some
      exact Finite.of_injective (fun i : RegularClass (D.levi l) =>
        (torsorEquiv q.val).symm i.val) ((torsorEquiv q.val).symm.injective.comp Subtype.val_injective)
    · let : IsEmpty (RegularClass (D.levi l)) := not_nonempty_iff.mp h
      infer_instance
  exact Fintype.ofFinite _

theorem weight_pos (i : D.Pair) : 0 < (D.levi i.1).coefficient i.2.val := by
  let := D.weyl_finite i.1
  have hp : 0 < weylOrder Rat (D.levi i.1).MF := by
    rw [← nat_card_weylGroup]
    exact Nat.card_pos
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hp)) (inv_pos.mpr (abs_pos.mpr i.2.property))

/-- The ordinary specialization has no character twist or translation. -/
def geometry : StandardTermsGeometry D.induction idAd 1 1 D.levi where
  proper := D.height_proper
  M := D.parabolics.M
  P := D.parabolics.P
  Q := D.parabolics.Q
  leviImage _ := rfl
  radical _ := rfl
  transport := D.parabolics.transport
  trivial_ω _ _ _ := rfl
  rational_ω _ _ := rfl
  continuous_ω := continuous_const
  continuous_ξ := continuous_const
  trivial_ξ _ _ := rfl
  central _ _ _ := (one_mul 1).symm

/-- Simultaneously realize the inducing actions and the standard operators at zero. -/
def terms : AtZero D.geometry := AtZero.ofGeometry D.geometry realizedStandardTerms

/-- The unselected family, including the ambient group. -/
def family : TraceFamily.{0,0,w} H := D.terms.family D.induction.hG

/-- The coefficient before any restriction of the infinitesimal or central character. -/
def aDisc (π : UnitaryClass.{0,0} H) : ℂ := D.family.coefficient π

theorem aDisc_eq (π : UnitaryClass.{0,0} H) :
    D.aDisc π = (mainTerm D.induction.hG).coefficient π +
      ∑ i : D.Pair, ((D.levi i.1).coefficient i.2.val : ℂ) * (D.terms.properTerm i).coefficient π :=
  D.terms.coefficient D.induction.hG π

theorem occurs {π : UnitaryClass.{0,0} H} (h : D.aDisc π ≠ 0) :
    π ∈ Set.range (mainTerm D.induction.hG).classOf ∨
      ∃ i : D.Pair, π ∈ Set.range (D.terms.properTerm i).classOf := by
  rcases D.terms.occurs D.induction.hG h with hm | ⟨i, -, hi⟩
  · exact Or.inl hm
  · exact Or.inr ⟨i, hi⟩

/-- Restriction by the infinitesimal character of each irreducible constituent. -/
abbrev atRadius (t : ℝ) := radiusSet D.induction.hG D.frame t

variable (t : ℝ) (dg : Measure (normOneSubgroup F G)) [IsFiniteMeasureOnCompacts dg]
    (f : C_c(normOneSubgroup F G, ℂ))

/-- The unprojected trace at radius `t`. -/
def trace : ℂ := D.family.trace (D.atRadius t) dg f

theorem trace_eq : D.trace t dg f = (mainTerm D.induction.hG).trace (D.atRadius t) dg f +
    ∑ i : D.Pair, ((D.levi i.1).coefficient i.2.val : ℂ) *
      (D.terms.properTerm i).trace (D.atRadius t) dg f :=
  D.terms.trace D.induction.hG _ dg f

variable [Measure.IsMulLeftInvariant dg]

theorem expansion (he : D.family.Estimated (D.atRadius t) dg f) :
    HasSum (fun π : D.atRadius t => D.aDisc π * π.val.character dg f) (D.trace t dg f) :=
  D.family.expansion _ dg f he

end DiscreteData

end Langlands.TraceFormula.Ordinary
