import Langlands.TraceFormula.Ordinary.ProjectedTrace
import Langlands.TraceFormula.Ordinary.MainTerm
import Langlands.TraceFormula.Ordinary.ProperTerm

/-! # The ordinary family indexed by the ambient and proper regular classes -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.TraceFormula.Ordinary.AtZero

open TwistedDiscrete TwistedDiscrete.ProperLevi

universe w

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {κ : Type w}
    {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G)
      (MulEquiv.refl (AdelicGroupPoints F G))}
    {C : StandardTermsGeometry D (MulEquiv.refl (AdelicGroupPoints F G)) 1 1 levi}
    (R : AtZero C) (hG : IsConnectedReductive G)
    [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

local notation "Ad" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "J" => Σ l, RegularClass (levi l)

/-- The ambient term occurs once with weight one. Every other term is indexed by
the rational Levi index and one regular normalizer class. -/
def family : TraceFamily.{0,0,w} H where
  «ι» := Option (J)
  term o := o.elim (mainTerm hG) R.properTerm
  weight o := o.elim 1 (fun i => ((levi i.1).coefficient i.2.val : ℂ))

theorem coefficient (π : UnitaryClass.{0,0} H) :
    (R.family hG).coefficient π =
      (mainTerm hG).coefficient π +
        ∑ i : J, ((levi i.1).coefficient i.2.val : ℂ) * (R.properTerm i).coefficient π := by
  change (∑ o : Option (J), o.elim (1 : ℂ) (fun i => ((levi i.1).coefficient i.2.val : ℂ)) *
    (o.elim (mainTerm hG) R.properTerm).coefficient π) = _
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, one_mul]

theorem occurs {π : UnitaryClass.{0,0} H} (h : (R.family hG).coefficient π ≠ 0) :
    π ∈ Set.range (mainTerm hG).classOf ∨
      ∃ i : J, (levi i.1).coefficient i.2.val ≠ 0 ∧ π ∈ Set.range (R.properTerm i).classOf := by
  obtain ⟨o, ho, hπ⟩ := (R.family hG).occurs h
  change Option (J) at o
  cases o with
  | none => exact Or.inl hπ
  | some i =>
    refine Or.inr ⟨i, ?_, hπ⟩
    change ((levi i.1).coefficient i.2.val : ℂ) ≠ 0 at ho
    exact fun hz => ho (by rw [hz, Complex.ofReal_zero])

theorem trace (s : Set (UnitaryClass.{0,0} H)) (dg : Measure H)
    [IsFiniteMeasureOnCompacts dg] (f : C_c(H, ℂ)) :
    (R.family hG).trace s dg f =
      (mainTerm hG).trace s dg f +
        ∑ i : J, ((levi i.1).coefficient i.2.val : ℂ) * (R.properTerm i).trace s dg f := by
  change (∑ o : Option (J), o.elim (1 : ℂ) (fun i => ((levi i.1).coefficient i.2.val : ℂ)) *
    (o.elim (mainTerm hG) R.properTerm).trace s dg f) = _
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, one_mul]

/-- Triviality on the rational central subgroup reduces to subgroup inclusions. -/
theorem trivialOn {Z : Subgroup H} (Γ : Subgroup Z)
    (hZ : ∀ z : Z, z.val.val ∈ Subgroup.center Ad)
    (hr : ∀ r : Γ, r.val.val ∈ rationalNormOneSubgroup F G)
    (hM : ∀ l, ∀ r : Γ, r.val.val.val ∈ (levi l).MF) :
    (R.family hG).TrivialOn Γ := by
  intro o r
  change Option (J) at o
  cases o with
  | none =>
    have hz : r.val.val ∈ Subgroup.center H :=
      Subgroup.mem_center_iff.mpr fun g =>
        Subtype.ext (Subgroup.mem_center_iff.mp (hZ r.val) g.val)
    exact mainTerm.central_rational hG r.val.val hz (hr r)
  | some i => exact R.central_rational i r.val.val (hZ r.val) (hM i.1 r)

end Langlands.TraceFormula.Ordinary.AtZero
