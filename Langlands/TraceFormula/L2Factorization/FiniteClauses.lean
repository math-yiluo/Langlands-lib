import Langlands.TraceFormula.L2Factorization.AdelicSetting
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceStatement
import Langlands.Global.LocalModularCharacterAdjointDeterminantStatement
import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-!
# The local factors of an irreducible summand of `L²([G])` at the finite places

For an irreducible closed invariant subspace `P` of the canonical `L²([G])` and a finite place
`p`, `FinitePlaceFactorOccurrenceStatement` gives an irreducible admissible representation of
`G(F_p)` occurring in `P` (`exists_finite_factor`), and every smooth irreducible
representation occurring in `P` is isomorphic to it (`finite_factor_isotypic`, from the
Library's `IsotypicTrace.isotypic_of_occurrence`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.L2Factorization

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]

variable (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
  (hP : Langlands.Analysis.IsIrreducibleSubrepresentation
    (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P)

include hP in
theorem summand_invariant : ∀ g, ∀ x ∈ P, Rb F G hG g x ∈ P := hP.2.2.1

include hP in
theorem summand_restrict_irreducible :
    ∀ Q : Submodule ℂ P, IsClosed (Q : Set P) →
      (∀ a, ∀ x ∈ Q, restrictAction (Rb F G hG) P (summand_invariant F G hG P hP) a x ∈ Q) →
        Q = ⊥ ∨ Q = ⊤ :=
  restrictAction_irreducible (Rb F G hG) P (summand_invariant F G hG P hP) hP.2.2.2

theorem summand_restrict_inner (a : AdelicGroupPoints F G) (x y : P) :
    inner ℂ (restrictAction (Rb F G hG) P (summand_invariant F G hG P hP) a x)
      (restrictAction (Rb F G hG) P (summand_invariant F G hG P hP) a y) = inner ℂ x y :=
  restrictAction_inner (Rb F G hG) P _ (inner_Rb F G hG) a x y

theorem summand_restrict_continuous_place (p : Langlands.Global.FinitePlace F) (x : P) :
    Continuous fun y => restrictAction (Rb F G hG) P (summand_invariant F G hG P hP)
      (ofPlace F G (.inr p) y) x :=
  continuous_induced_rng.2 (continuous_αq F G hG p (x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))

include hP in
/-- **An irreducible admissible local factor at a finite place.** -/
theorem exists_finite_factor (hA : FinitePlaceFactorOccurrenceStatement.{0, 0, 0})
    (p : Langlands.Global.FinitePlace F) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (PlaceGroupPoints F G (.inr p)) V),
      IsAdmissible ρ ∧ ρ.IsIrreducible ∧
        ∃ j : V →ₗ[ℂ] P, j ≠ 0 ∧ ∀ y x, j (ρ y x) =
          restrictAction (Rb F G hG) P (summand_invariant F G hG P hP) (ofPlace F G (.inr p) y)
            (j x) := by
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP.2.1
  exact hA F G hG p (AdelicGroupPoints F G) P
    (restrictAction (Rb F G hG) P (summand_invariant F G hG P hP)) (ofPlace F G (.inr p))
    (summand_restrict_inner F G hG P hP) (summand_restrict_continuous_place F G hG P hP p)
    (exists_split F G p) (summand_restrict_irreducible F G hG P hP)

include hP in
/-- **Isotypy at a finite place.** -/
theorem finite_factor_isotypic (p : Langlands.Global.FinitePlace F)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints F G (.inr p)) V) (hρ : IsAdmissible ρ)
    (hρirr : ρ.IsIrreducible) (j : V →ₗ[ℂ] P) (hj0 : j ≠ 0)
    (hj : ∀ y x, j (ρ y x) =
      restrictAction (Rb F G hG) P (summand_invariant F G hG P hP) (ofPlace F G (.inr p) y) (j x))
    (V' : Type) [AddCommGroup V'] [Module ℂ V']
    (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) V') (hρ' : IsSmooth ρ')
    (hρ'irr : ρ'.IsIrreducible) (j' : V' →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (hj'0 : j' ≠ 0)
    (hj'P : LinearMap.range j' ≤ P) (hj' : ∀ y x, j' (ρ' y x) = αq F G hG p y (j' x)) :
    ∃ e : V' ≃ₗ[ℂ] V, ∀ y x, e (ρ' y x) = ρ y (e x) := by
  let k : V' →ₗ[ℂ] P := j'.codRestrict P fun x => hj'P ⟨x, rfl⟩
  have hk0 : k ≠ 0 := by
    intro h
    apply hj'0
    refine LinearMap.ext fun x => ?_
    exact congrArg Subtype.val (LinearMap.congr_fun h x)
  have hk : ∀ y x, k (ρ' y x) =
      restrictAction (Rb F G hG) P (summand_invariant F G hG P hP) (ofPlace F G (.inr p) y)
        (k x) := by
    intro y x
    apply Subtype.ext
    exact hj' y x
  exact isotypic_of_occurrence (restrictAction (Rb F G hG) P (summand_invariant F G hG P hP))
    (ofPlace F G (.inr p)) ρ Measure.haar (summand_restrict_inner F G hG P hP)
    (summand_restrict_continuous_place F G hG P hP p) (exists_split F G p)
    (summand_restrict_irreducible F G hG P hP) hρ hρirr j hj hj0 ρ' hρ' hρ'irr k hk hk0

end Langlands.TraceFormula.L2Factorization
