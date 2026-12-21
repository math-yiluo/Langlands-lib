import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.RealizedStandardTerms
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedRealizationProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardTermsProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferProof
import Langlands.Global.AdelicNormOneConstantTermDerivative
import Langlands.Global.AdelicIntertwiningLeviRestriction

/-! # Realized proper terms with a common standard operator at zero -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

universe u

namespace InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X Y : InducingParabolic D M)

/-- Both factors of the quotient subgroup have height zero in the ambient group. -/
theorem quotientSubgroup_le_normOne :
    parabolicQuotientSubgroup F X.p X.iU X.l ≤ normOneSubgroup F G := by
  apply sup_le
  · let : Smooth X.U.X.hom := X.hUR.1.smooth
    intro x hx
    exact unipotent_adelicPoints_mem_normOne (X.iU ≫ X.p)
      X.hUR.1.connectedSpace X.hUR.1.isUnipotent ⟨x, hx⟩
  · rintro _ ⟨m, rfl⟩
    exact map_normOneSubgroup_le F M G (X.l ≫ X.p)
      ⟨rational F M m, rationalSubgroup_le_normOneSubgroup F M ⟨m, rfl⟩, rfl⟩

/-- The radical diagram identifies the adelic images by transport. -/
theorem transport_radical (τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    (t : X.Transport Y τ) :
    parabolicUnipotentImage F Y.p Y.iU =
      (parabolicUnipotentImage F X.p X.iU).map τ.toMonoidHom := by
  have comm (x : AdelicGroupPoints F X.U) :
      τ (map F X.U G (X.iU ≫ X.p) x) =
      map F Y.U G (Y.iU ≫ Y.p) (map F X.U Y.U t.radical.hom x) := by
    rw [← t.adelic, ← map_comp_eq_map_map, Category.assoc, t.mapP,
      ← Category.assoc, t.mapU, Category.assoc, map_comp_eq_map_map]
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let x := map F Y.U X.U t.radical.inv y
    have h : map F X.U Y.U t.radical.hom x = y := by
      dsimp only [x]
      rw [← map_comp_eq_map_map, Iso.inv_hom_id]
      simp only [map_apply, GroupScheme.affinePointsTarget_apply]
      exact Category.comp_id y
    exact ⟨_, ⟨x, rfl⟩, (comm x).trans (congrArg (map F Y.U G (Y.iU ≫ Y.p)) h)⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (comm x).symm⟩

end InducingParabolic

/-- Assemble all the terms, using a single source model for each Levi. -/
theorem realizedStandardTerms_of_inducedTransfer
    (hreal : InducedRealizationStatement) (htransfer : InducedTransferStatement)
    (hstandard : StandardTermsStatement.{u}) : RealizedStandardTermsStatement.{u} := by
  intro F _ _ G _ _ _ D θ ω ξ κ levi C
  have hΓ (l : κ) : (levi l).MF ⊔ (levi l).UP =
      parabolicQuotientSubgroup F (C.P l).p (C.P l).iU (C.P l).l := by
    rw [C.leviImage, C.radical, sup_comm]
    rfl
  have hc : C.Conjugate := by
    intro i
    rw [C.radical]
    exact (C.P i.1).transport_radical (C.Q i) _ (C.transport i)
  -- Choose the source before introducing a regular class, since there may be none.
  have source (l : κ) :
      Nonempty ((C.P l).RealizedAction ξ ((levi l).MF ⊔ (levi l).UP)) := by
    obtain ⟨⟨ρ, hρ⟩, model⟩ := (hreal F G (C.P l)).2
    have hξ : ∀ x ∈ (levi l).MF ⊔ (levi l).UP, ξ x = 1 := by
      rw [hΓ]
      exact fun x hx => C.trivial_ξ x ((C.P l).quotientSubgroup_le_normOne hx)
    obtain ⟨⟨R, hR⟩, _, _, hm⟩ := model hρ ξ C.continuous_ξ _ (hΓ l) hξ
    exact ⟨⟨ρ, hρ, R, hR, hm⟩⟩
  let B : C.Sources := fun l => Classical.choice (source l)
  have exchange (i : Σ l, RegularClass (levi l)) :=
    htransfer F G (C.P i.1) (C.Q i) θ i.2.rep (C.transport i) _ (hΓ i.1) ω ξ
      (C.trivial_ω i.1) C.rational_ω C.continuous_ω C.continuous_ξ C.trivial_ξ (C.central i)
  let E : C.Targets := fun i => Classical.choice (exchange i).2.1
  choose T hT using fun i => (exchange i).2.2 (B i.1) (E i)
  let ops := fun a i => T i a
  have realizes := fun a i => (hT i).1 a
  -- The projection to the return operator in `assemble` ignores the point, selection and measure.
  obtain ⟨I, hI, agrees⟩ := hstandard
    (C.data hc B E 1 (ops 1) (realizes 1) (fun _ => ∅)) 0
  refine ⟨hc, B, E, ops, realizes, I, hI, ?_⟩
  intro ν a S R i
  exact ⟨agrees i, R.twistCovariant_twistOp i⟩

/-- Realize all proper terms from the geometric and character data, with the same
standard return operator for every adelic point and spectral selection. -/
theorem realizedStandardTerms : RealizedStandardTermsStatement.{u} :=
  realizedStandardTerms_of_inducedTransfer inducedRealization inducedTransfer standardTerms

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
