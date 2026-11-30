import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationReductionStatement
import Langlands.TraceFormula.L2Factorization.TraceTransfer
import Langlands.TraceFormula.L2Factorization.FiniteClauses
import Langlands.TraceFormula.L2Factorization.InfiniteClauses
import Langlands.TraceFormula.L2Factorization.HeckeClauses
import Langlands.TraceFormula.L2Factorization.FactorOccurrence
import Langlands.TraceFormula.L2Factorization.FixedVector

/-!
# Restricted tensor product trace factorization with the exact Haar constant from its three local inputs: proof

This module proves `GroupSchemeL2ExactRestrictedTraceFactorizationReductionStatement`
(`groupSchemeL2ExactRestrictedTraceFactorizationReduction`): the restricted tensor product trace
factorization on an irreducible summand `P` of `L²([G])`, with `μp p (U p) = 1` outside the
exceptional set `Ebad` and with the constant of the trace formula determined by the volume
identity for `Measure.haar`, follows from the occurrence statements at the finite places
(`FinitePlaceFactorOccurrenceStatement`) and at `∞` (`InfiniteFactorOccurrenceStatement`) and
from the commutativity of the Hecke corners of an integral family at almost all places
(`Hecke.IntegralFamilyCornerCommutativityStatement`). The supporting results are in the modules
`Langlands.TraceFormula.L2Factorization.*`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.L2Factorization

section Adelic

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
variable (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
  (hP : Langlands.Analysis.IsIrreducibleSubrepresentation
    (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P)

include hP in
/-- Archimedean isotypy, for closed subspaces of `P` irreducible under `G(F_∞)`. -/
theorem isotypic_infinite_subspace
    (Winf : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [CompleteSpace Winf] (hW0 : Winf ≠ ⊥) (hWP : Winf ≤ P)
    (hWinv : ∀ g, ∀ x ∈ Winf, αinf F G hG g x ∈ Winf)
    (hWirr : ∀ Q : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)),
      Q ≤ Winf → IsClosed (Q : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) →
      (∀ g, ∀ x ∈ Q, αinf F G hG g x ∈ Q) → Q = ⊥ ∨ Q = Winf)
    (E : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace E]
    (hE : ∀ g, ∀ x ∈ E, αinf F G hG g x ∈ E) (hE0 : E ≠ ⊥) (hEP : E ≤ P)
    (hEirr : IrredUnder E (Set.range (αinf F G hG))) :
    ∃ U : E ≃ₗᵢ[ℂ] Winf, ∀ g x, U (restrictAction (αinf F G hG) E hE g x) =
      restrictAction (αinf F G hG) Winf hWinv g (U x) := by
  have hirr : ∀ Q : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)),
      Q ≤ E → IsClosed (Q : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) →
      (∀ g, ∀ x ∈ Q, αinf F G hG g x ∈ Q) → Q = ⊥ ∨ Q = E :=
    fun Q hQ hQc hQinv => hEirr Q hQ hQc (by
      rintro s ⟨g, rfl⟩ x hx
      exact hQinv g x hx)
  have hJ0 : E.subtypeL ≠ 0 := by
    intro h
    apply hE0
    rw [Submodule.eq_bot_iff]
    intro x hx
    have := congrArg (fun T : E →L[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G) =>
      T ⟨x, hx⟩) h
    simpa using this
  exact infinite_factor_isotypic F G hG P hP Winf hW0 hWP hWinv hWirr
    (restrictAction (αinf F G hG) E hE)
    (fun g x y => inner_Rb F G hG _ (x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) y)
    ⟨Submodule.nontrivial_iff_ne_bot.mpr hE0, restrictAction_irreducible (αinf F G hG) E hE hirr⟩
    E.subtypeL hJ0 (fun x => hEP x.2) (fun g x => rfl)

end Adelic

end Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula

open L2Factorization

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Restricted tensor product trace factorization with the exact Haar constant from its three
local inputs.** The constant of the trace formula is the constant `κ` of
`exists_trace_restrictedTest_box`, whose box identity gives the volume identity. -/
theorem groupSchemeL2ExactRestrictedTraceFactorizationReduction :
    GroupSchemeL2ExactRestrictedTraceFactorizationReductionStatement := by
  intro hA hB hC F _ _ G _ _ hG _ U hU hUint hii μp _ hμ μinf _ R Rloc P _ hP
  -- the finite places
  choose V hV1 hV2 ρ hρ hρirr j hj0 hj using fun p => exists_finite_factor F G hG P hP hA p
  -- the archimedean places
  obtain ⟨Winf, hWc, hW0, hWP, hWinv, hWirr⟩ := exists_infinite_factor F G hG P hP hB
  have : CompleteSpace Winf := hWc.completeSpace_coe
  let σ := restrictAction (αinf F G hG) Winf hWinv
  have hσnorm : ∀ g (x : Winf), ‖σ g x‖ = ‖x‖ := fun g x =>
    norm_Rb F G hG _ (x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))
  have hσc : ∀ x : Winf, Continuous fun g => σ g x := fun x =>
    continuous_induced_rng.2
      (continuous_αinf F G hG (x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
  have hσmeas : ∀ x : Winf, AEStronglyMeasurable (fun g => σ g x) μinf := fun x =>
    (hσc x).aestronglyMeasurable
  -- an unramified vector
  obtain ⟨E₀, x₀, hx₀P, hx₀, hx₀K, hx₀U⟩ := exists_unramified_vector F G hG P hP U hU hUint
  have hx₀fix : x₀ ∈ tailFixed F G hG U E₀ := mem_tailFixed.mpr hx₀K
  -- the exceptional places
  have hfinμ := Filter.eventually_cofinite.mp hμ
  have hfinC := Filter.eventually_cofinite.mp (hC F G hG U hU hUint hii μp)
  let Ebad := E₀ ∪ hfinμ.toFinset ∪ hfinC.toFinset
  have hgood : ∀ p ∉ Ebad, p ∉ E₀ ∧ μp p (U p) = 1 ∧
      ∀ f g : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p), f * g = g * f := by
    intro p hp
    simp only [Ebad, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
      not_not] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hline : ∀ p ∉ Ebad, Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1 :=
    fun p hp => finrank_fixedVectors_eq_one F G hG P hP p (ρ p) (hρ p) (hρirr p) (j p) (hj0 p)
      (hj p) (μp p) (U p) (hU p) (hgood p hp).2.2 x₀ hx₀P hx₀
      (fun k hk => hx₀U p (hgood p hp).1 k hk)
  -- the Hecke operators outside the exceptional places
  have hHecke : ∀ p ∉ Ebad, ∀ y₀ : PlaceGroupPoints F G (.inr p), ∃ c : ℂ,
      ∀ x ∈ P, (∀ u ∈ U p, αq F G hG p u x = x) →
        ∫ y, (Hecke.HeckeAlgebra.Corner.doubleCoset (U p) (hU p) (μp p) y₀) y •
          αq F G hG p y x ∂(μp p) = c • x := by
    intro p hp y₀
    let h := Hecke.HeckeAlgebra.Corner.doubleCoset (U p) (hU p) (μp p) y₀
    refine ⟨cornerCharacter (μp p) (hρ p).1 (U p) (hU p) (hline p hp) h, fun x hxP hx => ?_⟩
    exact summand_integral_eq_smul F G hG P hP p (ρ p) (hρ p) (hρirr p) (j p) (hj0 p) (hj p)
      (μp p) (U p) (Hecke.HeckeAlgebra.toTestFunction (μp p)
        (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra (μp p) (U p) (hU p) h)) _
      (fun v hv => integratedAction_eq_cornerCharacter_smul F G p (ρ p) (hρ p) (μp p) (U p)
        (hU p) (hline p hp) h v hv) x hxP hx
  -- the inputs of the trace induction
  have hisoinf := isotypic_infinite_subspace F G hG P hP Winf hW0 hWP hWinv hWirr
  have hisoq : ∀ q (V' : Type) [AddCommGroup V'] [Module ℂ V']
      (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr q)) V'), IsSmooth ρ' →
      ρ'.IsIrreducible →
      ∀ j' : V' →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), j' ≠ 0 →
        LinearMap.range j' ≤ P → (∀ y x, j' (ρ' y x) = αq F G hG q y (j' x)) →
        ∃ e : V' ≃ₗ[ℂ] V q, ∀ y x, e (ρ' y x) = ρ q y (e x) :=
    fun q V' _ _ ρ' hρ' hρ'irr j' hj'0 hj'P hj' => finite_factor_isotypic F G hG P hP q (ρ q)
      (hρ q) (hρirr q) (j q) (hj0 q) (hj q) V' ρ' hρ' hρ'irr j' hj'0 hj'P hj'
  have hFO : ∀ p, FactorOccurrence.{0, 0} (PlaceGroupPoints F G (.inr p)) :=
    fun p A _ E _ _ _ _ π incl h1 h2 h3 h4 => hA F G hG p A E π incl h1 h2 h3 h4
  have hocc : ∀ (p : Langlands.Global.FinitePlace F) (l : List (Langlands.Global.FinitePlace F)),
      p ∉ l → ∀ (E : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
        [CompleteSpace E], E ≠ ⊥ → E ≤ P →
      (∀ s ∈ gens (fun q => αq F G hG q) (αinf F G hG) (p :: l), ∀ x ∈ E, s x ∈ E) →
      IrredUnder E (gens (fun q => αq F G hG q) (αinf F G hG) (p :: l)) →
      ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V')
        (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) V'), IsAdmissible ρ' ∧
          ρ'.IsIrreducible ∧
        ∃ j' : V' →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), j' ≠ 0 ∧
          (∀ x, j' x ∈ E) ∧ ∀ y x, j' (ρ' y x) = αq F G hG p y (j' x) :=
    fun p l hpl E _ hE0 _ hEinv hEirr => exists_occurrence_of_factor (fun q => αq F G hG q)
      (fun q g x y => inner_Rb F G hG _ x y) (fun q x => continuous_αq F G hG q x) (αinf F G hG)
      (fun g x y => inner_Rb F G hG _ x y) (fun q y g => commute_αq_αinf F G hG q y g)
      (fun q q' h y y' => commute_αq_αq F G hG h y y') p l hpl (hFO p) E hE0 hEinv hEirr
  have hEbadμ : ∀ q ∉ Ebad, μp q (U q) = 1 := fun q hq => (hgood q hq).2.1
  refine ⟨V, hV1, hV2, ρ, hρ, Winf, inferInstance, inferInstance, inferInstance, σ, hσnorm,
    hσmeas, Ebad, hρirr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- realization at the finite places
    intro p
    refine ⟨P.subtype ∘ₗ j p, ?_, ?_, fun y x => ?_⟩
    · intro h
      apply hj0 p
      refine LinearMap.ext fun x => Subtype.ext ?_
      exact congrArg (fun T : V p →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G) =>
        T x) h
    · rintro _ ⟨x, rfl⟩
      exact (j p x).2
    · change ((j p (ρ p y x) : P) : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) = _
      rw [hj p y x]
      rfl
  · -- isotypy at the finite places
    intro p V' _ _ ρ' hρ' hρ'irr j' hj'0 hj'P hj'
    exact hisoq p V' ρ' hρ' hρ'irr j' hj'0 hj'P hj'
  · -- joint continuity at `∞`
    exact RestrictedTensor.continuous_unitaryAction σ hσnorm hσc
  · -- irreducibility at `∞`
    exact ⟨Submodule.nontrivial_iff_ne_bot.mpr hW0,
      restrictAction_irreducible (αinf F G hG) Winf hWinv hWirr⟩
  · -- realization at `∞`
    exact ⟨Winf.subtypeₗᵢ, fun x => hWP x.2, fun g x => rfl⟩
  · -- isotypy at `∞`
    intro H' _ _ _ σ' _ hσ'n hσ'irr J hJ0 hJP hJ
    exact infinite_factor_isotypic F G hG P hP Winf hW0 hWP hWinv hWirr σ'
      (fun g => (LinearMap.norm_map_iff_inner_map_map (σ' g)).1 (hσ'n g)) hσ'irr J hJ0 hJP hJ
  · -- the unramified places
    intro p hp
    have hmem : x₀ ∈ fixedVectors (Rloc p) (U p).toSubgroup := fun k =>
      hx₀U p (hgood p hp).1 k k.2
    refine ⟨⟨(smoothPartFixedVectorsEquiv (Rloc p) (U p)).symm ⟨x₀, hmem⟩, hx₀P, ?_⟩,
      hline p hp⟩
    intro h
    apply hx₀
    have := congrArg (fun z : fixedVectors (smoothPart (Rloc p)) (U p).toSubgroup =>
      ((z : smoothVectors (Rloc p)) : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) h
    exact this
  · -- the Hecke characters
    intro p hL
    refine ⟨cornerCharacter (μp p) (hρ p).1 (U p) (hU p) hL, fun h x hxP => ?_, fun h => ?_,
      fun h => ?_, fun h x => ?_⟩
    · exact cornerAction_smoothPart_eq F G hG P hP p (ρ p) (hρ p) (hρirr p) (j p) (hj0 p) (hj p)
        (μp p) (U p) (hU p) hL h x hxP
    · exact norm_cornerCharacter_le F G hG P hP p (ρ p) (hρ p) (hρirr p) (j p) (hj0 p) (hj p)
        (μp p) (U p) (hU p) hL h
    · exact cornerCharacter_star F G hG P hP p (ρ p) (hρ p) (hρirr p) (j p) (hj0 p) (hj p)
        (μp p) (U p) (hU p) hL h
    · exact cornerAction_eq_cornerCharacter_smul (μp p) (hρ p).1 (U p) (hU p) hL h x
  · -- the constant, its volume identity and the trace factorization
    obtain ⟨κ, hκ, hbox, htr⟩ := exists_trace_restrictedTest_box U hG hU hUint hii μp μinf P hP Winf
      hWinv hisoinf ρ hρ hisoq hocc Ebad hEbadμ E₀
      (fun q hq => Finset.mem_union_left _ (Finset.mem_union_left _ hq)) x₀ hx₀P hx₀ hx₀fix
      hHecke
    refine ⟨κ, hκ, hEbadμ, fun W _ _ _ => ?_, ?_⟩
    · rw [hbox W]
      ring
    intro S hS finf hfinf σf hσf fs f hf RPf hRPf
    have key := htr S hS finf hfinf fs hf hRPf
    rw [compression_integratedIsometricAction (αinf F G hG) Winf hWinv μinf
      (fun g y => norm_Rb F G hG _ y) (fun y => (continuous_αinf F G hG y).aestronglyMeasurable)
      hσnorm hσmeas finf hfinf] at key
    exact key

end Langlands.TraceFormula
