import Langlands.TraceFormula.Ordinary.OutsideSplitDiscrete
import Langlands.TraceFormula.Ordinary.OutsideSplitClass
import Langlands.Stabilization.Spectral.FixedRadiusProof
import Langlands.Stabilization.Global.HeckeLocalCharacter

/-! # Outside parameters selected by the discrete split torus spectrum -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Classical
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.HeckeFunctionalEquation
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Global Langlands.Stabilization.Spectral Langlands.GMFamily

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideEstimate OutsideSplitting

variable {K : Type} [Field K] [NumberField K] {V T : Finset (FinitePlace K)}
local notation "A" => AdelicGroupPoints K (group K)

/-- Evaluation on one coordinate before any restriction on ramification. -/
theorem onAdeles_single (χ : HeckeCharacter K) (v : FinitePlace K) (x : Points v) :
    onAdeles χ (atOnePlace K (group K) v x) = (χ.finiteComponent v (coordinate v x) : ℂ) := by
  let g := atOnePlace K (group K) v x
  let a := adelicCoordinate K g
  let S := insert v (multiplicativeIntegralControl χ ∪ nonunitPlaces a)
  have hinf : (ideleProductEquiv K a).1 = 1 :=
    (infinite_one K g).mp (onePlace_mem (V := ∅) (Finset.notMem_empty v) x).1
  change (χ.onIdeles a : ℂ) = _
  rw [multiplicative_product_atInfinity χ a S
      (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      (Finset.subset_union_right.trans (Finset.subset_insert _ _)),
    hinf, map_one, one_mul, Units.coe_prod, Finset.prod_eq_single_of_mem v (Finset.mem_insert_self _ _)]
  · have he : atPlace K (group K) (.inr v) g = x := by
      unfold g atOnePlace
      rw [atPlace_finiteSetInsertion_of_mem K (group K) _ _ (by simp)]
      simp
    unfold a
    rw [← finite_coord, he]
  · intro w _ hw
    have he : atPlace K (group K) (.inr w) g = 1 :=
      atPlace_finiteSetInsertion_of_not_mem K (group K) _ _ (j := .inr w) (by simp [hw])
    unfold a
    rw [← finite_coord, he, map_one, map_one, Units.val_one]

private theorem adelic_transversal (H : Subgroup A) (g : A) :
    IsDoubleCosetTransversal H g {g} := by
  refine ⟨fun x hx => ⟨1, H.one_mem, 1, H.one_mem, by simpa using hx⟩, ?_⟩
  intro k hk l hl
  refine ⟨g, ⟨Finset.mem_singleton_self _, ?_⟩, fun x hx => Finset.mem_singleton.mp hx.1⟩
  have e : k * g = g * k := (adelicCoordinate K).injective (by rw [map_mul, map_mul, mul_comm])
  rw [e, mul_assoc, inv_mul_cancel_left]
  exact H.mul_mem hk hl

variable {d : ℕ} {hs : SmoothOfRelativeDimension d (group K).X.hom}
  {ν : CanonicalInfinitesimalCharacter K (group K) hs}
  {c : (levels K).Character V}
  (π : UnitaryClass.{0,0} (normOneSubgroup K (group K)))
  (hπ : π ∈ Set.range (mainTerm (reductive K)).classOf)
  (hl : π.HasLabel (reductive K) (levels K).L V
    (heckeLabel hs V ((levels K).away V) (ν, c)))

include hl in
theorem discreteCharacter_ramified : ramified (discreteCharacter π hπ) ⊆ V := by
  intro v hv
  by_contra hn
  rw [ramified, Set.Finite.mem_toFinset] at hv
  apply hv
  intro a ha
  obtain ⟨x, rfl⟩ := (coordinate v).surjective a
  obtain ⟨y, hy, hne, hf, -⟩ := hl.2.1
  have hk : atOnePlace K (group K) v x ∈
      CanonicalSelectedTrace.outside (G := group K) (levels K).L V := by
    rw [atOnePlace_eq_ofPlace]
    exact (spectrum K).ofPlace_mem_outside hn (k := x) ha
  apply Units.ext
  rw [Units.val_one, ← onAdeles_single]
  apply smul_left_injective ℂ hne
  dsimp only
  rw [one_smul]
  exact (discreteCharacter_action π hπ _ ⟨y, hy⟩).symm.trans (hf _ hk)

include hl in
theorem discreteCharacter_selected (h : ramified (discreteCharacter π hπ) ⊆ V) :
    c = awayCharacter (discreteCharacter π hπ) h := by
  apply awayHeckeValue_injective (awayPoints K (group K) V) ((levels K).away V)
  funext g
  by_cases hg : g ∈ awayPoints K (group K) V
  · obtain ⟨x, hx, hn, hf, -⟩ := hl.2.1
    have he := hl.2.2.2 g hg _ (adelic_transversal _ g) x hx hf
    rw [Finset.sum_singleton] at he
    apply smul_left_injective ℂ hn
    refine he.symm.trans ?_
    rw [show awayHeckeValue _ _ (awayCharacter (discreteCharacter π hπ) h) g =
        onAdeles (discreteCharacter π hπ) g by
      unfold awayHeckeValue
      rw [dite_eq_left hg]
      exact awayCharacter_eval _ _ ⟨g, hg⟩]
    exact discreteCharacter_action π hπ g ⟨x, hx⟩
  · simp only [awayHeckeValue, dite_eq_right hg]

/-- The Frobenius classes of a discrete torus summand at the selected level. -/
def discreteFamily : (spectrum K).Family V :=
  family (discreteCharacter π hπ) V (discreteCharacter_ramified π hπ hl)

theorem discreteFamily_iff (q : (spectrum K).Family V) :
    AdelicLevels.Realizes c q ↔ q = discreteFamily π hπ hl := by
  unfold discreteFamily
  exact (congrArg (fun z => AdelicLevels.Realizes z q)
    (discreteCharacter_selected π hπ hl (discreteCharacter_ramified π hπ hl))).to_iff.trans
      (realizes_iff _ _ q)

theorem discreteFamily_restrict (i : V ⊆ T) :
    (discreteFamily π hπ hl).restrict i =
      family (discreteCharacter π hπ) T ((discreteCharacter_ramified π hπ hl).trans i) := rfl

include hπ hl in
theorem selected_restrict {q : (spectrum K).Family V} (hq : AdelicLevels.Realizes c q)
    (i : V ⊆ T) {b : (levels K).Character T}
    (hb : π.HasLabel (reductive K) (levels K).L T (heckeLabel hs T ((levels K).away T) (ν, b)))
    {r : (spectrum K).Family T} (hr : AdelicLevels.Realizes b r) : q.restrict i = r := by
  rw [(discreteFamily_iff π hπ hl q).mp hq, (discreteFamily_iff π hπ hb r).mp hr]
  rfl

/-- Translate the classes by the real unitary twist coordinate. -/
def axisTranslate (q : (spectrum K).Family V) (x : ℝ) : (spectrum K).Family V :=
  Satake.translated (axisTwist q) (innerSL ℝ (⟨x, Submodule.mem_top⟩ : axis))
    (axisTwist_unitary _ _)

theorem axisTranslate_discrete (x : ℝ) :
    axisTranslate (discreteFamily π hπ hl) x =
      twistedFamily (discreteCharacter π hπ) (discreteCharacter_ramified π hπ hl) x := by
  have he : innerSL ℝ (⟨x, Submodule.mem_top⟩ : axis) axisWeight = x := by
    change inner ℝ x axisWeight.val = x
    simp [axisWeight_val]
  rw [axisTranslate, discreteFamily, axisTranslated_eq, he]

variable {L : Submodule ℝ ℝ}

include hl hπ in
theorem selected_estimate {q : (spectrum K).Family V} (hq : AdelicLevels.Realizes c q)
    (hL : L ∈ leviSpaces roots axis) :
    AnalyticEstimate (fun x : ↥(axis ⊓ Lᗮ) => axisOutside (axisTranslate q x.val) L) := by
  simp only [(discreteFamily_iff π hπ hl q).mp hq, axisTranslate_discrete]
  exact axisOutside_estimate _ _ (discreteCharacter_unitary π hπ) hL

include hl hπ in
theorem selected_split {q : (spectrum K).Family V} (hq : AdelicLevels.Realizes c q)
    (hL : L ∈ leviSpaces roots axis) (i : V ⊆ T) (x : ℝ) :
    axisOutside (axisTranslate q x) L = convolution (subsystem roots L) axis
      (axisOutside (axisTranslate (q.restrict i) x))
      (axisFinite (axisTranslate q x) (show Disjoint (T \ V) V from
        Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2)) := by
  rw [(discreteFamily_iff π hπ hl q).mp hq, axisTranslate_discrete, discreteFamily_restrict]
  have he : innerSL ℝ (⟨x, Submodule.mem_top⟩ : axis) axisWeight = x := by
    change inner ℝ x axisWeight.val = x
    simp [axisWeight_val]
  rw [axisTranslate, axisTranslated_eq, he]
  exact axisOutside_split _ _ (discreteCharacter_unitary π hπ) hL i x

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
