import Langlands.TraceFormula.Ordinary.ConvolutionEigenfamily
import Langlands.Stabilization.Spectral.IrreducibleCharacter
import Langlands.TraceFormula.TwistedDiscrete.CanonicalProfileFiniteness
import Langlands.TraceFormula.TwistedDiscrete.TranslateProfileEstimate
import Langlands.Global.AdelicConstantTermSplitFinitenessReduction
import Langlands.TraceFormula.CanonicalTwistedIsotypicTrace
import Langlands.TraceFormula.Ordinary.RadiusSelection
import Batteries.Tactic.OpenPrivate

/-! Finite rank of compact-finite test operators on irreducible subrepresentations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.SelectedTrace

open private trivial_spherical from Langlands.TraceFormula.Ordinary.RadiusSelection

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsMaximalCompactSubgroup F G K)

local notation "H" => AdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "hπ" => norm_canonicalL2RightAction hG
local notation "jInf" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "K∞" => K.comap jInf
local notation "I" => 𝓘(ℝ, smoothModel F d)

/-- Left compact finiteness expressed as right compact finiteness after inversion. -/
def LeftCompactFinite (K : Subgroup H) (t : CompactTest F G) : Prop :=
  IsInfiniteSubgroupFiniteFunction F G (K.comap jInf) (fun y => t.val y⁻¹)

variable {W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))}

theorem exists_selected_of_irreducible (hW : IsIrreducibleSubrepresentation π₀ W) :
    ∃ ν : CanonicalInfinitesimalCharacter F G hs,
      W ≤ canonicalSelectedSubspace F G hG hs ν ⊥ ⊥ 1 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup I (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  have hc : ∀ x : E, Continuous fun g => π₀ (jInf g) x :=
    fun x => (continuous_canonicalL2RightAction_orbit hG x).comp (ofInfinite F G).continuous
  obtain ⟨ν, hν, -⟩ := existsUnique_infinitesimalCharacter hs hG π₀ hπ hc hW
  refine ⟨ν, ?_⟩
  change W ≤ selectedSubspace I π₀ hπ jInf ν ⊥ ⊥ 1
  rw [selectedSubspace_eq]
  refine le_trans (le_sSup ?_) (Submodule.le_topologicalClosure _)
  change IsSelectedIrreducible I π₀ hπ jInf ν ⊥ ⊥ 1 W
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.2.1
  refine (isSelectedIrreducible_iff_fixed π₀ hπ jInf hc ν
    (K := ⊥) (fun k hk y => by rw [show k = 1 from hk, one_mul, mul_one]) ⊥ 1 W).mpr
    ⟨hW, ⟨x, hx, hn, ?_⟩, hν, trivial_spherical π₀ W⟩
  intro k hk
  rw [show k = 1 from hk, map_one, Module.End.one_apply]

theorem integrated_mem_translateSpace (hW : IsIrreducibleSubrepresentation π₀ W)
    (t : CompactTest F G) {x : E} (hx : x ∈ W) :
    canonicalL2IntegratedAction hG t.val t.integrable x ∈ translateSpace π₀ W t.val := by
  refine ⟨canonicalIntegratedAction_mem_of_invariant F G hG hW.1 hW.2.2.1 t.val t.integrable hx,
    ?_⟩
  exact action_relations π₀ hπ Measure.haar
    (fun y => (continuous_canonicalL2RightAction_orbit hG y).aestronglyMeasurable)
    t.val t.integrable x

include hK hs in
/-- On any irreducible summand, all outputs lie in a finite-dimensional
space of compact-finite vectors inside that same summand. -/
theorem LeftCompactFinite.finiteImage {t : CompactTest F G} (ht : LeftCompactFinite K t)
    (hW : IsIrreducibleSubrepresentation π₀ W) :
    ∃ S : Submodule ℂ E, FiniteDimensional ℂ S ∧ S ≤ W ⊓ canonicalL2FiniteSubmodule hG K ∧
      ∀ x ∈ W, canonicalL2IntegratedAction hG t.val t.integrable x ∈ S := by
  obtain ⟨ν, hν⟩ := exists_selected_of_irreducible hG hs hW
  obtain ⟨U, ho, hu⟩ := t.property.2.2
  let J : OpenSubgroup (FiniteAdelicGroupPoints F G) := ⟨U, ho⟩
  obtain ⟨P, hP, hp⟩ := exists_finiteDimensional_profile ht
  have hleft (y : H) : (fun k : K∞ => t.val ((ofInfinite F G k.val)⁻¹ * y)) ∈ P := by
    simpa only [mul_inv_rev, inv_inv] using hp y⁻¹
  let X := profileAtLevel π₀ hπ (K∞) J P
  have hx : translateSpace π₀ W t.val ≤ W ⊓ X := by
    intro x h
    refine ⟨h.1, (mem_profileAtLevel π₀ hπ (K∞) J P x).mpr ⟨?_, ?_⟩⟩
    · intro u hu'
      apply translateSpace_fixed h
      intro y
      rw [← map_inv]
      exact hu u⁻¹ (J.inv_mem hu') y
    · exact translateSpace_profile h (fun k : K∞ => ofInfinite F G k.val) P hleft
  refine ⟨W ⊓ X, ?_, ?_, fun x h => hx (integrated_mem_translateSpace hG hW t h)⟩
  · have := (canonicalSelectedProfile_finite hG hs ν ⊥ ⊥ 1 K hK J P hP).1
    exact Submodule.finiteDimensional_of_le (inf_le_inf hν (le_refl X))
  · intro x h
    have hxp := (mem_profileAtLevel π₀ hπ (K∞) J P x).mp h.2
    obtain ⟨m, a, u, -, he⟩ := exists_orbit_interpolation P
      (fun k : K∞ => π₀ (ofInfinite F G k.val) x) hxp.2
    exact ⟨h.1, (mem_canonicalL2FiniteSubmodule hG K x).mpr
      ⟨finiteDimensional_of_orbit_interpolation _ a u he, J.toSubgroup, J.isOpen, hxp.1⟩⟩

end Langlands.TraceFormula.Ordinary
