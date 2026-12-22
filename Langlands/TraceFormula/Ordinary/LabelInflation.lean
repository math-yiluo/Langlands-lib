import Langlands.TraceFormula.Ordinary.RadiusSelection
import Langlands.TraceFormula.Ordinary.IsotypicExpansion

/-! # Isotypic parts and spectral labels under norm-one projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete

section Pullback

variable {G H E : Type*} [Group G] [Group H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Representation ℂ H E) (q : G →* H) (hq : Function.Surjective q)
  (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

include hq

theorem irreducible_pullback_iff (W : Submodule ℂ E) :
    IsIrreducibleSubrepresentation (ρ.comp q) W ↔ IsIrreducibleSubrepresentation ρ W := by
  have inv (P : Submodule ℂ E) : (∀ g, ∀ x ∈ P, (ρ.comp q) g x ∈ P) ↔
      (∀ h, ∀ x ∈ P, ρ h x ∈ P) := by
    constructor
    · intro h y
      obtain ⟨g, rfl⟩ := hq y
      exact h g
    · exact fun h g => h (q g)
  simp only [IsIrreducibleSubrepresentation, inv]

theorem isotypicPart_pullback (W : Submodule ℂ E) :
    isotypicPart (ρ.comp q) (fun g => hρ (q g)) W = isotypicPart ρ hρ W := by
  unfold isotypicPart
  apply congrArg Submodule.topologicalClosure
  apply congrArg sSup
  ext P
  have irr := (isIrreducibleInvariantSubspace_boundedAction_iff
    (ρ := ρ.comp q) (V := P) (fun g => hρ (q g))).trans
    ((irreducible_pullback_iff ρ q hq P).trans
      (isIrreducibleInvariantSubspace_boundedAction_iff hρ).symm)
  constructor
  · rintro ⟨hP, U, hU⟩
    refine ⟨irr.mp hP, U, fun h x => ?_⟩
    obtain ⟨g, rfl⟩ := hq h
    exact hU g x
  · rintro ⟨hP, U, hU⟩
    exact ⟨irr.mpr hP, U, fun g x => hU (q g) x⟩

end Pullback

namespace TraceTerm

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (T : TraceTerm.{0,0} (normOneSubgroup F G))

local notation "pr" => canonicalNormOneProjection hG

/-- The isotypic part of an inflated copy of the chosen irreducible model. -/
def inflatedPart (i : T.Part) : isotypicParts (T.ρ.comp pr) (fun g => T.isometry (pr g)) :=
  ⟨isotypicPart ((T.model i).inflated hG) ((T.model i).inflated_norm hG) (T.model i).P.space,
    (T.model i).P.space, (T.model i).inflated_irreducible hG, rfl⟩

theorem inflatedPart_val (i : T.Part) : (T.inflatedPart hG i).val = i.val :=
  (isotypicPart_pullback T.ρ pr (fun n => ⟨n.val, canonicalNormOneProjection_coe hG n⟩)
    T.isometry (T.model i).P.space).trans (T.part_model i)

theorem inflatedPart_surjective : Function.Surjective (T.inflatedPart hG) := by
  rintro ⟨_, W, hW, rfl⟩
  have hq : Function.Surjective pr := fun n => ⟨n.val, canonicalNormOneProjection_coe hG n⟩
  let i : T.Part := ⟨isotypicPart T.ρ T.isometry W, W,
    (irreducible_pullback_iff T.ρ pr hq W).mp hW, rfl⟩
  exact ⟨i, Subtype.ext ((T.inflatedPart_val hG i).trans
    (isotypicPart_pullback T.ρ pr hq T.isometry W).symm)⟩

variable (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F)) (s : Label F G hsmooth)

theorem inflatedPart_mem_iff (i : T.Part) :
    T.inflatedPart hG i ∈ s.parts L V (T.ρ.comp pr) (fun g => T.isometry (pr g)) ↔
      i ∈ T.parts {π | π.HasLabel hG L V s} :=
  (UnitaryClass.ofModel_hasLabel hG L V s (T.model i)).symm

/-- Selecting the adelic label in the inflated action gives the same closed
subspace as selecting the corresponding classes in the norm-one action. -/
theorem selectedSpan_inflated :
    selectedSpan (s.parts L V (T.ρ.comp pr) (fun g => T.isometry (pr g))) =
      selectedSpan (T.parts {π | π.HasLabel hG L V s}) := by
  unfold selectedSpan
  apply congrArg Submodule.topologicalClosure
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := T.inflatedPart_surjective hG j
    exact le_iSup_of_le ⟨i, (T.inflatedPart_mem_iff hG L V s i).mp hj⟩
      (T.inflatedPart_val hG i).le
  · refine iSup_le ?_
    rintro ⟨i, hi⟩
    exact le_iSup_of_le ⟨T.inflatedPart hG i, (T.inflatedPart_mem_iff hG L V s i).mpr hi⟩
      (T.inflatedPart_val hG i).ge

theorem selectedSpan_of_projection (ρ : Representation ℂ (AdelicGroupPoints F G) T.E)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hp : ∀ g x, T.ρ (pr g) x = ρ g x) :
    selectedSpan (s.parts L V ρ hρ) = selectedSpan (T.parts {π | π.HasLabel hG L V s}) := by
  have he : ρ = T.ρ.comp pr := by
    ext g x
    exact (hp g x).symm
  subst ρ
  exact T.selectedSpan_inflated hG L V s

end TraceTerm

end Langlands.TraceFormula.Ordinary
