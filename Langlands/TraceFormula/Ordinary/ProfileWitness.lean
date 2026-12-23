import Langlands.TraceFormula.Ordinary.MainProfiles

/-! # Detecting compact profiles on irreducible copies -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {ν ν' : CanonicalInfinitesimalCharacter F G hs} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ρ : Representation ℂ (AdelicGroupPoints F G) E}
  {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖}

/-- The irreducible copies for an infinitesimal character with trivial
auxiliary subgroups. -/
def infinitesimalCopies (ν : CanonicalInfinitesimalCharacter F G hs)
    (ρ : Representation ℂ (AdelicGroupPoints F G) E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) :
    Set (Submodule ℂ E) :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hs
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hs
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  selectedIrreducibles 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) ρ hρ
    (ofInfinite F G).toMonoidHom ν ⊥ ⊥ 1

variable [CompleteSpace E]

local notation "I∞" => 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)

omit [LocallyOfFiniteType G.X.hom] in
theorem infinitesimalCopies_orthogonal {U W : Submodule ℂ E}
    (hU : U ∈ infinitesimalCopies ν ρ hρ) (hW : W ∈ infinitesimalCopies ν' ρ hρ)
    (hne : ν ≠ ν') : U ⟂ W := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hs
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hs
  let : LieGroup I∞ (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  have hu : IsIrreducibleSubrepresentation ρ U := hU.1
  have hw : IsIrreducibleSubrepresentation ρ W := hW.1
  refine (((isotypicDecomposition ρ hρ).2.1 _ _ hu hw).2 ?_).mono
    (le_isotypicPart hρ hu) (le_isotypicPart hρ hw)
  intro heq
  have hp : (⟨isotypicPart ρ hρ U, U, hu, rfl⟩ : isotypicParts ρ hρ) ∈
      infinitesimalParts ν' ρ hρ := ⟨W, hW, heq.symm⟩
  unfold infinitesimalParts at hp
  have hU' := (isotypicPart_mem_selectedParts_iff hu).mp hp
  obtain ⟨-, ⟨x, hx, hn, -, hsx⟩, hz, -⟩ := hU
  exact hne (AlgHom.ext fun z => smul_left_injective ℂ hn
    ((hz z ⟨x, hsx⟩ hx).symm.trans (hU'.2.2.1 z ⟨x, hsx⟩ hx)))

omit [LocallyOfFiniteType G.X.hom] in
theorem exists_infinitesimalCopy {K : Subgroup (InfiniteAdelicGroupPoints F G)}
    {J : OpenSubgroup (FiniteAdelicGroupPoints F G)} {B : Submodule ℂ (K → ℂ)}
    (hn : selectedSpan (infinitesimalParts ν ρ hρ) ⊓ profileAtLevel ρ hρ K J B ≠ ⊥) :
    ∃ V ∈ infinitesimalCopies ν ρ hρ, ∃ w ∈ V, w ≠ 0 ∧ w ∈ profileAtLevel ρ hρ K J B := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hs
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hs
  let : LieGroup I∞ (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  by_contra! ha
  let S := infinitesimalCopies ν ρ hρ
  let P := profileAtLevel ρ hρ K J B
  have hzero : ∀ V ∈ S, V ⊓ P ≤ ⊥ := by
    intro V hV w hw
    change w = 0
    exact Classical.byContradiction fun h => ha V hV w hw.1 h hw.2
  have h := inf_closure_sSup_of_finite S (fun _ hV => hV.1.1) P ⊥ hzero
    (fun V hV _ => starProjection_mem_profileAtLevel ρ hρ K J B V hV.1.2.2.1)
  apply hn
  change selectedSubspace I∞ ρ hρ (ofInfinite F G).toMonoidHom ν ⊥ ⊥ 1 ⊓ P = ⊥
  rw [selectedSubspace_eq]
  exact h.trans (bot_unique (iSup_le fun i => hzero i.val i.property))

variable (hG : IsConnectedReductive G)
    (T : TraceTerm.{0,0} (normOneSubgroup F G)) (D : TestCompacts F G) (b : D.ordinary.Bound)
    {C : ArchCartanFrame F G hs} {t : ℝ}

theorem TraceTerm.exists_profileWitness (ρ : Representation ℂ (AdelicGroupPoints F G) T.E)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hp : ∀ g x, T.ρ (canonicalNormOneProjection hG g) x = ρ g x)
    (hν : ν ∈ T.profileCharacters hG D b C t) :
    ∃ V ∈ infinitesimalCopies ν ρ hρ, ∃ w ∈ V, w ≠ 0 ∧ w ∈ profileAtLevel ρ hρ D.K b.level b.coeff := by
  obtain ⟨-, i, hi, hn⟩ := hν
  apply exists_infinitesimalCopy
  intro heq
  apply hn
  apply bot_unique
  refine le_trans ?_ ((T.profileSpace_le_adelic hG ν ρ hρ hp D b).trans heq.le)
  refine inf_le_inf_right _ ?_
  exact (le_iSup (fun j : T.parts {π | π.HasInfinitesimal hG ν} => j.val.val)
    ⟨i, hi⟩).trans (Submodule.le_topologicalClosure _)

end Langlands.TraceFormula.Ordinary
