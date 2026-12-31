import Langlands.TraceFormula.TwistedDiscrete.LowerFaceTrace
import Langlands.Stabilization.Spectral.MaximalHeightGrid

/-! # Joint scalar heights on maximal parabolics -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.GroupScheme.RealTorusSpace Langlands.Archimedean
namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Stabilization.Spectral
open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓓 : InductionData F G} {n : ℕ} {X : Fin n → smoothModel F 𝓓.d}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
open Langlands.QuotientIntegration

/-- Common scalar height modes of the full constant terms of represented
low discrete eigenrows, without imposing vanishing on subfaces. -/
def HasJointHeightModes (D : InductionData F G) (fam : StandardParabolicFamily F G)
    (Q : Langlands.Global.StandardIndex F G fam.i fam.ν)
    (X : Fin n → smoothModel F D.d) (U : OpenSubgroup Hf) : Prop :=
  let π := canonicalL2RightAction F G centralSplitTorusCharacter D.hG
  let H := normOneTangent D.hsmooth D.hG ∘ X
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    ∃ W : Submodule ℂ ((fam.relativeSimpleRoots Q → ℝ) → ℂ),
      FiniteDimensional ℂ W ∧ (Module.finrank ℂ W : ℝ) ≤ C * R ^ k ∧
      ∀ (s : ℝ) (x : E) (f : FinitePlotSmoothRationalFunctions F G),
        ‖(s : ℂ)‖ ≤ R → x ∈ discreteEigenblock D.hsmooth H π U s → RepresentsEigenrow D X U x s f →
        relativeHeightModes fam Q (fam.constantTerm Q (evaluate F G f.val)) ≤ W

variable (fam : StandardParabolicFamily F G) (Q : Langlands.Global.StandardIndex F G fam.i fam.ν)

theorem HasJointHeightModes.cuspidal (h : HasJointHeightModes 𝓓 fam Q X U) :
    HasPolynomialCorootModes 𝓓 fam Q X U := by
  obtain ⟨C, k, hC, hW⟩ := h
  refine ⟨C, k, hC, fun R hR => ?_⟩
  obtain ⟨W, hfin, hd, hw⟩ := hW R hR
  refine ⟨W, hfin, hd, ?_⟩
  rintro s _ hs ⟨x, f, hx, hf, _, rfl⟩
  exact hw s x f hs hx hf

/-- A grid of scalar spaces on the maximal parabolics above a face has
polynomial dimension, with power the sum of the individual powers. -/
theorem HasJointHeightModes.of_maximal (hgrid : MaximalHeightGridStatement)
    (hm : ∀ j : fam.relativeSimpleRoots Q,
      HasJointHeightModes 𝓓 fam (fam.omitSimpleRoot j.val) X U) :
    HasJointHeightModes 𝓓 fam Q X U := by
  unfold HasJointHeightModes at hm ⊢
  dsimp only at hm ⊢
  choose C k hC hW using hm
  refine ⟨∏ j, C j, ∑ j, k j, Finset.prod_nonneg fun j _ => hC j, fun R hR => ?_⟩
  choose W hfin hd hw using fun j => hW j R hR
  obtain ⟨V, hV, hprod, hf⟩ := hgrid fam Q W hfin
  refine ⟨V, hV, ?_, fun s x f hs hx he => hf f.val fun j => hw j s x f hs hx he⟩
  apply (Nat.cast_le.mpr hprod).trans
  rw [Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => hd j)

/-- Only maximal parabolics are needed for the joint scalar input, and
only in relative rank at least two. -/
theorem lowerFaceModes_of_maximal (hgrid : MaximalHeightGridStatement)
    (hm : 2 ≤ (simpleRelativeRoots fam.i fam.ν).ncard →
      ∀ {U : OpenSubgroup Hf}, finiteLevel U ≤ 𝓓.K → IsCompact (U : Set Hf) →
        ∀ α ∈ simpleRelativeRoots fam.i fam.ν,
          HasJointHeightModes 𝓓 fam (fam.omitSimpleRoot α) X U) : HasLowerFaceModes 𝓓 fam X := by
  intro U hle hU P hP
  apply HasJointHeightModes.cuspidal
  apply HasJointHeightModes.of_maximal _ _ hgrid
  intro j
  exact hm (by omega) hle hU j.val ((mem_simpleFinset fam.connectedReductive fam.maximalSplit).mp
    (Finset.mem_filter.mp j.property).1)

/-- Reduction of discrete trace class to the common scalar spaces on
maximal parabolics, with all analytic hypotheses explicit. -/
theorem canonicalTraceClass_of_maximal_modes
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hs : InducedFormSmoothStatement)
    (hb : BoundaryRestrictionStatement) (hc : CuspidalHeightSectionStatement)
    (hI : MaximalCutoffIntegrabilityStatement) (hir : InducingRadialStatement)
    (hr : CorootRadialStatement) (hgrid : MaximalHeightGridStatement)
    (hm : ∀ {H : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom H.X.hom] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
      {S : CommGroupScheme (Spec (CommRingCat.of F))} {j : S.toGrp ⟶ H} [Mono j.hom.hom.left]
      {ν' : cocharacterLattice S} (hj : IsMaximalSplitTorus j) (hν' : IsGenericCocharacter j ν')
      (D : InductionData F H) {m : ℕ} {Y : Fin m → smoothModel F D.d} {I : Finset (Fin m)},
      IsMaximalFaceCompact hj hν' D → IsCorootCountingFrame D Y I →
      2 ≤ (simpleRelativeRoots j ν').ncard →
      ∀ {U : OpenSubgroup (FiniteAdelicGroupPoints F H)}, finiteLevel U ≤ D.K →
        IsCompact (U : Set (FiniteAdelicGroupPoints F H)) → ∀ α ∈ simpleRelativeRoots j ν',
          let f := StandardParabolicFamily.ofMaximalSplitTorus D.hG j hj ν' hν'
          HasJointHeightModes D f (f.omitSimpleRoot α) Y U) :
    CanonicalDiscreteTraceClass hG := by
  refine canonicalTraceClass_of_lower_modes hs hb hc hI hir ?_ hG hi hν
  intro H _ _ _ S j _ ν' hH hj hν'
  obtain ⟨D, hD⟩ := exists_maximalFaceCompact hj hν' hH
  obtain ⟨m, Y, I, hY⟩ := exists_corootCountingFrame hr D
  exact ⟨D, m, Y, I, hD, hY, lowerFaceModes_of_maximal _ hgrid (hm hj hν' D hD hY)⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
