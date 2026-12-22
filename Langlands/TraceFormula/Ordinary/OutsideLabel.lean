import Langlands.Representation.Hecke.LevelHeckeCornerComparisonProof
import Langlands.Representation.Hecke.UnitaryCornerCharacter
import Langlands.Stabilization.Spectral.SelectionAgreementProof
import Langlands.TraceFormula.Ordinary.HeckeSlices
import Langlands.TraceFormula.Ordinary.Places
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # Spherical labels of irreducibles with outside fixed vectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis.OperatorIdeals
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete Langlands.Hecke Langlands.Shimura Langlands.Shimura.LevelHecke
open scoped InnerProductSpace

universe u v w

section

variable {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (A : Subgroup B) [T2Space A] [MeasurableSpace A] [BorelSpace A]
    (dm : Measure A) [dm.IsHaarMeasure] (K : CompactOpenLevel A)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (σ : Representation ℂ B E)

/-- Identify the level algebra with the convolution corner using the reciprocal
volume of the level in the map on functions. -/
def cornerEquiv :
    LevelHeckeAlgebra ℂ K.subgroup ≃ₐ[ℂ] HeckeAlgebra.Corner dm K.openSubgroup K.isCompact := by
  let e := LevelCorner.linearEquiv dm K.openSubgroup K.isCompact
  have hm : ∀ a b, e (a * b) = e a * e b :=
    LevelCorner.toCorner_mul dm K.openSubgroup K.isCompact
  refine AlgEquiv.ofLinearEquiv e ?_ hm
  obtain ⟨a, ha⟩ := e.surjective 1
  calc
    e 1 = e 1 * e a := by rw [ha, mul_one]
    _ = 1 := by rw [← hm, one_mul, ha]

include dm in
theorem exists_awayCharacter
    (hu : ∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hgen : ∀ a : B, ∃ b : B, (∀ g : A, Commute b g.val) ∧ ∃ g : A, a = b * g.val)
    (hc : ∀ a b : LevelHeckeAlgebra ℂ K.subgroup, a * b = b * a)
    {P : Submodule ℂ E} (hp : Langlands.Analysis.IsIrreducibleSubrepresentation σ P)
    (hx : ∃ x ∈ P, x ≠ 0 ∧ ∀ k ∈ K.subgroup.map A.subtype, σ k x = x) :
    ∃ χ, HasAwayHeckeCharacter σ A K χ P := by
  let e := cornerEquiv A dm K
  have hcomm : ∀ a b : HeckeAlgebra.Corner dm K.openSubgroup K.isCompact,
      a * b = b * a := by
    intro a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [← map_mul, ← map_mul, hc]
  obtain ⟨x, hxp, hxn, hxK⟩ := hx
  obtain ⟨χ, -, hχ⟩ := exists_cornerCharacter_of_isIrreducibleSubrepresentation
    dm K.openSubgroup K.isCompact σ A.subtype hu hgen hcomm hp
    ⟨x, hxp, hxn, fun k => hxK _ (Subgroup.mem_map_of_mem A.subtype k.property)⟩
  refine ⟨χ.comp e.toAlgHom, ?_⟩
  intro y hy a
  let ρ := σ.comp A.subtype
  let z := toSmoothFixed K.openSubgroup ρ y.val (fun k hk => y.property ⟨k, hk⟩)
  have hz : a • z = χ (e a) • z := by
    apply Subtype.ext
    rw [LevelCorner.toCorner_action dm K.openSubgroup K.isCompact _ (isSmooth_smoothPart ρ)]
    exact congrArg Subtype.val (hχ (e a) z hy)
  have he := fixedVectorsMap_heckeAct (smoothInclusion ρ) K.subgroup K.subgroup a z
  change fixedVectorsMap (smoothInclusion ρ) K.subgroup (a • z) = a • y at he
  rw [hz, map_smul] at he
  exact he.symm

end

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left]

local notation "H" => normOneSubgroup F G

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F))

omit [LocallyOfFiniteType G.X.hom] in
theorem awaySubgroup_eq_awayPoints :
    awaySubgroup F G (Finset.univ.disjSum V) = awayPoints F G V := by
  ext x
  rw [mem_awaySubgroup, mem_awayPoints]
  constructor
  · intro h
    refine ⟨?_, fun p hp => h (.inr p) (by simpa using hp)⟩
    apply (InfiniteAdelicGroupPoints.completions F G).injective
    rw [map_one]
    funext w
    rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite]
    exact h (.inl w) (by simp)
  · rintro ⟨hi, hp⟩ (w | p) hw
    · change atInfinitePlace F G w x = 1
      rw [atInfinitePlace_eq_atPlace_infinite, hi, map_one]
    · exact hp p (by simpa using hw)

omit [LocallyOfFiniteType G.X.hom] in
theorem awayPoints_generates :
    ∀ a : AdelicGroupPoints F G, ∃ b : AdelicGroupPoints F G,
      (∀ g : awayPoints F G V, Commute b g.val) ∧ ∃ g : awayPoints F G V, a = b * g.val := by
  rw [← awaySubgroup_eq_awayPoints]
  intro a
  obtain ⟨⟨x, y⟩, rfl⟩ := (placesDecomposition F G (Finset.univ.disjSum V)).surjective a
  exact ⟨_, ofPlaces_commute F G _ x, y, rfl⟩

namespace UnitaryClass

/-- The outside subgroup fixes a nonzero vector in the inflated class model. -/
def OutsideFixed (π : UnitaryClass.{0,0} H) : Prop :=
  ∃ x ∈ π.model.P.space, x ≠ 0 ∧ ∀ k ∈ CanonicalSelectedTrace.outside (G := G) L.L V,
    π.model.inflated hG k x = x

theorem hasLabel_of_fixed {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
    (π : UnitaryClass.{0,0} H) (ν : CanonicalInfinitesimalCharacter F G hs)
    (hν : π.HasInfinitesimal hG ν) (hf : π.OutsideFixed hG L V)
    (c : AdelicGroupPoints F G → ℂ)
    (hc : HasSphericalCharacter (π.model.inflated hG)
      (CanonicalSelectedTrace.outside (G := G) L.L V) (awayPoints F G V) c π.model.P.space) :
    π.HasLabel hG L.L V (NormalizedDiscrete.Label.mk (hsmooth := hs) ν c) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hs
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  have hp : Continuous (canonicalNormOneProjection hG) :=
    (intrinsicNormOneDecomposition F G hG).symm.continuous.snd
  exact (isSelectedIrreducible_iff_fixed (π.model.inflated hG) (π.model.inflated_norm hG)
    (ofInfinite F G).toMonoidHom
    (fun x => (π.model.continuous x).comp (hp.comp (ofInfinite F G).continuous)) ν
    (K := CanonicalSelectedTrace.outside (G := G) L.L V)
    (fun _ hk y => ofInfinite_mul_eq_of_infinite_eq_one y hk.1) _ c _).mpr
    ⟨π.model.inflated_irreducible hG, hf, hν.2.2.1, hc⟩

theorem exists_heckeLabel {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
    (π : UnitaryClass.{0,0} H) (ν : CanonicalInfinitesimalCharacter F G hs)
    (hν : π.HasInfinitesimal hG ν) (hf : π.OutsideFixed hG L V)
    (hc : ∀ a b : LevelHeckeAlgebra ℂ (L.away V).subgroup, a * b = b * a) :
    ∃ χ : L.Character V, π.HasLabel hG L.L V (heckeLabel hs V (L.away V) (ν, χ)) := by
  have hclosed : IsClosed (awayPoints F G V : Set (AdelicGroupPoints F G)) := by
    rw [← awaySubgroup_eq_awayPoints]
    exact isClosed_awaySubgroup _ _ _
  let : LocallyCompactSpace (awayPoints F G V) := hclosed.locallyCompactSpace
  have hu : ∀ g x y, ⟪π.model.inflated hG g x, π.model.inflated hG g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro g x y
    let T : π.model.E →ₗᵢ[ℂ] π.model.E := ⟨π.model.inflated hG g, π.model.inflated_norm hG g⟩
    exact T.inner_map_map x y
  obtain ⟨χ, hχ⟩ := exists_awayCharacter (awayPoints F G V) Measure.haar (L.away V)
    (π.model.inflated hG) hu (awayPoints_generates V) hc (π.model.inflated_irreducible hG)
    (by rw [L.away_eq]; exact hf)
  refine ⟨χ, hasLabel_of_fixed hG L V π ν hν hf (awayHeckeValue _ (L.away V) χ) ?_⟩
  rw [← L.away_eq]
  exact (hasSphericalCharacter_iff_away _ (L.away V) _ χ _).mpr hχ

end UnitaryClass

end Langlands.TraceFormula.Ordinary
