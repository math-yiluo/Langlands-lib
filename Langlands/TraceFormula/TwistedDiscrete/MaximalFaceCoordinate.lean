import Langlands.TraceFormula.TwistedDiscrete.OneSidedParabolicUnfolding
import Langlands.TraceFormula.TwistedDiscrete.RankOneSplitIntegral
import Langlands.Global.AdelicNestedSplitHaarCoordinates

/-! # Real cutoff coordinates for every maximal standard parabolic -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G

variable (S : ↥(maximalCutoffFaces ν hG hi))
open scoped Classical
local notation "Δf" => simpleFinset ν hG hi
local notation "Δ" => simpleRelativeRoots i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "ht" => height hi hK hρ
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "χ" => chamberCutoff hG hi D hK hρ (S.val : Set (characterLattice T))

/-- View the root set of a maximal cutoff face as a standard parabolic index. -/
def maximalFaceIndex : StandardIndex F G i ν :=
  ⟨S.val, fun _ ha => (mem_simpleFinset hG hi).mp
    ((Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp S.property).1)) ha)⟩

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem exists_omitted_root : ∃ α, Δf \ S.val = {α} := by
  have h := Finset.mem_filter.mp S.property
  exact Finset.card_eq_one.mp ((Finset.card_sdiff_of_subset
    (Finset.mem_powerset.mp (Finset.mem_of_mem_erase h.1))).trans h.2)

/-- The unique omitted simple root. -/
def maximalFaceRoot : characterLattice T := (exists_omitted_root hG hi S).choose

local notation "α₀" => maximalFaceRoot hG hi S
local notation "J" => maximalFaceIndex hG hi S
set_option quotPrecheck false in
local notation "B" => (𝓕).relativeSimpleRoots J
set_option quotPrecheck false in
local notation "M" => (𝓕).M J
local notation "Y" => normOneSubgroup F M × K
set_option quotPrecheck false in
local notation "mG" => map F M G ((𝓕).l J ≫ (𝓕).p J)
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv J
local notation "hK₀" => isIwasawaCompact_familyBot hG hi hν hK

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Set-theoretic description of the single cutoff inequality. -/
theorem mem_maximalFace_complement {α : characterLattice T} :
    α ∈ Δ \ (S.val : Set (characterLattice T)) ↔ α = α₀ := by
  have he : Δf \ S.val = {α₀} := (exists_omitted_root hG hi S).choose_spec
  rw [← Finset.mem_singleton, ← he, Finset.mem_sdiff, mem_simpleFinset]
  rfl

omit [NumberField F] in
/-- The coroot chart is indexed by the omitted root. -/
theorem relativeSimpleRoots_maximalFace : B = {α₀} := by
  ext α
  rw [Finset.mem_singleton, ← mem_maximalFace_complement hG hi S]
  simp only [StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter, mem_simpleFinset]
  exact Iff.rfl

/-- A maximal parabolic has a single relative coroot coordinate. -/
abbrev maximalFaceUnique : Unique (↥B) where
  default := ⟨α₀, (relativeSimpleRoots_maximalFace hG hi hν S).symm ▸ Finset.mem_singleton_self _⟩
  uniq b := Subtype.ext (Finset.mem_singleton.mp ((relativeSimpleRoots_maximalFace hG hi hν S) ▸ b.property))

/-- The boundary point with normal coordinate `t` and norm-one Levi and compact coordinates `y`. -/
def maximalBoundaryPoint (t : ℝ) (y : Y) : A :=
  (𝓕).relativeSplitAdelicPoint J (fun _ => t) * (mG y.1.val * y.2.val)

local notation "z" => maximalBoundaryPoint hG hi hν S (K := K)

/-- The omitted fundamental weight reads the real coordinate. -/
theorem weight_maximalBoundaryPoint (t : ℝ) (y : Y) : ω α₀ (ht (z t y)) = t := by
  have hα := ((mem_maximalFace_complement hG hi S).mpr rfl).1
  let a : B := ⟨α₀, (relativeSimpleRoots_maximalFace hG hi hν S).symm ▸ Finset.mem_singleton_self _⟩
  let b := (eB).symm (fun _ => t)
  have hh : ht (z t y) = @HAdd.hAdd (V T) (V T) (V T) _
      ((𝓕).relativeSplitVector J (fun _ => t)) (ht (mG y.1.val)) := by
    have h := (𝓕).minimalHeight_chart J hK₀ 1 b y.1.val y.2.property
    rw [OneMemClass.coe_one, one_mul, mul_assoc, show eB b = (fun _ => t) from
      (eB).apply_symm_apply _] at h
    exact h
  have hv := (𝓕).relativeSplitVector_weight J (fun _ => t) a
  have hm := (𝓕).weightCoordinate_eq_zero_of_mem_corootSubspace J
    ((𝓕).minimalHeight_normOneLevi_mem J hK₀ y.1) a
  rw [(𝓕).weightCoordinate_eq_weight] at hv hm
  rw [hh, map_add, ArthurRelative.weight_eq_of_reflectionData hG hi hν D (𝓕).coroots
    Set.Subset.rfl hα]
  exact (congrArg₂ (· + ·) hv hm).trans (add_zero t)

/-- The dual chamber cutoff for a maximal parabolic is a strict half-line. -/
theorem cutoff_maximalBoundaryPoint (Tp : V T) (t : ℝ) (y : Y) :
    χ Tp (z t y) = if ω α₀ Tp < t then 1 else 0 := by
  have he : (∀ β ∈ Δ \ (S.val : Set (characterLattice T)), 0 < ω β (ht (z t y) - Tp)) ↔
      ω α₀ Tp < t := by
    constructor
    · intro h
      have hp := h α₀ ((mem_maximalFace_complement hG hi S).mpr rfl)
      rwa [map_sub, weight_maximalBoundaryPoint hG hi hν D hK hρ S, sub_pos] at hp
    · intro h β hβ
      rwa [(mem_maximalFace_complement hG hi S).mp hβ, map_sub,
        weight_maximalBoundaryPoint hG hi hν D hK hρ S, sub_pos]
  rw [chamberCutoff, ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl]
  simp only [he, apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero, Int.cast_one]

omit [NumberField F] in
/-- The single real coordinate carries ordinary Lebesgue measure, with no additional scale. -/
theorem maximalFace_integral (f : (B → ℝ) → ℂ) :
    (∫ x, f x) = ∫ t : ℝ, f (fun _ => t) := by
  let ft : Fintype (↥B) := inferInstance
  let : Unique (↥B) := maximalFaceUnique hG hi hν S
  have h := ((volume_preserving_funUnique (↥B) ℝ).symm.integral_comp' f).symm
  rw [show (Unique.fintype : Fintype (↥B)) = ft from Subsingleton.elim _ _] at h
  exact h

omit [NumberField F] in
/-- Integrability in coroot coordinates gives integrability in the real coordinate. -/
theorem maximalFace_integrable {f : (B → ℝ) → ℂ} (hf : Integrable f) :
    Integrable (fun t : ℝ => f (fun _ => t)) := by
  let ft : Fintype (↥B) := inferInstance
  let : Unique (↥B) := maximalFaceUnique hG hi hν S
  have h := (volume_preserving_funUnique (↥B) ℝ).symm
  rw [show (Unique.fintype : Fintype (↥B)) = ft from Subsingleton.elim _ _] at h
  exact h.integrable_comp_of_integrable hf

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
