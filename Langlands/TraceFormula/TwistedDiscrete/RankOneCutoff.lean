import Langlands.Global.ArthurSiegelSetsProof
import Langlands.Global.ArthurTruncationRay
import Langlands.Global.ArthurNormOneTruncationSummand

/-! # Disjointness and the pointwise product of rank-one tails -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped TensorProduct CategoryTheory.MonObj Pointwise InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G
local notation "R" => AdelicGroupPoints.rationalSubgroup F G
local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "Γ" => parabolicRationalImage p₀
local notation "I" => ParabolicRationalCosets F p₀
local notation "Δ" => simpleRelativeRoots i ν
local notation "Δf" => simpleFinset ν hG hi
local notation "ht" => height hi hK hρ
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "χ" => chamberCutoff hG hi D hK hρ ∅
local notation "Λ" => truncation hG hi D hK hρ
local notation "κ" => Idempotence.cutoffKernel hG hi D hK hρ ∅

/-- At every point at most one rational coset contributes to the minimal cutoff. -/
def HasDisjointMinimalCutoff (Tp : V T) : Prop :=
  ∀ (x : A) (a b : I), χ Tp ((a.out : R).val * x) ≠ 0 → χ Tp ((b.out : R).val * x) ≠ 0 → a = b

omit [LocallyOfFiniteType G.X.hom] [NumberField F] in
include hν in
private theorem pos_of_weight {α : characterLattice T} (hr : Δ = {α}) {Y : V T}
    (hw : 0 < ω α Y) : 0 < eval T α Y := by
  have hα : α ∈ Δ := hr.symm ▸ Set.mem_singleton α
  let v : V T := (1 : ℝ) ⊗ₜ[ℤ] ν
  have hv (β) (hβ : β ∈ Δ) : 0 < eval T β v := cocharacter_simple_pos hβ
  have hp := fullWeight_pos_of_simple_pos hG hi hν D hv hα
  by_contra! h
  let Z := ω α Y • v - ω α v • Y
  have hz (β) (hβ : β ∈ Δ) : 0 < eval T β Z := by
    have he : β = α := Set.mem_singleton_iff.mp (hr ▸ hβ)
    subst β
    dsimp only [Z]
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hp.le h).trans_lt (mul_pos hw (hv α hα)))
  have hh := fullWeight_pos_of_simple_pos hG hi hν D hz hα
  dsimp only [Z] at hh
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self] at hh
  exact lt_irrefl _ hh

include hν in
/-- In relative rank one the high region injects from the parabolic quotient
into the rational quotient, uniformly above a regularity threshold. -/
theorem exists_disjointMinimalCutoff {α : characterLattice T} (hr : Δ = {α}) :
    ∃ c : ℝ, ∀ Tp : V T, (∀ β ∈ Δ, c < eval T β Tp) → HasDisjointMinimalCutoff hG hi D hK hρ Tp := by
  classical
  have hα : α ∈ Δ := hr.symm ▸ Set.mem_singleton α
  obtain ⟨C, T₁, hC, hcov⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  obtain ⟨c, hred⟩ := iwasawaSiegelReduction F G T i ν hG hi hν K hK hρ C T₁ hC
  refine ⟨max c (eval T α T₁), fun Tp hTp => ?_⟩
  have hreg (β) (hβ : β ∈ Δ) := (le_max_left _ _).trans_lt (hTp β hβ)
  have hcut := chamberCutoff_properties hG hi hν D hK hρ (Set.empty_subset Δ) Tp
  have hpos {y : A} (hy : χ Tp y ≠ 0) : 0 < eval T α (ht y - Tp) := by
    apply pos_of_weight hG hi hν D hr
    rw [chamberCutoff, ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl] at hy
    split at hy
    · next h => exact h α ⟨hα, Set.notMem_empty _⟩
    · simp at hy
  have hzero := congrArg (fun J : Set (characterLattice T) =>
    parabolicRationalImage (Standard.parabolicHom i ν J))
    (Finset.coe_empty (α := characterLattice T))
  have hfull := congrArg (fun J : Set (characterLattice T) =>
    parabolicRationalImage (Standard.parabolicHom i ν J)) (coe_simpleFinset (ν := ν) hG hi)
  have hrep (z : A) (hz : χ Tp z ≠ 0) : ∃ r ∈ Γ, ∃ y ∈ siegelSet hi hK hρ C Δf T₁,
      r * y = z ∧ 0 < eval T α (ht y - Tp) := by
    have hmem : z ∈ (Γ : Set A) * siegelSet hi hK hρ C ∅ T₁ := by
      have he := hcov ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
      rw [hzero] at he
      rw [he]
      exact Set.mem_univ _
    obtain ⟨r, hr', y, hy, rfl⟩ := Set.mem_mul.mp hmem
    have hr'' : r ∈ rationalImage F p₀ := (ArthurTruncation.mem_parabolicRationalImage_iff _ _).mp hr'
    rw [hcut.2.2.1 r hr'' y] at hz
    have hyp := hpos hz
    refine ⟨r, hr', y, mem_siegelSet_of_mem_of_pos hG hi hν hK hρ C hC hy ?_, rfl, hyp⟩
    intro β hβ _
    have he : β = α := Set.mem_singleton_iff.mp (hr ▸ (mem_simpleFinset hG hi).mp hβ)
    subst β
    rw [map_sub] at hyp ⊢
    exact sub_pos.mpr (((le_max_right _ _).trans_lt (hTp α hα)).trans (sub_pos.mp hyp))
  intro x a b ha hb
  obtain ⟨r, hr', y, hy, hey, hpy⟩ := hrep _ ha
  obtain ⟨s, hs', z, hz, hez, _⟩ := hrep _ hb
  let δ := (b.out : R).val * (a.out : R).val⁻¹
  have hrat : Γ ≤ R := by rintro _ ⟨w, _, rfl⟩; exact w.property
  have hδ : s⁻¹ * δ * r ∈ R := (R).mul_mem ((R).mul_mem ((R).inv_mem (hrat hs'))
    ((R).mul_mem b.out.property ((R).inv_mem a.out.property))) (hrat hr')
  have he : s⁻¹ * δ * r * y = z := by
    unfold δ
    rw [mul_assoc, hey, mul_assoc, mul_assoc (b.out : R).val,
      inv_mul_cancel_left, ← hez, inv_mul_cancel_left]
  have hmem : s⁻¹ * δ * r ∈ Γ := by
    have hred' := hred Tp hreg Δf (Finset.mem_powerset_self _) ∅
      (Finset.mem_powerset.mpr (Finset.empty_subset _)) y (s⁻¹ * δ * r)
    rw [hzero, hfull] at hred'
    apply hred' (rationalSubgroup_le_parabolicRationalImage hG hi hν hδ) hy (he.symm ▸ hz)
    intro β hβ _
    have hβα : β = α := Set.mem_singleton_iff.mp (hr ▸ (mem_simpleFinset hG hi).mp hβ)
    rwa [hβα]
  have hδ' : δ ∈ Γ := ((Γ).mul_mem_cancel_left ((Γ).inv_mem hs')).mp
    (((Γ).mul_mem_cancel_right hr').mp hmem)
  rw [← Quotient.out_eq a, ← Quotient.out_eq b]
  apply Quotient.sound
  change QuotientGroup.rightRel _ _ _
  rw [QuotientGroup.rightRel_apply, mem_parabolicRationalSubgroup_iff_mem_parabolicRationalImage]
  exact hδ'

include hν in
/-- In rank one the complement of truncation is the periodization of the
minimal cutoff kernel. -/
theorem sub_truncation_eq_tsum {α : characterLattice T} (hr : Δ = {α}) (Tp : V T)
    (f : A → ℂ) (hf : ∀ g ∈ R, ∀ x, f (g * x) = f x) (x : A) :
    f x - Λ Tp f x = ∑' a : I, κ Tp f ((a.out : R).val * x) := by
  classical
  have he : Δf = {α} := by ext β; simp [hr]
  have hpow : (Δf).powerset = {∅, Δf} := by
    rw [he]
    ext S
    simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have hn : (∅ : Finset (characterLattice T)) ∉ ({Δf} : Finset (Finset (characterLattice T))) := by
    simp [he]
  have hcard : (Δf).card = 1 := by rw [he, Finset.card_singleton]
  unfold truncation
  rw [hpow, Finset.sum_insert hn, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
    hcard, Finset.card_empty, Nat.sub_zero, pow_one, Finset.coe_empty, coe_simpleFinset hG hi]
  have htop := tsum_cutoffKernel_full_eq hG hi hν D hK hρ Tp hf x
  change f x - (-1 * (∑' a : I, κ Tp f ((a.out : R).val * x)) +
    ∑' a : ParabolicRationalCosets F (Standard.parabolicHom i ν Δ),
      Idempotence.cutoffKernel hG hi D hK hρ Δ Tp f ((a.out : R).val * x)) = _
  rw [htop]
  ring

include hν in
/-- Products of tails have only the diagonal coset contribution. -/
theorem HasDisjointMinimalCutoff.tail_product {α : characterLattice T} (hr : Δ = {α})
    {Tp : V T} (h : HasDisjointMinimalCutoff hG hi D hK hρ Tp)
    (f g : A → ℂ) (hf : ∀ r ∈ R, ∀ x, f (r * x) = f x)
    (hg : ∀ r ∈ R, ∀ x, g (r * x) = g x) (x : A) :
    star (f x - Λ Tp f x) * (g x - Λ Tp g x) = ∑' a : I,
      star (κ Tp f ((a.out : R).val * x)) * κ Tp g ((a.out : R).val * x) := by
  classical
  rw [sub_truncation_eq_tsum hG hi hν D hK hρ hr Tp f hf,
    sub_truncation_eq_tsum hG hi hν D hK hρ hr Tp g hg]
  let z : I := Quotient.mk _ 1
  obtain ⟨a, ha⟩ : ∃ a : I, ∀ b : I, b ≠ a → χ Tp ((b.out : R).val * x) = 0 := by
    by_cases he : ∃ a : I, χ Tp ((a.out : R).val * x) ≠ 0
    · obtain ⟨a, ha⟩ := he
      exact ⟨a, fun b hb => Classical.byContradiction fun hb' => hb (h x b a hb' ha)⟩
    · exact ⟨z, fun b _ => Classical.byContradiction fun hb => he ⟨b, hb⟩⟩
  have hz (φ : A → ℂ) (b : I) (hb : b ≠ a) : κ Tp φ ((b.out : R).val * x) = 0 :=
    mul_eq_zero_of_right _ (ha b hb)
  rw [tsum_eq_single a (hz f), tsum_eq_single a (hz g),
    tsum_eq_single a (fun b hb => mul_eq_zero_of_right _ (hz g b hb))]

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
