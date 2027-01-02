import Langlands.TraceFormula.TwistedDiscrete.RaySection
import Langlands.TraceFormula.TwistedDiscrete.ArthurProjectionRay
import Langlands.Global.ArthurTruncationSelfAdjointProof

/-! # Domination of a radial extension by two ordinary truncations -/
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
local notation "ht" => height hi hK hρ
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "χ" => chamberCutoff hG hi D hK hρ ∅
local notation "κ" => Idempotence.cutoffKernel hG hi D hK hρ ∅
local notation "P" => parabolicRationalPeriodization p₀
local notation "ct" => constantTerm F i ν ∅
variable [IsAffine G.X.left]
local notation "LI" => IsLocallyBoundedInvariant R

/-- Height coordinate relative to a ray based at `Tp`, with direction `v`. -/
def rayCoordinate (α : characterLattice T) (Tp v : V T) (x : A) : ℝ :=
  (ω α (ht x) - ω α Tp) / ω α v

variable {hG hi D hK hρ} {Tp v : V T} {α : characterLattice T} {f : AdelicGroupPoints F G → ℂ}
local notation "σ" => raySection hG hi D hK hρ α Tp v f
local notation "extn" => rayExtension hG hi D hK hρ α Tp v f
local notation "Λ" => truncation hG hi D hK hρ
local notation "u" => rayCoordinate hG hi D hK hρ α Tp v
local notation "T₂" => truncationAlong Tp v 2
variable {g : ℝ → ℂ}

omit [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left] in
private theorem indicator_eq (hr : Δ = {α}) (Tp : V T) (x : A) :
    χ Tp x = if ω α Tp < ω α (ht x) then 1 else 0 := by
  classical
  have he : (∀ β ∈ Δ \ (∅ : Set (characterLattice T)), 0 < ω β (ht x - Tp)) ↔ ω α Tp < ω α (ht x) := by
    rw [Set.sdiff_empty, show (Δ : Set (characterLattice T)) = {α} from hr]
    simp only [Set.forall_mem_singleton, map_sub, sub_pos]
  rw [chamberCutoff, ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl]
  simp only [he]
  split <;> simp

omit [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left] in
private theorem cutoff_shift (hr : Δ = {α}) (hv : 0 < ω α v) (x : A) :
    χ Tp x = (if 0 < u x then 1 else 0) ∧ χ T₂ x = (if 2 < u x then 1 else 0) := by
  rw [indicator_eq hr, indicator_eq hr, rayCoordinate, truncationAlong, map_add, map_smul,
    smul_eq_mul]
  simp only [lt_div_iff₀ hv, zero_mul, add_zero, lt_sub_iff_add_lt', and_self]

include hν in
omit [IsAffine G.X.left] in
/-- A pointwise linear combination of the base and shifted truncations. The
coefficient of their difference can be chosen uniformly bounded. -/
theorem rayExtension.blend (hr : Δ = {α}) (hv : 0 < ω α v)
    (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp) (hf : LI f) (c : ℂ)
    (hg : ∀ t, 2 < t → g t = 0) {B : ℝ} (hB : ∀ t ∈ Set.Icc (0 : ℝ) 2, ‖g t‖ ≤ B) (x : A) :
    ∃ z : ℂ, ‖z‖ ≤ B ∧ extn c (fun t => g t - c) x =
      c * Λ Tp f x + z * (Λ T₂ f x - Λ Tp f x) := by
  classical
  let y (a : I) := (a.out : R).val * x
  obtain ⟨a, ha⟩ : ∃ a : I, ∀ b : I, b ≠ a → χ Tp (y b) = 0 := by
    by_cases he : ∃ a : I, χ Tp (y a) ≠ 0
    · obtain ⟨a, ha⟩ := he
      exact ⟨a, fun b hb => Classical.byContradiction fun hb' => hb (hd x b a hb' ha)⟩
    · exact ⟨Quotient.mk _ 1, fun b _ => Classical.byContradiction fun hb => he ⟨b, hb⟩⟩
  have ha' (b : I) (hb : b ≠ a) : χ T₂ (y b) = 0 := by
    have h := ha b hb
    rw [(cutoff_shift (Tp := Tp) hr hv _).1] at h
    rw [(cutoff_shift (Tp := Tp) hr hv _).2]
    split
    · next hh => rw [ite_eq_left (by linarith : 0 < u (y b))] at h; exact h
    · rfl
  have htr (T' : V T) (hh : ∀ b : I, b ≠ a → χ T' (y b) = 0) :
      Λ T' f x = f x - ct f (y a) * χ T' (y a) := by
    have heq := sub_truncation_eq_tsum hG hi hν D hK hρ hr T' f hf.2.2 x
    have hz (b : I) (hb : b ≠ a) : κ T' f ((b.out : R).val * x) = 0 :=
      mul_eq_zero_of_right _ (hh b hb)
    rw [tsum_eq_single a hz] at heq
    rw [← sub_sub_cancel (f x) (Λ T' f x), heq]
    rfl
  let r := fun t => g t - c
  have hp : P (σ r) x = (g (u (y a)) - c) * (ct f (y a) * χ Tp (y a)) :=
    tsum_eq_single a (fun b hb => mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (ha b hb)))
  change ∃ z : ℂ, ‖z‖ ≤ B ∧ c * f x + P (σ r) x = _
  rw [hp, htr _ ha, htr _ ha', (cutoff_shift (Tp := Tp) hr hv _).1,
    (cutoff_shift (Tp := Tp) hr hv _).2]
  have hb := (norm_nonneg _).trans (hB 0 ⟨le_rfl, by norm_num⟩)
  by_cases h2 : 2 < u (y a)
  · refine ⟨0, by simpa using hb, ?_⟩
    rw [ite_eq_left (by linarith : 0 < u (y a)), ite_eq_left h2, hg _ h2]
    ring
  rw [ite_eq_right h2]
  by_cases h0 : 0 < u (y a)
  · refine ⟨g (u (y a)), hB _ ⟨h0.le, le_of_not_gt h2⟩, ?_⟩
    rw [ite_eq_left h0]
    ring
  · refine ⟨0, by simpa using hb, ?_⟩
    rw [ite_eq_right h0]
    ring

include hν in
omit [IsAffine G.X.left] in
theorem rayExtension.bound (hr : Δ = {α}) (hv : 0 < ω α v)
    (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp) (hf : LI f) (c : ℂ)
    (hg : ∀ t, 2 < t → g t = 0) {B : ℝ} (hB : ∀ t ∈ Set.Icc (0 : ℝ) 2, ‖g t‖ ≤ B) (x : A) :
    ‖extn c (fun t => g t - c) x‖ ≤ ‖c‖ * ‖Λ Tp f x‖ + B * (‖Λ T₂ f x‖ + ‖Λ Tp f x‖) := by
  obtain ⟨z, hz, he⟩ := rayExtension.blend hν hr hv hd hf c hg hB x
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add le_rfl (mul_le_mul hz (norm_sub_le _ _) (norm_nonneg _) ((norm_nonneg _).trans hz))

open private truncation_locallyBounded from Langlands.Global.ArthurTruncationSelfAdjointProof

include hν in
/-- Measurability, local boundedness and rational invariance for the modified
function. -/
theorem rayExtension.locallyBounded (hr : Δ = {α}) (hv : 0 < ω α v)
    (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp) (hf : LI f) (c : ℂ)
    (hc : Continuous g) (hg : ∀ t, 2 < t → g t = 0) : LI (extn c (fun t => g t - c)) := by
  let r := fun t => g t - c
  have hα : α ∈ Δ := hr.symm ▸ Set.mem_singleton α
  have hu : Continuous u := ((Idempotence.continuous_fullWeight_height hG hi hν D hK hρ
    ⟨α, hα⟩).sub continuous_const).div_const _
  have hσ : Measurable (σ r) := ((hc.comp hu).sub continuous_const).measurable.mul
    (Idempotence.cutoffKernel_measurable hG hi hν D hK hρ ∅ Tp f hf)
  refine ⟨?_, ?_, ?_⟩
  · let : Countable R := LeftCosetSpace.countable_of_isDiscrete _ (isDiscrete_rationalSubgroup F G)
    let : Countable I := inferInstance
    exact (measurable_const.mul hf.1).add (Measurable.tsum fun a : I =>
      hσ.comp (measurable_const_mul (a.out : R).val))
  · intro C hC
    obtain ⟨M, hM⟩ := (truncation_locallyBounded hG hi hν D hK hρ Tp hf).2.1 C hC
    obtain ⟨M', hM'⟩ := (truncation_locallyBounded hG hi hν D hK hρ T₂ hf).2.1 C hC
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
    have hb := (norm_nonneg _).trans (hB 0 ⟨le_rfl, by norm_num⟩)
    refine ⟨‖c‖ * M + B * (M' + M), fun x hx => (rayExtension.bound hν hr hv hd hf c hg hB x).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (add_le_add (hM' x hx) (hM x hx)) hb)
  · intro a ha x
    have hcosets : (Γ).subgroupOf R = parabolicRationalSubgroup F p₀ := by
      apply Subgroup.comap_map_eq_self_of_injective
      exact Subtype.val_injective
    have hP : IsMinimalTailSection hG hi D hK hρ Tp (σ r) := raySection.isMinimal hν hf r
    have he := EisensteinConstantTerm.tsum_out_mul_left («P» := Γ) (g := σ r) hP.2.1 ha x
    change (∑' b : LeftCosetSpace ((Γ).subgroupOf R), σ r ((b.out : R).val * (a * x))) =
      ∑' b : LeftCosetSpace ((Γ).subgroupOf R), σ r ((b.out : R).val * x) at he
    rw [hcosets] at he
    rw [rayExtension, rayExtension, hf.2.2 a ha]
    exact congrArg (_ + ·) he

local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "res" => normOneRationalRestriction

include hν in
/-- Two square-integrable truncations suffice for the norm-one restriction
of a continuous radial modification to belong to the same space. -/
theorem rayExtension.memLp (hr : Δ = {α}) (hv : 0 < ω α v)
    (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp) (hf : LI f) (c : ℂ)
    (hc : Continuous g) (hg : ∀ t, 2 < t → g t = 0)
    (h0 : MemLp (res (Λ Tp f)) 2 m) (h2 : MemLp (res (Λ T₂ f)) 2 m) :
    MemLp (res (extn c (fun t => g t - c))) 2 m := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  have hl := rayExtension.locallyBounded hν hr hv hd hf c hc hg
  have hm : Measurable (res (extn c (fun t => g t - c))) :=
    LeftCosetSpace.measurable_out_of_invariant_complex (rationalNormOneSubgroup F G)
      (hl.1.comp continuous_subtype_val.measurable)
      (fun _ ha _ => hl.2.2 _ (mem_rationalSubgroup_of_mem_rationalNormOne ha) _)
  exact ((h0.norm.const_mul ‖c‖).add ((h2.norm.add h0.norm).const_mul B)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun x => rayExtension.bound hν hr hv hd hf c hg hB x.out.val)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
