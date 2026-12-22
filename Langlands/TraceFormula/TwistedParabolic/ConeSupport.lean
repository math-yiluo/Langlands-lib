import Langlands.TraceFormula.TwistedParabolic.OrbitCones
import Langlands.Global.ArthurTruncationLocalBoundedness
import Langlands.TraceFormula.GeometricKernel.CutoffBounds

/-! # Domination of the intermediate terms in cone inversion -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.TwistedParabolic.OrbitCones

open GroupScheme GroupScheme.RealTorusSpace GroupScheme.ArthurRelative
  ProjectionProof ConeMatrices Global AdelicGroupPoints ArthurTruncation ArthurParabolicSpaces

private theorem bound_of_ker {E Idx : Type*} [AddCommGroup E] [Module ℝ E] [Finite Idx]
    (L : Idx → E →ₗ[ℝ] ℝ) (u : E →ₗ[ℝ] ℝ) (hu : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker u)
    (C : ℝ) : ∃ B : ℝ, ∀ y, (∀ i, |L i y| ≤ C) → |u y| ≤ B := by
  have h := mem_span_of_iInf_ker_le_ker hu
  clear hu
  induction h using Submodule.span_induction with
  | mem u h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨C, fun _ hy => hy i⟩
  | zero => exact ⟨0, by simp⟩
  | add a d _ _ ha hd =>
    obtain ⟨B,hB⟩ := ha
    obtain ⟨E',hE⟩ := hd
    exact ⟨B + E', fun y hy => (abs_add_le _ _).trans (add_le_add (hB y hy) (hE y hy))⟩
  | smul c a _ ha =>
    obtain ⟨B,hB⟩ := ha
    refine ⟨|c| * B, fun y hy => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB y hy) (abs_nonneg _)

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)

local notation "Δ" => simpleRelativeRoots i ν
local notation "R" => roots b.perm
local notation "S" => rootFinset hG hi b
local notation "πₐ" => levelProjection hG hi ν D
local notation "W" => orbitWeight hG hi D b.perm
local notation "fixH" => fixedHeight hG hi hν D b
local notation "B₀" => dual hG hi hν D b
local notation "Γ₀" => gamma hG hi hν D b
local notation "τ₀" => TwistedParabolic.tauHat hG hi D b.perm

include hν in
private theorem weight_bound (C : ℝ) (o : Orbit b.perm) :
    ∃ M : ℝ, ∀ y, (∀ a : Δ, |eval T a.val y| ≤ C) → |W o y| ≤ M := by
  have : Finite Δ := ((finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  refine bound_of_ker (fun a : Δ => eval T a.val) (W o) ?_ C
  intro y hy
  have h : y ∈ aSpace T Δ := by
    rw [aSpace, mem_rootAnnihilator]
    exact fun a ha => (iInf_le (fun d : Δ => LinearMap.ker (eval T d.val)) ⟨a,ha⟩) hy
  have hz := project_zero hG hi hν D b ∅ (Submodule.mem_sup_right h)
  exact congrFun (LinearMap.mem_ker.mp hz) ⟨o, by simp⟩

/-- Sum of absolute weight coordinates in the ordinary support estimate. -/
def displacementSize (J : Index b.perm) (X : V T) : ℝ :=
  ∑ a ∈ S Set.univ \ S J, |weight hG hi ν D (R Set.univ) a (fixH X)|

local notation "sizeX" => displacementSize hG hi hν D b

theorem gamma_projected_bound (J : Index b.perm) (C : ℝ) (hC : 0 ≤ C) (o : Orbit b.perm) :
    ∃ M : ℝ, ∀ H X, sizeX J X ≤ C → Γ₀ H X J Set.univ ≠ 0 →
      |W o (πₐ (R J) (fixH H))| ≤ M := by
  obtain ⟨c,hc,h⟩ := gamma_support hG hi hν D b (Set.subset_univ J)
  obtain ⟨M,hM⟩ := weight_bound hG hi hν D b (c * C) o
  refine ⟨M, fun H X hX hn => hM _ fun a => ?_⟩
  by_cases ha : a.val ∈ R J
  · rw [(mem_rootAnnihilator _ _).mp
      (levelProjection_mem_rootAnnihilator hG hi D hν (roots_subset b.perm J) (fixH H)) a.val ha,
      abs_zero]
    exact mul_nonneg hc hC
  rw [← rootValue_orbit hG hi hν D b H J a]
  exact (h _ _ hn _ ⟨Set.mem_univ _, mt (mem_roots _ _ _).mpr ha⟩).trans
    (mul_le_mul_of_nonneg_left hX hc)

theorem dual_weight_le {I J : Index b.perm} (H : V T) (hn : B₀ H I J ≠ 0)
    (o : Orbit b.perm) (ho : o ∉ I) : W o (πₐ (R J) (fixH H)) ≤ W o H := by
  have he : W o (fixH H) = W o H :=
    congrFun (project_fixedHeight hG hi hν D b H) ⟨o,by simp⟩
  rw [← he, ← sub_nonneg, ← map_sub]
  by_cases hoJ : o ∈ J
  · let := orbitFintype hG hi b
    have hIJ : I ⊆ J := by
      by_contra h
      exact hn (transition_of_not_subset _ _ h)
    have hw := (transition_ne_zero_iff 0 (weightTest hG hi hν D b H) hIJ).mp hn o ⟨hoJ,ho⟩
    by_contra! hneg
    exact hw (ite_eq_right (not_lt.mpr hneg.le)).symm
  · have hz := project_zero hG hi hν D b J (Submodule.mem_sup_left
      (sub_levelProjection_mem_span hG hi (ν := ν) D (R J) (fixH H)))
    exact (congrFun (LinearMap.mem_ker.mp hz) ⟨o,hoJ⟩).symm.le

/-- One translate of the full dual cutoff contains the support of the
intermediate term for all shifts of bounded size. -/
theorem exists_dominating_shift (I J : Index b.perm) (C : ℝ) (hC : 0 ≤ C) :
    ∃ q : V T, ∀ H X, sizeX J X ≤ C → B₀ H I J * Γ₀ H X J Set.univ ≠ 0 →
      τ₀ I (H - q) = 1 := by
  choose M hM using gamma_projected_bound hG hi hν D b J C hC
  obtain ⟨q,hq⟩ := project_surjective hG hi hν D b I (fun o => -M o.val - 1)
  refine ⟨q, fun H X hX hn => ?_⟩
  rw [TwistedParabolic.tauHat, strict, ite_eq_left]
  intro o
  rw [map_sub, hq, Pi.sub_apply, sub_pos]
  have h1 := (abs_le.mp (hM o.val H X hX (right_ne_zero_of_mul hn))).1
  exact lt_of_lt_of_le (sub_lt_self _ zero_lt_one)
    (h1.trans (dual_weight_le hG hi hν D b H (left_ne_zero_of_mul hn) o.val o.property))

variable [NumberField F]
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "ht" => height hi hK hρ

include hν in
theorem continuous_orbitWeight_height (o : Orbit b.perm) :
    Continuous (fun g : A => W o (ht g)) := by
  simp only [orbitWeight, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  apply continuous_const.mul
  refine continuous_finsetSum _ fun a ha => ?_
  have ha' := roots_subset b.perm {o} (a := a) (by
    simpa only [members, Set.Finite.mem_toFinset] using ha)
  exact Idempotence.continuous_fullWeight_height hG hi hν D hK hρ ⟨a,ha'⟩

theorem continuous_displacementSize_height (J : Index b.perm) :
    Continuous (fun g : A => sizeX J (-(ht g))) := by
  unfold displacementSize
  refine continuous_finsetSum _ fun a ha => ?_
  have ha' : a ∈ R Set.univ := by
    rw [← coe_rootFinset hG hi b]
    exact (Finset.mem_sdiff.mp ha).1
  let d : Δ := ⟨a, roots_subset _ _ ha'⟩
  have he (g : A) : weight hG hi ν D (R Set.univ) a (fixH (-(ht g))) =
      -(W (orbit b.perm d) (ht g)) := by
    rw [← weightValue_orbit hG hi hν D b _ Set.univ d ha', weightValue_top, map_neg]
  simp only [he, abs_neg]
  exact (continuous_orbitWeight_height hG hi hν D b hK hρ _).abs

theorem bounded_displacementSize (J : Index b.perm) {U : Set A} (hU : IsCompact U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g z : A, z ∈ U → sizeX J (ht g - ht (g * z)) ≤ C := by
  obtain ⟨C,hC⟩ := (hK.isCompact.mul hU).bddAbove_image
    (continuous_displacementSize_height hG hi hν D b hK hρ J).continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun g z hz => ?_⟩
  obtain ⟨k,hk,he⟩ := hK.exists_height_mul_eq_add g z
  have hadd (a d : RealCharacterDual F (Standard.parabolicScheme i ν ∅)) :
      toA0 hi.isSplitSubtorus.1 hρ (a + d) =
        toA0 hi.isSplitSubtorus.1 hρ a + toA0 hi.isSplitSubtorus.1 hρ d := by
    unfold toA0
    rw [map_add, LinearMap.add_comp, map_add]
  have ht' : ht g - ht (g * z) = -(ht (k * z)) := by
    unfold height
    rw [he, hadd, sub_add_cancel_left]
  rw [ht']
  exact (hC ⟨k * z, ⟨k,hk,z,hz,rfl⟩,rfl⟩).trans (le_max_right _ _)

/-- The summand indexed by `J` in the translation of the signed cutoff for `I`. -/
def translatedTerm (I J : Index b.perm) (t : V T) (g z : A) : ℤ :=
  B₀ (ht g - t) I J * Γ₀ (ht g - t) (ht g - ht (g * z)) J Set.univ

theorem finite_translatedTerm [LocallyOfFiniteType G.X.hom] (hcut : GeometricKernel.CutoffBoundsStatement)
    (I J : Index b.perm) (t : V T) {Ω U : Set A} (hΩ : IsCompact Ω) (hU : IsCompact U) :
    {c : Cosets b.perm I | ∃ x ∈ Ω, ∃ z ∈ U,
      translatedTerm hG hi hν D b hK hρ I J t ((c.out : rationalSubgroup F G).val * x) z ≠ 0}.Finite := by
  obtain ⟨C,hC,hb⟩ := bounded_displacementSize hG hi hν D b hK hρ J hU
  obtain ⟨q,hq⟩ := exists_dominating_shift hG hi hν D b I J C hC
  apply ((hcut F G hG T i hi ν hν D b.perm I K hK hρ (t + q)).2.2.2 Ω hΩ).subset
  rintro c ⟨x,hx,z,hz,hn⟩
  refine ⟨x,hx,?_⟩
  have h := hq _ _ (hb _ _ hz) hn
  rw [← sub_add_eq_sub_sub] at h
  beta_reduce
  rw [h, Int.cast_one]
  exact one_ne_zero

end Langlands.TraceFormula.TwistedParabolic.OrbitCones
