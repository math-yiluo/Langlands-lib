import Langlands.TraceFormula.GeometricKernel.FlagExpansion

/-! # Uniform reduction for the incidence weight -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "P" => fun I => parabolic i ν (roots b.perm I)
local notation "w" => flagWeight hG hi D b hK hρ
local notation "H" => normOneSubgroup F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "Δ₀" => simpleFinset ν hG hi

omit [Mono i.hom.hom.left] in
/-- A single compactly supported test whose split central average detects
all split central translates of a compact set. -/
theorem exists_average_ne_zero (Ω : Set A) (hΩ : IsCompact Ω) :
    ∃ f : A → ℂ, HasCompactSupport f ∧ ∀ g : A, ∀ z ∈ Z, z * g ∈ Ω → average hG f g ≠ 0 := by
  obtain ⟨U,hU,hsub,hc⟩ := exists_isOpen_superset_and_isCompact_closure hΩ
  refine ⟨U.indicator (fun _ => 1),HasCompactSupport.of_support_subset_isCompact hc
    (fun _ ht => subset_closure (Set.mem_of_indicator_ne_zero ht)),?_⟩
  intro g z hz h
  let dz := RestrictionSplitCentre.positiveCentreHaarMeasure F G hG
  let V₀ := (fun t : Z => t.val * g) ⁻¹' U
  have hv : IsOpen V₀ := hU.preimage (continuous_subtype_val.mul_const g)
  have hpos : 0 < dz V₀ := hv.measure_pos dz ⟨⟨z,hz⟩,hsub h⟩
  obtain ⟨B,hB,hb⟩ := (centralAverageStatement hG (closure U) hc).1 {g} isCompact_singleton
  have hfin : dz V₀ < ⊤ := lt_of_le_of_lt (measure_mono
    (show V₀ ⊆ B from fun t ht => hb g rfl t (subset_closure ht))) hB.measure_lt_top
  have he : average hG (U.indicator fun _ => (1 : ℂ)) g = dz.real V₀ • (1 : ℂ) := by
    change (∫ t : Z, V₀.indicator (fun _ => (1 : ℂ)) t ∂dz) = _
    rw [integral_indicator_const _ hv.measurableSet]
  rw [he]
  exact smul_ne_zero (ENNReal.toReal_pos hpos.ne' hfin.ne).ne' one_ne_zero

omit [Mono i.hom.hom.left] [IsAffine G.X.left] in
private theorem rationalKernel_singleton (I : Index b.perm) (f : A → ℂ) (d t y : A) :
    let e := t * d * (τ t)⁻¹
    rationalKernel hG i ν (roots b.perm I) θ 1 f {e} y y =
      flagEntry b I d t * average hG f (y⁻¹ * e * τ y) := by
  intro e
  unfold rationalKernel rationalSum flagEntry
  by_cases he : e ∈ P I
  · rw [tsum_eq_single (⟨e,he⟩ : P I), Set.indicator_of_mem (Set.mem_singleton e), ite_eq_left he]
    · simp only [one_mul, MonoidHom.one_apply, Circle.coe_one]
      rfl
    · intro a ha
      apply Set.indicator_of_notMem
      intro h
      exact ha (Subtype.ext h)
  · rw [ite_eq_right he, zero_mul]
    refine (tsum_congr fun a => ?_).trans tsum_zero
    apply Set.indicator_of_notMem
    intro h
    have h' : a.val = e := h
    exact he (h' ▸ a.property)

omit [IsAffine G.X.left] in
set_option maxHeartbeats 700000 in
private theorem rationalRelativeKernel_singleton (Q : Finset (characterLattice T)) (p : V T)
    (f : A → ℂ) (d x t : A) :
    rationalRelativeKernel hG hi D b hK hρ Q p 1 f {t * d * (τ t)⁻¹} (t * x) =
      familyRelative hG hi D b hK hρ Q p (flagFamily b d x) (t * x) *
        average hG f (x⁻¹ * d * τ x) := by
  let := indices hG hi b.perm
  unfold rationalRelativeKernel familyRelative
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  have he : (t * x)⁻¹ * (t * d * (τ t)⁻¹) * τ (t * x) = x⁻¹ * d * τ x := by
    rw [map_mul]; group
  rw [rationalKernel_singleton hG b I f d t (t * x), he, flagFamily, mul_inv_cancel_right]
  simp only [mul_assoc]

/-- A compact region and finitely many rational elements suffice for
every contributing pair of argument and index at this truncation. -/
structure FlagReduction (p : V T) (Ω : Set A) where
  region : Set A
  compact : IsCompact region
  indices : Finset Γ
  reduce : ∀ x ∈ H, ∀ d ∈ Γ, w p d x ≠ 0 → ∀ z ∈ Z, z * (x⁻¹ * d * τ x) ∈ Ω →
    ∃ a : Γ, a.val⁻¹ * x ∈ region ∧ ∃ e ∈ indices, a.val⁻¹ * d * τ a.val = e.val

variable (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) (T₁ : V T)

include hν hC in
set_option maxHeartbeats 2000000 in
/-- The depth threshold is independent of the support, the rational
element, the class and the character. -/
theorem exists_flagReduction (hθ : FixesPair i ν θ) (hb : b.Transports)
    (hcov : IsSiegelCovering hG hi hK hρ C T₁)
    (hpart : IsRelativeSiegelPartition hG hi D hK hρ) :
    ∃ c : ℝ, ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ Ω : Set A, IsCompact Ω → Nonempty (FlagReduction hG hi D b hK hρ p Ω) := by
  obtain ⟨c,hexp⟩ := familyExpansion hG hi hν D b hK hρ C T₁ hC hcov hpart
  refine ⟨c, fun p hp Ω hΩ => ?_⟩
  obtain ⟨f,hf,hav⟩ := exists_average_ne_zero hG Ω hΩ
  obtain ⟨E,hE,hbound⟩ := rationalRelativeKernel_compact hG hi hν D b hK hρ C hC T₁ hθ hb p
    (tsupport f) hf
  obtain ⟨L,hL⟩ := (centralAverageStatement hG Ω hΩ).2.1 (τ) E E hE hE
  refine ⟨E,hE,L,?_⟩
  intro x hx d hd hw z hz hΩ'
  let ker := flagFamily b d x
  obtain ⟨hinv,hexpand⟩ := hexp p hp ker (flagFamily_invariant hG hi hν b hb d x)
  by_contra hmiss
  apply hw
  rw [flagWeight_eq_familyDiagonal]
  refine (hexpand x).2.trans (Finset.sum_eq_zero ?_)
  intro Q hQ
  have hroots : (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    fun _ ha => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp hQ ha)
  let S := truncatedSiegelSet hG hi D hK hρ C Q T₁ p
  let R := familyRelative hG hi D b hK hρ Q p ker
  let W := fun y => (siegelIndicator hG hi D hK hρ C Q T₁ p y : ℂ) * R y
  refine (tsum_congr fun δ => ?_).trans tsum_zero
  change W (δ.out.val * x) = 0
  by_contra hne
  have hw' : ∃ t ∈ ((parabolic i ν Q).subgroupOf Γ).map (Γ).subtype,
      t * (δ.out.val * x) ∈ S := by
    by_contra h
    apply hne
    change ((if ∃ t ∈ ((parabolic i ν Q).subgroupOf Γ).map (Γ).subtype,
      t * (δ.out.val * x) ∈ S then (1 : ℤ) else 0 : ℤ) : ℂ) * _ = _
    rw [ite_eq_right h, Int.cast_zero, zero_mul]
  obtain ⟨_,⟨t,ht,rfl⟩,hmem⟩ := hw'
  let r : Γ := t * δ.out
  have he : r.val * x = t.val * (δ.out.val * x) := mul_assoc _ _ _
  have hmem' : r.val * x ∈ S := he.symm ▸ hmem
  have hn : r.val * x ∈ H := mul_mem (rationalSubgroup_le_normOneSubgroup F G r.property) hx
  have hR : R (r.val * x) ≠ 0 := by
    have hW : W (r.val * x) ≠ 0 := by
      rw [he, show W (t.val * _) = _ from hinv Q hQ t.val ht (δ.out.val * x)]
      exact hne
    exact right_ne_zero_of_mul hW
  let e : Γ := ⟨r.val * d * (τ r.val)⁻¹,
    mul_mem (mul_mem r.property hd) (inv_mem (twist_rational θ r.property))⟩
  have hy : r.val * x ∈ E := hbound 1 f (Set.Subset.refl _) {e.val} Q hroots _ hmem' hn (by
    dsimp only [e]
    rw [rationalRelativeKernel_singleton hG hi D b hK hρ Q p f d x r.val]
    exact mul_ne_zero hR (hav _ z hz hΩ'))
  have hel : e ∈ L := by
    apply hL _ hy _ hy e ⟨z,hz⟩
    have he' : (r.val * x)⁻¹ * e.val * τ (r.val * x) = x⁻¹ * d * τ x := by
      dsimp only [e]; rw [map_mul]; group
    rwa [he']
  apply hmiss
  refine ⟨r⁻¹,?_,e,hel,?_⟩
  · simpa only [Subgroup.coe_inv,inv_inv] using hy
  · simp only [Subgroup.coe_inv,inv_inv,map_inv,e]

end Langlands.TraceFormula.GeometricKernel.Adelic
