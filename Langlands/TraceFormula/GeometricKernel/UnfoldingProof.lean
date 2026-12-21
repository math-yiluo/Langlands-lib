import Langlands.TraceFormula.GeometricKernel.Unfolding
import Langlands.Endoscopy.Truncation.KernelFinitenessProof
import Langlands.Global.AdelicConstantTermAverage
import Langlands.Global.AdelicNestedRadicalHaar
import Langlands.Global.EisensteinConstantTerm.Reduction

/-! # Unfolding the parabolic kernel along the adelic radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open Global GroupScheme Endoscopy.Truncation QuotientIntegration

namespace RadicalUnfolding

section Support

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {P M N : Subgroup A} {Λ : Subgroup N} {θ : A ≃ₜ* A} {f : A → ℂ}

omit [IsTopologicalGroup A] in
/-- Use the action at the identity to put the twist into the rational parametrization. -/
private theorem twisted_parametrization (e : M × Λ ≃ P)
    (he : ∀ m r, (e (m, r)).val = m.val * r.val.val)
    (a : M → N ≃ₜ* N) (ha : ∀ m n, (a m n).val = m.val * θ n.val * m.val⁻¹)
    (hΛ : ∀ m n, n ∈ Λ ↔ a m n ∈ Λ) :
    ∃ d : M × Λ ≃ P, ∀ m r, (d (m, r)).val = m.val * θ r.val.val := by
  let t : Λ ≃ Λ := (a 1).toMulEquiv.toEquiv.subtypeEquiv (hΛ 1)
  refine ⟨((Equiv.refl M).prodCongr t).trans e, fun m r => ?_⟩
  change (e (m, t r)).val = _
  rw [he]
  change m.val * (a 1 r.val).val = _
  simp [ha]

variable (d : M × Λ ≃ P) (hd : ∀ m r, (d (m, r)).val = m.val * θ r.val.val)
  (a : M → N ≃ₜ* N) (ha : ∀ m n, (a m n).val = m.val * θ n.val * m.val⁻¹)
  (hfin : ∀ C D : Set A, IsCompact C → IsCompact D →
    {p : P | ∃ x ∈ C, ∃ y ∈ D, f (x⁻¹ * p.val * θ y) ≠ 0}.Finite)

omit [IsTopologicalGroup A] in
include hd ha in
private theorem argument_eq (x y : A) (m : M) (r : Λ) (b : N) :
    x⁻¹ * ((a m (r.val * b))⁻¹ : N).val⁻¹ * m.val * θ y =
      x⁻¹ * (d (m, r)).val * θ (b.val * y) := by
  rw [Subgroup.coe_inv, inv_inv, ha, hd, Subgroup.coe_mul, map_mul, map_mul]
  group

include hfin in
private theorem finite_pairs {C D : Set A} {K : Set N}
    (hC : IsCompact C) (hD : IsCompact D) (hK : IsCompact K) :
    {i : M × Λ | ∃ x ∈ C, ∃ y ∈ D, ∃ b ∈ K,
      f (x⁻¹ * (d i).val * θ (b.val * y)) ≠ 0}.Finite := by
  let u : N × A → A := fun z => z.1.val * z.2
  have hu : Continuous u := (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  refine ((hfin C _ hC ((hK.prod hD).image hu)).preimage d.injective.injOn).subset ?_
  rintro i ⟨x, hx, y, hy, b, hb, hne⟩
  exact ⟨x, hx, u (b, y), ⟨(b, y), ⟨hb, hy⟩, rfl⟩, hne⟩

include hd ha hfin in
private theorem support_bound [LocallyCompactSpace N] [CompactSpace (LeftCosetSpace Λ)]
    (C D : Set A) (hC : IsCompact C) (hD : IsCompact D) :
    ∃ (S : Finset M) (B : Set N), IsCompact B ∧
      ∀ x ∈ C, ∀ y ∈ D, ∀ (m : M) (n : N),
        f (x⁻¹ * n.val⁻¹ * m.val * θ y) ≠ 0 → m ∈ S ∧ n ∈ B := by
  classical
  obtain ⟨K, hK, hcover⟩ := EisensteinConstantTerm.exists_isCompact_mul_mem Λ
  have hT := finite_pairs d hfin hC hD hK
  let v : M × Λ → N → N := fun i b => (a i.1 (i.2.val * b))⁻¹
  refine ⟨hT.toFinset.image Prod.fst, ⋃ i ∈ hT.toFinset, v i '' K,
    hT.toFinset.isCompact_biUnion (fun i _ => hK.image
      (((a i.1).continuous.comp (continuous_const.mul continuous_id)).inv)), ?_⟩
  intro x hx y hy m n hne
  obtain ⟨r, hr, b, hb, he⟩ := hcover ((a m).symm n⁻¹)
  let i : M × Λ := (m, ⟨r, hr⟩)
  have hn : v i b = n := by
    change (a m (r * b))⁻¹ = n
    rw [← he, ContinuousMulEquiv.apply_symm_apply, inv_inv]
  have hi : i ∈ hT.toFinset := by
    refine hT.mem_toFinset.mpr ⟨x, hx, y, hy, b, hb, ?_⟩
    rw [← argument_eq d hd a ha x y m ⟨r, hr⟩ b]
    change f (x⁻¹ * (v i b).val⁻¹ * m.val * θ y) ≠ 0
    rwa [hn]
  exact ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, mem_biUnion hi ⟨b, hb, hn⟩⟩

include hd ha hfin in
private theorem rational_hasSum (ω : A →* Circle) (x y : A) (b : N) :
    HasSum (fun i : M × Λ => (ω y : ℂ) *
      f (x⁻¹ * ((a i.1 (i.2.val * b))⁻¹ : N).val⁻¹ * i.1.val * θ y))
      (rationalSum P θ.toMulEquiv ω f univ x y b.val) := by
  let u (p : P) := (ω y : ℂ) * f (x⁻¹ * p.val * θ (b.val * y))
  have hsum : Summable (fun i => u (d i)) := by
    apply summable_of_hasFiniteSupport
    refine (finite_pairs d hfin (isCompact_singleton (x := x))
      (isCompact_singleton (x := y)) (isCompact_singleton (x := b))).subset ?_
    intro i hi
    exact ⟨x, rfl, y, rfl, b, rfl, right_ne_zero_of_mul hi⟩
  have heq : rationalSum P θ.toMulEquiv ω f univ x y b.val = ∑' i, u (d i) := by
    rw [d.tsum_eq u]
    simp only [rationalSum, indicator_univ]
    rfl
  rw [heq]
  simp only [argument_eq d hd a ha]
  exact hsum.hasSum

end Support

open AdelicSubgroupPoints in
/-- A lattice-preserving automorphism followed by inversion preserves the
ambient measure normalized by the compact rational quotient. -/
theorem measurePreserving_inv_apply {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (V : SubgroupFunctor G)
    [hc : IsClosed (adelicPoints F G V : Set (AdelicGroupPoints F G))]
    [CompactSpace (RationalQuotient F G V)] (a : adelicPoints F G V ≃ₜ* adelicPoints F G V)
    (ha : ∀ n, n ∈ rationalSubgroup F G V ↔ a n ∈ rationalSubgroup F G V) :
    MeasurePreserving (fun n => (a n)⁻¹) (normalizedHaarMeasure F G V)
      (normalizedHaarMeasure F G V) := by
  let H := adelicPoints F G V
  let Γ := rationalSubgroup F G V
  let dn := normalizedHaarMeasure F G V
  let : LocallyCompactSpace H := hc.locallyCompactSpace
  let : Countable Γ := LeftCosetSpace.countable_of_isDiscrete Γ (isDiscrete_rationalSubgroup F G V)
  let : dn.IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure V
  let : (Measure.haar : Measure H).IsMulRightInvariant :=
    haar_isMulRightInvariant_of_compactRationalQuotient F G V
  let : dn.IsMulRightInvariant := by
    unfold dn normalizedHaarMeasure
    infer_instance
  let : dn.IsInvInvariant := ConstantTermAverage.isInvInvariant_of_isMulRightInvariant dn
  have hmass := normalizedHaarMeasure_fundamentalDomain V
  have hp : MeasurePreserving a dn dn :=
    ConstantTermAverage.measurePreserving_of_preserves_fundamentalDomain dn a Γ ha
      (LeftCosetSpace.measurableSet_fundamentalDomain Γ (isDiscrete_rationalSubgroup F G V))
      (LeftCosetSpace.isFundamentalDomain Γ (isDiscrete_rationalSubgroup F G V) dn)
      (by rw [hmass]; exact one_ne_zero) (by rw [hmass]; exact ENNReal.one_ne_top)
  exact (Measure.measurePreserving_inv dn).comp hp

section Integration

variable {H I : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  (Λ : Subgroup H) [Countable Λ]

/-- The counting average at every representative is the corresponding row of a
summable double series. -/
private theorem periodize (g : I → H → ℂ) (R : H → ℂ)
    (hs : ∀ b, HasSum (fun i : I × Λ => g i.1 (i.2.val * b)) (R b)) (b : H) :
    R b = ∑' m, quotientAverage Λ Measure.count (g m) (LeftCosetSpace.mk Λ b) := by
  rw [← (hs b).tsum_eq, (hs b).summable.tsum_prod]
  refine tsum_congr fun m => ?_
  change (∑' r : Λ, g m (r.val * b)) = ∫ r : Λ, g m (r.val * b) ∂Measure.count
  have hi : Integrable (fun r : Λ => g m (r.val * b)) Measure.count :=
    integrable_count_iff.mpr ((hs b).summable.prod_factor m).norm
  simpa only [count_real_singleton, one_smul] using (integral_countable hi).symm

/-- Unfold rows by the compatible Weil formula, then change variables by the
measure-preserving homeomorphisms. Only finitely many rows can contribute. -/
private theorem unfold_rows [BorelSpace (LeftCosetSpace Λ)]
    (dn : Measure H) [dn.IsHaarMeasure] (dq : Measure (LeftCosetSpace Λ))
    (hw : IsCompatible Λ dn Measure.count dq) (t : I → H ≃ₜ H)
    (ht : ∀ m, MeasurePreserving (t m) dn dn) (F : I → H → ℂ) (R : H → ℂ)
    (hF : ∀ m, Continuous (F m)) (hc : ∀ m, HasCompactSupport (F m))
    (S : Finset I) (hS : ∀ m ∉ S, ∀ n, F m n = 0)
    (hs : ∀ b, HasSum (fun i : I × Λ => F i.1 (t i.1 (i.2.val * b))) (R b)) :
    let Q := fun q : LeftCosetSpace Λ => R q.out
    let L := fun n => ∑' m, F m n
    (∀ n, Q (LeftCosetSpace.mk Λ n) = R n) ∧ Integrable Q dq ∧ Integrable L dn ∧
      (∀ m, Integrable (F m) dn) ∧
      HasSum (fun m => ∫ n, F m n ∂dn) (∫ n, L n ∂dn) ∧
      (∫ q, Q q ∂dq) = ∫ n, L n ∂dn := by
  classical
  intro Q L
  let g (m : I) := F m ∘ t m
  let W (m : I) := quotientAverage Λ Measure.count (g m)
  have hg (m : I) : Continuous (g m) := (hF m).comp (t m).continuous
  have hgc (m : I) : HasCompactSupport (g m) := (hc m).comp_homeomorph (t m)
  have hW (m : I) : Integrable (W m) dq := hw.averaging_integrable _ (hg m) (hgc m)
  have hI (m : I) : Integrable (F m) dn := (hF m).integrable_of_hasCompactSupport (hc m)
  have hR (b : H) : R b = ∑ m ∈ S, W m (LeftCosetSpace.mk Λ b) := by
    rw [periodize Λ g R hs b]
    refine tsum_eq_sum (fun m hm => ?_)
    change (∫ r : Λ, F m (t m (r.val * b)) ∂Measure.count) = 0
    simp only [hS m hm, integral_zero]
  have hQ : Q = fun q => ∑ m ∈ S, W m q := by
    funext q
    change R q.out = _
    rw [hR, show LeftCosetSpace.mk Λ q.out = q from Quotient.out_eq q]
  have hL : L = fun n => ∑ m ∈ S, F m n := by
    funext n
    exact tsum_eq_sum (fun m hm => hS m hm n)
  have hLI : (∫ n, L n ∂dn) = ∑ m ∈ S, ∫ n, F m n ∂dn := by
    rw [hL, integral_finsetSum S (fun m _ => hI m)]
  refine ⟨fun n => ?_, ?_, ?_, hI, ?_, ?_⟩
  · rw [hQ, hR]
  · rw [hQ]
    exact integrable_finsetSum S fun m _ => hW m
  · rw [hL]
    exact integrable_finsetSum S fun m _ => hI m
  · rw [hLI]
    exact hasSum_sum_of_ne_finset_zero fun m hm => by simp only [hS m hm, integral_zero]
  · rw [hQ, integral_finsetSum S (fun m _ => hW m), hLI]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact (hw.integral_formula _ (hg m) (hgc m)).trans
      ((ht m).integral_comp (t m).measurableEmbedding (F m))

end Integration

end RadicalUnfolding

open RadicalUnfolding AdelicSubgroupPoints in
/-- The rational parabolic sum unfolds to the adelic integral of the Levi sum,
with uniform support on compact sets of parameters. -/
theorem radicalUnfolding : RadicalUnfoldingStatement := by
  classical
  intro F _ _ G U _ _ _ j _ hG hs hconn hu A V N Λ dq dn P M θ ω f hP he ha hf
  let hc : IsClosed (N : Set A) := isClosed_adelicPoints_range F G j
  let : LocallyCompactSpace N := hc.locallyCompactSpace
  let : CompactSpace (RationalQuotient F G V) :=
    compactSpace_rationalQuotient_range_unipotent F j hs hconn hu
  let : BorelSpace (LeftCosetSpace Λ) := rationalQuotientBorelSpace F G V
  let : Countable Λ := LeftCosetSpace.countable_of_isDiscrete Λ (isDiscrete_rationalSubgroup F G V)
  let : dn.IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure V
  let : (Measure.haar : Measure N).IsMulRightInvariant :=
    haar_isMulRightInvariant_of_compactRationalQuotient F G V
  obtain ⟨e, he⟩ := he
  choose a ha hΛ using ha
  obtain ⟨d, hd⟩ := twisted_parametrization e he a ha hΛ
  have hfin : ∀ C D : Set A, IsCompact C → IsCompact D →
      {p : P | ∃ x ∈ C, ∃ y ∈ D, f (x⁻¹ * p.val * θ y) ≠ 0}.Finite := by
    intro C D hC hD
    obtain ⟨K, hK, hsupport⟩ := hf.support
    have hΓ := KernelFinitenessProof.finite_support hG hK hsupport θ.continuous hC hD
    have hsub := hΓ.preimage (Subgroup.inclusion_injective hP).injOn
    exact hsub
  have bound := support_bound d hd a ha hfin
  refine ⟨normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G V,
    inferInstance, bound, fun x y => ?_⟩
  obtain ⟨S, B, hB, hbound⟩ := bound {x} {y} isCompact_singleton isCompact_singleton
  let L (m : M) (n : N) := (ω y : ℂ) * f (x⁻¹ * n.val⁻¹ * m.val * θ y)
  let t (m : M) := (a m).toHomeomorph.trans (Homeomorph.inv N)
  have ht (m : M) : MeasurePreserving (t m) dn dn := measurePreserving_inv_apply V (a m) (hΛ m)
  have hL (m : M) : Continuous (L m) :=
    continuous_const.mul (hf.continuous.comp
      (((continuous_const.mul continuous_subtype_val.inv).mul continuous_const).mul continuous_const))
  have hLB (m : M) (n : N) (h : L m n ≠ 0) : m ∈ S ∧ n ∈ B :=
    hbound x rfl y rfl m n (right_ne_zero_of_mul h)
  have hLc (m : M) : HasCompactSupport (L m) :=
    HasCompactSupport.of_support_subset_isCompact hB (fun n hn => (hLB m n hn).2)
  have hLS : ∀ m ∉ S, ∀ n, L m n = 0 :=
    fun m hm n => Classical.byContradiction fun h => hm (hLB m n h).1
  exact unfold_rows Λ dn dq (normalizedRationalQuotientHaarMeasure_isCompatible F G V)
    t ht L (fun n => rationalSum P θ.toMulEquiv ω f univ x y n.val) hL hLc S hLS
    (rational_hasSum d hd a ha hfin ω x y)

end Langlands.TraceFormula.GeometricKernel
