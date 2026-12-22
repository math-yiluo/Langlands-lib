import Langlands.TraceFormula.GeometricKernel.RelativeDiagonal
import Langlands.TraceFormula.GeometricKernel.UnfoldingProof

/-! # Radical translations and geometric classes in the parabolic kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel

open Global GroupScheme QuotientIntegration

section Rows

variable {A : Type} [Group A] {P M N : Subgroup A} {Λ : Subgroup N}
  (θ : A ≃* A) (ω : A →* Circle) (f : A → ℂ) (s : Set A)

/-- One Levi row of the class-restricted kernel with the radical on the left. -/
def classRow (x y : A) (m : M) (n : N) : ℂ :=
  s.indicator (fun d => (ω y : ℂ) * f (x⁻¹ * n.val⁻¹ * d * θ y)) m.val

variable [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]

local notation "L" => classRow θ ω f s

omit [T2Space A] [SecondCountableTopology A] in
theorem classRow_translate (dn : Measure N) [dn.IsMulLeftInvariant] [dn.IsMulRightInvariant]
    (m : M) (a : N ≃ₜ* N) (ha : ∀ n, (a n).val = m.val * θ n.val * m.val⁻¹)
    (u v : N) (x y : A) :
    (∫ n : N, L (u.val * x) (v.val * y) m n ∂dn) =
      (ω v.val : ℂ) * ∫ n : N, L x y m n ∂dn := by
  let g : N → ℂ := L x y m
  have he (n : N) : L (u.val * x) (v.val * y) m n =
      (ω v.val : ℂ) * g ((a v)⁻¹ * (n * u)) := by
    by_cases hs : m.val ∈ s
    · have harg : (u.val * x)⁻¹ * n.val⁻¹ * m.val * θ (v.val * y) =
          x⁻¹ * (((a v)⁻¹ * (n * u)).val)⁻¹ * m.val * θ y := by
        rw [map_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, ha]
        group
      simp only [g, classRow, Set.indicator_of_mem hs, harg, map_mul ω, Circle.coe_mul]
      rw [mul_assoc]
    · simp [g, classRow, hs]
  simp_rw [he]
  rw [integral_const_mul, integral_mul_right_eq_self (fun n => g ((a v)⁻¹ * n)) u,
    integral_mul_left_eq_self g]

variable (dq : Measure (LeftCosetSpace Λ)) (dn : Measure N) [Countable Λ]

private theorem classRows_unfold (hw : IsCompatible Λ dn Measure.count dq)
    (d : M × Λ ≃ P) (hd : ∀ m r, (d (m,r)).val = m.val * θ r.val.val)
    (hm : ∀ m : M, m.val ∈ P)
    (hr : ∀ p ∈ P, ∀ r : Λ, p * θ r.val.val ∈ s ↔ p ∈ s)
    (a : M → N ≃ₜ* N) (ha : ∀ m n, (a m n).val = m.val * θ n.val * m.val⁻¹)
    (ht : ∀ m, MeasurePreserving (fun n => (a m n)⁻¹) dn dn)
    (hf : Continuous f) (x y : A)
    (S : Finset M) (B : Set N) (hB : IsCompact B)
    (hb : ∀ (m : M) (n : N), f (x⁻¹ * n.val⁻¹ * m.val * θ y) ≠ 0 → m ∈ S ∧ n ∈ B)
    (hs : ∀ n : N, Summable (fun p : P => s.indicator
      (fun r => (ω y : ℂ) * f (x⁻¹ * r * θ (n.val * y))) p.val)) :
    HasSum (fun m : M => ∫ n : N, L x y m n ∂dn) (parabolicKernel P N Λ dq θ ω f s x y) := by
  let t (m : M) := (a m).toHomeomorph.trans (Homeomorph.inv N)
  let g (m : M) := (L x y m : N → ℂ) ∘ (t m)
  have hg (m : M) : Continuous (g m) := by
    unfold g
    refine Continuous.comp ?_ (t m).continuous
    change Continuous (fun n : N => classRow θ ω f s x y m n)
    by_cases hm' : m.val ∈ s
    · simp only [classRow, Set.indicator_of_mem hm']
      fun_prop
    · simp [classRow, hm']
      exact continuous_const
  have hb' (m : M) (n : N) (h : L x y m n ≠ 0) : m ∈ S ∧ n ∈ B := by
    apply hb
    intro he
    apply h
    by_cases hm' : m.val ∈ s <;> simp [classRow, hm', he]
  have hc (m : M) : HasCompactSupport (g m) :=
    (HasCompactSupport.of_support_subset_isCompact (f := (L x y m : N → ℂ)) hB
      (fun n hn => (hb' m n hn).2)).comp_homeomorph (t m)
  let W (m : M) := quotientAverage Λ Measure.count (g m)
  have hW (m : M) : Integrable (W m) dq := hw.averaging_integrable _ (hg m) (hc m)
  have hzero (m : M) (hm' : m ∉ S) (n : N) : L x y m n = 0 :=
    Classical.byContradiction fun h => hm' (hb' m n h).1
  have hsum (b : N) : HasSum (fun i : M × Λ => g i.1 (i.2.val * b))
      (rationalSum P θ ω f s x y b.val) := by
    refine ((d.hasSum_iff).mpr (hs b).hasSum).congr_fun ?_
    rintro ⟨m, r⟩
    have he : x⁻¹ * (d (m,r)).val * θ (b.val * y) =
        x⁻¹ * (t m (r.val * b)).val⁻¹ * m.val * θ y := by
      change _ = x⁻¹ * ((a m (r.val * b))⁻¹).val⁻¹ * m.val * θ y
      rw [hd, Subgroup.coe_inv, inv_inv, ha, Subgroup.coe_mul, map_mul, map_mul]
      group
    have hmem : (d (m,r)).val ∈ s ↔ m.val ∈ s := by rw [hd]; exact hr _ (hm m) r
    symm
    change s.indicator (fun r => (ω y : ℂ) * f (x⁻¹ * r * θ (b.val * y))) (d (m,r)).val =
      L x y m (t m (r.val * b))
    by_cases hm' : m.val ∈ s <;> simp only [classRow, Set.indicator, hmem, hm', he, ite_true, ite_false]
  have hQ (q : LeftCosetSpace Λ) : quotientSum P N Λ θ ω f s x y q = ∑ m ∈ S, W m q := by
    let b := q.out
    change rationalSum P θ ω f s x y b.val = _
    rw [← (hsum b).tsum_eq, (hsum b).summable.tsum_prod]
    refine (tsum_eq_sum (s := S) ?_).trans (Finset.sum_congr rfl ?_)
    · intro m hm'
      simp only [g, Function.comp_apply, hzero m hm', tsum_zero]
    · intro m _
      have hq : LeftCosetSpace.mk Λ b = q := Quotient.out_eq q
      conv_rhs => rw [← hq]
      change (∑' r : Λ, g m (r.val * b)) = ∫ r : Λ, g m (r.val * b) ∂Measure.count
      have hi : Integrable (fun r : Λ => g m (r.val * b)) Measure.count :=
        integrable_count_iff.mpr ((hsum b).summable.prod_factor m).norm
      simpa only [count_real_singleton, one_smul] using (integral_countable hi).symm
  unfold parabolicKernel
  simp_rw [hQ]
  rw [integral_finsetSum S (fun m _ => hW m)]
  suffices he : (∑ m ∈ S, ∫ q, W m q ∂dq) = ∑ m ∈ S, ∫ n : N, L x y m n ∂dn by
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun m hm' => by simp only [hzero m hm', integral_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact (hw.integral_formula _ (hg m) (hc m)).trans
    ((ht m).integral_comp (t m).measurableEmbedding (L x y m))

end Rows

open AdelicGroupPoints AdelicSubgroupPoints TwistedParabolic RestrictionSplitCentre
open scoped ArthurTruncation

namespace Adelic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {θ : G ≅ G} (b : BasedAction i ν θ)
  {ω : AdelicGroupPoints F G →* Circle} {f : AdelicGroupPoints F G → ℂ}
  {s : Set (AdelicGroupPoints F G)}

local notation "A" => AdelicGroupPoints F G
local notation "R" => roots b.perm
local notation "τ" => adelicPointsIso F θ

variable (hb : b.Transports) (hω : Continuous ω)
  (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hf : Continuous f) (hc : HasCompactSupport f)
  (I : Index b.perm)
  (hr : ∀ p ∈ parabolic i ν (roots b.perm I), ∀ r : lattice i ν (roots b.perm I),
    p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s)

include hi hν hb hω hωΓ hωZ hf hc hr

set_option maxHeartbeats 1000000 in
/-- Unfolding for a selection stable under rational radical translations. -/
theorem hasSum_classRow (x y : A) :
    haveI : IsClosed (unipotent i ν (R I) : Set A) :=
      isClosed_adelicPoints_range F G (Standard.unipotentHom i ν (R I))
    HasSum (fun m : levi i ν (R I) => ∫ n : unipotent i ν (R I),
      classRow (τ).toMulEquiv ω (average hG f) s x y m n
        ∂normalizedHaarMeasure F G (radical i ν (R I)))
      (kernel i ν hG (R I) θ ω f s x y) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let j := Standard.unipotentHom i ν (R I)
  let V := radical i ν (R I)
  let N := unipotent i ν (R I)
  let M := levi i ν (R I)
  let Λ := lattice i ν (R I)
  let P := parabolic i ν (R I)
  have hcl : IsClosed (N : Set A) := isClosed_adelicPoints_range F G j
  obtain ⟨hsm,hconn,hu,hP,hΛ,hn,hl,hθ,hZ,hmul,ha⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  have : CompactSpace (RationalQuotient F G V) :=
    compactSpace_rationalQuotient_range_unipotent F j hsm hconn hu
  let : LocallyCompactSpace N := hcl.locallyCompactSpace
  let : (Measure.haar : Measure N).IsMulRightInvariant :=
    haar_isMulRightInvariant_of_compactRationalQuotient F G V
  let : Countable Λ := LeftCosetSpace.countable_of_isDiscrete Λ (isDiscrete_rationalSubgroup F G V)
  have htest : Endoscopy.Truncation.KernelTest 1 (average hG f) :=
    ((centralAverageStatement hG (tsupport f) hc).2.2 f hf (subset_tsupport f)).2.1
  have hd := parabolicDescent j hG hsm hconn hu P τ ω (average hG f) s hP hΛ hn hl
    (fun p => (hθ p).mpr) (fun p => (hZ p).mpr) hω hωΓ hωZ htest hr
  obtain ⟨_, _, hbnd, _⟩ := radicalUnfolding j hG hsm hconn hu P M τ ω (average hG f)
    hP hmul ha htest
  obtain ⟨S, B, hB, hS⟩ := hbnd {x} {y} isCompact_singleton isCompact_singleton
  obtain ⟨e, he⟩ := hmul
  choose a ha hlat using ha
  let t : Λ ≃ Λ := (a 1).toMulEquiv.toEquiv.subtypeEquiv (hlat 1)
  let d : M × Λ ≃ P := ((Equiv.refl M).prodCongr t).trans e
  have hd' (m : M) (r : Λ) : (d (m,r)).val = m.val * τ r.val.val := by
    change (e (m,t r)).val = _
    rw [he]
    change m.val * (a 1 r.val).val = _
    simp [ha]
  have hm (m : M) : m.val ∈ P := by
    have he' : (e (m, 1)).val = m.val := by simpa using he m 1
    exact he' ▸ (e (m, 1)).property
  exact classRows_unfold (τ).toMulEquiv ω (average hG f) s _ _
    (normalizedRationalQuotientHaarMeasure_isCompatible F G V) d hd' hm hr a ha
    (fun m => RadicalUnfolding.measurePreserving_inv_apply V (a m) (hlat m))
    htest.continuous x y S B hB (hS x rfl y rfl) (fun n => (hd.1 x y n).1)

set_option maxHeartbeats 800000 in
/-- Independent radical translations of the two variables retain precisely
the character on the second variable. -/
theorem kernel_radical_mul (u v : unipotent i ν (R I)) (x y : A) :
    kernel i ν hG (R I) θ ω f s (u.val * x) (v.val * y) =
      (ω v.val : ℂ) * kernel i ν hG (R I) θ ω f s x y := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let j := Standard.unipotentHom i ν (R I)
  let V := radical i ν (R I)
  let N := unipotent i ν (R I)
  have hcl : IsClosed (N : Set A) := isClosed_adelicPoints_range F G j
  obtain ⟨hsm,hconn,hu,_,_,_,_,_,_,_,ha⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  let : LocallyCompactSpace N := hcl.locallyCompactSpace
  let : CompactSpace (RationalQuotient F G V) :=
    compactSpace_rationalQuotient_range_unipotent F j hsm hconn hu
  let dn := normalizedHaarMeasure F G V
  let : dn.IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure V
  let : (Measure.haar : Measure N).IsMulRightInvariant :=
    haar_isMulRightInvariant_of_compactRationalQuotient F G V
  let : dn.IsMulRightInvariant := by
    unfold dn normalizedHaarMeasure
    infer_instance
  have h := hasSum_classRow hG hi hν b hb hω hωΓ hωZ hf hc I hr
  rw [← (h _ _).tsum_eq, ← (h x y).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  obtain ⟨a, ha, _⟩ := ha m
  exact classRow_translate (τ).toMulEquiv ω (average hG f) s dn m a ha u v x y

end Adelic

end Langlands.TraceFormula.GeometricKernel
