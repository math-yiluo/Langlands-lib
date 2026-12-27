import Langlands.TraceFormula.GeometricKernel.RationalDiagonal
import Langlands.TraceFormula.GeometricKernel.ClassFinitenessProof
import Langlands.TraceFormula.GeometricKernel.ClassStabilityProof

/-! # The finite coarse class decomposition for the periodized rational diagonal -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "H" => RestrictionSplitCentre.canonicalRationalSubgroup F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "X" => RestrictionSplitCentre.CanonicalQuotient F G
local notation "μ" => RestrictionSplitCentre.canonicalMeasure F G

/-- Integral of the signed rational diagonal with the canonical quotient measure. -/
def rationalIntegral (p : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) : ℂ :=
  ∫ q, quotientRationalDiagonal hG hi D b hK hρ p ω f s q ∂μ

section Partition

variable {R Y : Type*} {u : Finset R}

private def Splits (u : Finset R) (v : ℂ) (w : R → ℂ) : Prop :=
  (∀ o ∉ u, w o = 0) ∧ v = ∑ o ∈ u, w o

private theorem Splits.mul {v : ℂ} {w : R → ℂ} (h : Splits u v w) (z : ℂ) :
    Splits u (z * v) (fun o => z * w o) := by
  exact ⟨fun o ho => mul_eq_zero_of_right _ (h.1 o ho), by rw [h.2, Finset.mul_sum]⟩

private theorem Splits.tsum {v : Y → ℂ} {w : R → Y → ℂ}
    (h : ∀ y, Splits u (v y) (fun o => w o y)) (hs : ∀ o ∈ u, Summable (w o)) :
    Splits u (∑' y, v y) (fun o => ∑' y, w o y) :=
  ⟨fun o ho => (tsum_congr fun y => (h y).1 o ho).trans tsum_zero,
    (tsum_congr fun y => (h y).2).trans (Summable.tsum_finsetSum hs)⟩

private theorem splits_indicator {s : R → Set Y} {v : Y → ℂ} {y : Y}
    (hy : ∃! o, y ∈ s o) (hu : v y ≠ 0 → ∀ o, y ∈ s o → o ∈ u) :
    Splits u (Set.univ.indicator v y) (fun o => (s o).indicator v y) := by
  have hz (o) (ho : o ∉ u) : (s o).indicator v y = 0 := by
    refine Set.indicator_apply_eq_zero.mpr fun h => ?_
    exact Classical.byContradiction fun hn => ho (hu hn o h)
  refine ⟨hz, ?_⟩
  obtain ⟨o,ho,he⟩ := hy
  rw [Set.indicator_of_mem (Set.mem_univ y), Finset.sum_eq_single o _ (hz o),
    Set.indicator_of_mem ho]
  exact fun t _ ht => Set.indicator_of_notMem (fun h => ht (he t h)) _

end Partition

include hν in
set_option maxHeartbeats 1500000 in
/-- The finite set of contributing classes depends on the test support
bound, independently of the character, parameter and quotient point. -/
theorem rationalDiagonal_classes (hθ : FixesPair i ν θ) (hb : b.Transports)
    (Ω : Set A) (hΩ : IsCompact Ω) :
    ∃ u : Finset (Classes θ), ∀ (f : A → ℂ), Continuous f → Function.support f ⊆ Ω →
    ∀ (ω : A →* Circle) (p : V T) (x : A),
    let k := rationalDiagonal hG hi D b hK hρ p ω f
    (∀ o ∉ u, k o.val x = 0) ∧ k Set.univ x = ∑ o ∈ u, k o.val x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨S,hS,hmeet⟩ := classFiniteness jordan classStability siegelSupport
    F G hG T i hi ν hν θ hθ b hb Ω hΩ
  let u := hS.toFinset
  refine ⟨u,?_⟩
  intro f hf hsub ω p x
  have ht := (centralAverageStatement hG Ω hΩ).2.2 f hf hsub
  obtain ⟨C,hC,hfC⟩ := ht.2.1.support
  let τ := adelicPointsIso F θ
  let P := fun I => parabolic i ν (roots b.perm I)
  let term := fun (y d : A) => (ω y : ℂ) * average hG f (y⁻¹ * d * τ (1 * y))
  let ker := fun s I => rationalKernel hG i ν (roots b.perm I) θ ω f s
  have hker (I : Index b.perm) (y : A) :
      Splits u (ker Set.univ I y y) (fun o => ker o.val I y y) := by
    refine Splits.tsum (v := fun d : P I => Set.univ.indicator (term y) d.val)
      (w := fun (o : Classes θ) (d : P I) => o.val.indicator (term y) d.val) ?_ ?_
    · intro d
      refine splits_indicator ((jordan F G hG θ).2.1 _ (parabolic_le_rational i ν _ d.property)) ?_
      intro hn o hd
      have hn' : average hG f (y⁻¹ * d.val * τ (1 * y)) ≠ 0 := right_ne_zero_of_mul hn
      obtain ⟨z,a,ha,he⟩ := ht.2.2.1 _ hn'
      apply hS.mem_toFinset.mpr
      apply hmeet I y d.val d.property 1 (Subgroup.one_mem _) z.val⁻¹ ((Z).inv_mem z.property) _ o hd
      rw [he, inv_mul_cancel_left]
      exact ha
    · intro o _
      have hfin := Endoscopy.Truncation.KernelFinitenessProof.finite_support hG hC hfC
        (θ := τ) τ.continuous (isCompact_singleton (x := y)) (isCompact_singleton (x := 1 * y))
      apply summable_of_hasFiniteSupport
      refine (hfin.preimage (Subgroup.inclusion_injective (show P I ≤ Γ from
        parabolic_le_rational i ν _)).injOn).subset ?_
      intro d hd
      refine ⟨_,rfl,_,rfl,?_⟩
      intro h
      exact hd (Set.indicator_apply_eq_zero.mpr fun _ => mul_eq_zero_of_right _ h)
  let := indices hG hi b.perm
  let cut := fun I y => (tauHat hG hi D b.perm I (height hi hK hρ y - p) : ℂ)
  let L := fun s I => (-1 : ℂ) ^ exponent b.perm I *
    parabolicDiagonal Γ (P I) (cut I) (ker s I) x
  have hL (I) : Splits u (L Set.univ I) (fun o => L o.val I) := by
    let v := fun s (c : LeftCosetSpace ((P I).subgroupOf Γ)) =>
      let y := c.out.val * x
      cut I y * ker s I y y
    refine Splits.mul (Splits.tsum (v := v Set.univ) (w := fun o : Classes θ => v o.val)
      (fun c => (hker I (c.out.val * x)).mul _) ?_) _
    intro o _
    have hfin := (cutoffBounds F G hG T i hi ν hν D b.perm I K hK hρ p).2.2.2 {x} isCompact_singleton
    apply summable_of_hasFiniteSupport
    exact hfin.subset fun c hc => ⟨x,rfl,left_ne_zero_of_mul hc⟩
  change Splits u (∑ I, L Set.univ I) (fun o => ∑ I, L o.val I)
  exact ⟨fun o ho => Finset.sum_eq_zero fun I _ => (hL I).1 o ho,
    (Finset.sum_congr rfl fun I _ => (hL I).2).trans Finset.sum_comm⟩

include hν in
set_option maxHeartbeats 1200000 in
/-- Absolute convergence over coarse classes and the integrated class sum.
The depth threshold is independent of the compact test support bound. -/
theorem rationalIntegral_classes (hθ : FixesPair i ν θ) (hb : b.Transports)
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) (T₁ : V T) (hcov : IsSiegelCovering hG hi hK hρ C T₁)
    (hpart : IsRelativeSiegelPartition hG hi D hK hρ) :
    ∃ c : ℝ, ∀ Ω : Set A, IsCompact Ω → ∃ u : Finset (Classes θ),
    ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ ω : A →* Circle, Continuous ω → (∀ g ∈ Γ, ω g = 1) → (∀ z ∈ Z, ω z = 1) →
    ∀ f : A → ℂ, Continuous f → tsupport f ⊆ Ω →
    let k := quotientRationalDiagonal hG hi D b hK hρ p ω f
    let J := rationalIntegral hG hi D b hK hρ p ω f
    Integrable (k Set.univ) μ ∧ (∀ o ∉ u, k o.val = 0) ∧
    Summable (fun o : Classes θ => ∫ q, ‖k o.val q‖ ∂μ) ∧
    HasSum (fun o : Classes θ => J o.val) (J Set.univ) ∧
    (∑ o ∈ u, J o.val) = J Set.univ := by
  obtain ⟨c,hint⟩ := quotientRationalDiagonal_integrable hG hi hν D b hK hρ C hC T₁ hθ hb hcov hpart
  refine ⟨c, fun Ω hΩ => ?_⟩
  obtain ⟨u,hu⟩ := rationalDiagonal_classes hG hi hν D b hK hρ hθ hb Ω hΩ
  refine ⟨u,?_⟩
  intro p hp ω hω hΓ hZ f hf hsub k J
  obtain ⟨E,-,h⟩ := hint p hp Ω hΩ
  have hi' (o : Classes θ) : Integrable (k o.val) μ := (h ω hω hΓ hZ f hf hsub o).2.2.2
  have he := hu f hf ((subset_tsupport f).trans hsub) ω p
  have hz (o : Classes θ) (ho : o ∉ u) : k o.val = 0 :=
    funext fun q => (he q.out).1 o ho
  have hk : k Set.univ = fun q => ∑ o ∈ u, k o.val q :=
    funext fun q => (he q.out).2
  have hJ : J Set.univ = ∑ o ∈ u, J o.val := by
    change (∫ q, k Set.univ q ∂μ) = _
    rw [hk]
    exact integral_finsetSum u fun o _ => hi' o
  refine ⟨?_,hz,?_,?_,hJ.symm⟩
  · rw [hk]
    exact integrable_finsetSum _ fun o _ => hi' o
  · refine (hasSum_sum_of_ne_finset_zero (s := u)
      (f := fun o : Classes θ => ∫ q, ‖k o.val q‖ ∂μ) ?_).summable
    intro o ho
    simp [hz o ho]
  · rw [hJ]
    refine hasSum_sum_of_ne_finset_zero (s := u) fun o ho => ?_
    change (∫ q, k o.val q ∂μ) = 0
    simp [hz o ho]

end Langlands.TraceFormula.GeometricKernel.Adelic
