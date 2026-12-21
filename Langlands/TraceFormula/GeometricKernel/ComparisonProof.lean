import Langlands.TraceFormula.GeometricKernel.Comparison
import Langlands.TraceFormula.GeometricKernel.NormOne
import Langlands.TraceFormula.GeometricKernel.CentralProof
import Langlands.TraceFormula.GeometricKernel.StructureProof
import Langlands.TraceFormula.GeometricKernel.UnfoldingProof
import Langlands.TraceFormula.TwistedParabolic.BasedProof
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.ArthurNormOneTruncation

/-! # From the unfolded left radical to the right radical kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints ArthurTruncation TwistedParabolic

/-- Change variables separately in each summand. A common finite set of indices
for the original family also works after these changes of variables. -/
private theorem exchange {M N : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    {dn : Measure N} {L R : M → N → ℂ} {k : ℂ} (S : Finset M)
    (hS : ∀ m ∉ S, ∀ n, L m n = 0) (hL : ∀ m, Integrable (L m) dn)
    (hs : HasSum (fun m => ∫ n, L m n ∂dn) k)
    (hR : ∀ m, ∃ e : N ≃ₜ N, MeasurePreserving e dn dn ∧ R m = L m ∘ e) :
    (∀ n, Summable (fun m => R m n)) ∧
    (∀ m, Integrable (R m) dn) ∧
    Summable (fun m => ∫ n, ‖R m n‖ ∂dn) ∧
    Integrable (fun n => ∑' m, R m n) dn ∧
    HasSum (fun m => ∫ n, R m n ∂dn) k ∧
    k = ∫ n, ∑' m, R m n ∂dn := by
  have hzero (m) (hm : m ∉ S) (n) : R m n = 0 := by
    obtain ⟨e, _, he⟩ := hR m
    rw [he, Function.comp_apply, hS m hm]
  have hi (m) : Integrable (R m) dn := by
    obtain ⟨e, hp, he⟩ := hR m
    rw [he]
    exact hp.integrable_comp_of_integrable (hL m)
  have hsum : HasSum (fun m => ∫ n, R m n ∂dn) k := by
    have heq : (fun m => ∫ n, R m n ∂dn) = (fun m => ∫ n, L m n ∂dn) := by
      funext m
      obtain ⟨e, hp, he⟩ := hR m
      rw [he]
      exact hp.integral_comp e.measurableEmbedding (L m)
    rwa [heq]
  have hfin (n) : HasSum (fun m => R m n) (∑ m ∈ S, R m n) :=
    hasSum_sum_of_ne_finset_zero fun m hm => hzero m hm n
  have hfun : (fun n => ∑' m, R m n) = (fun n => ∑ m ∈ S, R m n) :=
    funext fun n => (hfin n).tsum_eq
  refine ⟨fun n => (hfin n).summable, hi, ?_, ?_, hsum, ?_⟩
  · refine (hasSum_sum_of_ne_finset_zero (s := S) ?_).summable
    intro m hm
    simp [hzero m hm]
  · rw [hfun]
    exact integrable_finsetSum _ fun m _ => hi m
  · rw [hfun, integral_finsetSum _ fun m _ => hi m]
    exact hsum.unique (hasSum_sum_of_ne_finset_zero fun m hm => by simp [hzero m hm])

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

/-- Project the compact part of the support along the positive centre. -/
private theorem compact_restriction (hG : IsConnectedReductive G)
    {f₁ : AdelicGroupPoints F G → ℂ} (hf₁ : Endoscopy.Truncation.KernelTest 1 f₁) :
    HasCompactSupport (fun x : normOneSubgroup F G => f₁ x.val) := by
  obtain ⟨C, hC, hs⟩ := hf₁.support
  refine HasCompactSupport.intro (hC.image (centreCoordinates hG).continuous.snd) ?_
  intro x hx
  by_contra hne
  obtain ⟨z, c, hc, he⟩ := hs x.val hne
  apply hx
  refine ⟨c, hc, ?_⟩
  have hc' : c = (z⁻¹).val * x.val := by rw [he, Subgroup.coe_inv, inv_mul_cancel_left]
  exact hc' ▸ congrArg Prod.snd (centreCoordinates_apply hG z⁻¹ x)

set_option maxHeartbeats 800000 in
theorem comparison : ComparisonStatement := by
  intro F _ _ G _ _ hG T i _ hi ν hν θ hθ b
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let A := AdelicGroupPoints F G
  let H := normOneSubgroup F G
  let τ := adelicPointsIso F θ
  refine ⟨RestrictionSplitCentre.measurePreserving_canonicalNormOneQuotientHomeomorph F G hG, ?_⟩
  intro f hf hfc
  let f₁ := average hG f
  have ht : Endoscopy.Truncation.KernelTest 1 f₁ :=
    ((centralAverageStatement hG (tsupport f) hfc).2.2 f hf (subset_tsupport f)).2.1
  refine ⟨ht.continuous.comp continuous_subtype_val, compact_restriction hG ht, ?_⟩
  intro ω I
  let J := roots b.perm I
  let j := Standard.unipotentHom i ν J
  let M := levi i ν J
  let N := unipotent i ν J
  have : IsClosed (N : Set A) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let dn := AdelicSubgroupPoints.normalizedHaarMeasure F G (radical i ν J)
  have hb := (based F G hG T i hi ν hν θ hθ).2 b
  obtain ⟨hs, hconn, huni, hP, _, _, _, _, _, hmul, ha⟩ :=
    kernelStructure F G hG T i hi ν hν θ b hb I
  constructor
  · intro x y m n
    obtain ⟨e, he⟩ := hmul
    have hm : m.val ∈ parabolic i ν J := by
      have hm' : (e (m, 1)).val = m.val := by simpa using he m 1
      exact hm' ▸ (e (m, 1)).property
    have hn : n.val ∈ H := unipotentPoints_le_normOne hG hi hν (roots_subset b.perm I) n.property
    exact H.mul_mem (H.mul_mem (H.inv_mem x.property)
      (rationalSubgroup_le_normOneSubgroup F G (hP hm)))
      (normOnePointsIso θ ⟨_, H.mul_mem hn y.property⟩).property
  intro x y
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (radical i ν J)) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F j hs hconn huni
  obtain ⟨_, _, hbnd, hker⟩ :=
    radicalUnfolding j hG hs hconn huni (parabolic i ν J) M τ ω f₁ hP hmul ha ht
  obtain ⟨S, _, _, hS⟩ := hbnd {x} {y} isCompact_singleton isCompact_singleton
  obtain ⟨_, _, _, hL, hsum, heq⟩ := hker x y
  let L := fun (m : M) (n : N) => (ω y : ℂ) * f₁ (x⁻¹ * n.val⁻¹ * m.val * τ y)
  let R := fun (m : M) (n : N) => (ω y : ℂ) * f₁ (x⁻¹ * m.val * τ (n.val * y))
  have hzero (m : M) (hm : m ∉ S) (n : N) : L m n = 0 := by
    apply mul_eq_zero_of_right
    exact by_contra fun h => hm (hS x rfl y rfl m n h).1
  have hR (m : M) : ∃ e : N ≃ₜ N, MeasurePreserving e dn dn ∧ R m = L m ∘ e := by
    obtain ⟨a, ha', haΛ⟩ := ha m
    refine ⟨a.toHomeomorph.trans (Homeomorph.inv N),
      RadicalUnfolding.measurePreserving_inv_apply (radical i ν J) a haΛ, ?_⟩
    funext n
    change (ω y : ℂ) * f₁ (x⁻¹ * m.val * τ (n.val * y)) =
      (ω y : ℂ) * f₁ (x⁻¹ * ((a n)⁻¹).val⁻¹ * m.val * τ y)
    rw [Subgroup.coe_inv, inv_inv, ha', map_mul]
    simp only [τ, mul_assoc, inv_mul_cancel_left]
  obtain ⟨hp, hiR, hnorm, hiSum, hsR, heR⟩ := exchange S hzero hL hsum hR
  rw [← heq] at hsR
  exact ⟨hp, hiR, hnorm, hiSum, hsR, heq.trans heR, heq⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
