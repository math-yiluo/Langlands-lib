import Langlands.TraceFormula.CyclicInductionFullMatching

/-!
# Integral cosets at good places for cyclic automorphic induction

A good basis identifies integrality for an element of the smaller general linear group and
its restriction of scalars. At a finite place where the larger element is integral with
separable integral characteristic polynomial, its integral coset decomposition pulls back
through the isomorphism of local centralizers. Cofiniteness of these conditions and of the
transfer-factor support gives the finite set used in adelic matching.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GeneralLinearGroup Langlands.BaseChange
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.JacquetLanglands

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

private theorem ordinaryCosetCondition_of_equiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (a : A) (U : Subgroup A) (V : Subgroup B)
    (hU : ∀ x, e x ∈ V ↔ x ∈ U)
    (h : IsTwistedCosetCondition (MonoidHom.id B) (e a) (V : Set B)) :
    IsTwistedCosetCondition (MonoidHom.id A) a (U : Set A) := by
  intro x hx
  change x⁻¹ * a * x ∈ U at hx
  have hx' := (hU _).mpr hx
  rw [map_mul, map_mul, map_inv] at hx'
  obtain ⟨c, hc, k, hk, hck⟩ := h (e x) hx'
  refine ⟨e.symm c, ?_, e.symm k, (hU _).mp (by rwa [e.apply_symm_apply]), ?_⟩
  · rw [mem_twistedCentralizer_id_iff] at hc ⊢
    apply e.injective
    simpa only [map_mul, e.apply_symm_apply] using hc
  · apply e.injective
    simpa only [map_mul, e.apply_symm_apply] using hck

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)
set_option hygiene false in
local notation "Wₘ" => weilGroup K L GLₘ
set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)
set_option hygiene false in
local notation "V" => integralSubgroup (Fin (m * l)) (placeIntegers K v)
set_option hygiene false in
local notation "U" => integralSubgroup (Fin m) (localIntegers K L v)
set_option hygiene false in
local notation "ιLocal" => algebraRestrictionEmbedding (localBasis K L b (.inr v)) m

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {l : ℕ} (b : Module.Basis (Fin l) K L) {m : ℕ}
  (r' : GL (Fin m) L) (hr : IsRegularSemisimple (restrictionEmbedding b m r'))

include hr in
set_option maxHeartbeats 1200000 in
/-- The integral coset condition pulls back along restriction of scalars at a good basis place. -/
theorem induction_integralCosetCondition (v : FinitePlace K) (hv : IsGoodBasisPlace K L b v)
    (h : IsTwistedCosetCondition (MonoidHom.id _) (ιLocal (localRational K L m (.inr v) r'))
      (V : Set _)) :
    IsTwistedCosetCondition (MonoidHom.id _) (localRational K L m (.inr v) r') (U : Set _) := by
  intro x hx
  let rᵥ := localRational K L m (.inr v) r'
  change x⁻¹ * rᵥ * x ∈ U at hx
  have hx' := (algebraRestrictionEmbedding_mem_integralSubgroup_iff hv m _).mpr hx
  rw [map_mul, map_mul, map_inv] at hx'
  obtain ⟨c, hc, k, hk, hck⟩ := h (ιLocal x) hx'
  let e := localInductionCentralizerEquiv (i := Sum.inr v) r' hr
  let d := e.symm ⟨c, hc⟩
  have hd : ιLocal d.val = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
  have hy : ιLocal (d.val⁻¹ * x) = k := by
    rw [map_mul, map_inv, hd, hck, inv_mul_cancel_left]
  refine ⟨d.val, d.property, d.val⁻¹ * x, ?_, (mul_inv_cancel_left _ _).symm⟩
  exact (algebraRestrictionEmbedding_mem_integralSubgroup_iff hv m _).mp (hy.symm ▸ hk)

include hr in
set_option maxHeartbeats 2400000 in
/-- A finite enlargement of `S` contains all exceptional places for the integral coset conditions
and all places where the transfer factor at the rational element differs from one. -/
theorem induction_exists_goodPlaces (S C : Finset (Place K))
    (hS : ∀ w : InfinitePlace K, Sum.inl w ∈ S)
    (r : AdelicGroupPoints K Wₘ) (q : AdelicGroupPoints K Gₘₗ)
    (hr_loc : ∀ i, localPointsHomeomorph K L m i (atPlace K Wₘ i r) = localRational K L m i r')
    (hq_loc : ∀ i, localGLHomeomorph K (m * l) i (atPlace K Gₘₗ i q) =
      Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i)) (restrictionEmbedding b m r'))
    (Δ : ∀ i, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
    (hfinite : (Function.mulSupport fun i => Δ i (localRational K L m i r')).Finite)
    (hprod : ∏ᶠ i, Δ i (localRational K L m i r') = 1) :
    ∃ T : Finset (Place K), S ⊆ T ∧ C ⊆ T ∧
      (∏ i ∈ T, Δ i (localRational K L m i r') = 1) ∧
      (∀ v : FinitePlace K, Sum.inr v ∉ T → IsGoodBasisPlace K L b v) ∧
      ∀ i ∉ T,
        (atPlace K Wₘ i r ∈ localIntegralFamily K L m i ∧
          IsTwistedCosetCondition (MonoidHom.id _) (atPlace K Wₘ i r)
            (localIntegralFamily K L m i : Set _)) ∧
        (atPlace K Gₘₗ i q ∈ glIntegralFamily K (m * l) i ∧
          IsTwistedCosetCondition (MonoidHom.id _) (atPlace K Gₘₗ i q)
            (glIntegralFamily K (m * l) i : Set _)) := by
  classical
  let restricted (v : FinitePlace K) := Matrix.GeneralLinearGroup.map
    (algebraMap K (placeCompletion K (.inr v))) (restrictionEmbedding b m r')
  have hgood : ∀ᶠ v : FinitePlace K in cofinite, IsGoodBasisPlace K L b v ∧
      ∃ hv : restricted v ∈ V,
        (integralMatrixOf (placeIntegers K v) (restricted v).val hv.1).charpoly.Separable :=
    (eventually_isGoodBasisPlace K L b).and (eventually_integral_separable K (m * l) _ hr)
  let j : FinitePlace K ↪ Place K := ⟨Sum.inr, Sum.inr_injective⟩
  let bad := (eventually_cofinite.mp hgood).toFinset.map j
  let T := (S ∪ C) ∪ (bad ∪ hfinite.toFinset)
  have hST : S ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
  have hCT : C ⊆ T := Finset.subset_union_right.trans Finset.subset_union_left
  have ht (v : FinitePlace K) (hv : Sum.inr v ∉ T) : IsGoodBasisPlace K L b v ∧
      ∃ hγ : restricted v ∈ V,
        (integralMatrixOf (placeIntegers K v) (restricted v).val hγ.1).charpoly.Separable := by
    by_contra hb
    apply hv
    exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨v, by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hb, rfl⟩))
  refine ⟨T, hST, hCT, ?_, fun v hv => (ht v hv).1, ?_⟩
  · rw [← finprod_eq_prod_of_mulSupport_toFinset_subset _ hfinite
      (Finset.subset_union_right.trans Finset.subset_union_right)]
    exact hprod
  intro i hi
  cases i with
  | inl w => exact (hi (hST (hS w))).elim
  | inr v =>
    obtain ⟨hv, hγ, hs⟩ := ht v hi
    let rᵥ := atPlace K Wₘ (.inr v) r
    let qᵥ := atPlace K Gₘₗ (.inr v) q
    let P := localPointsHomeomorph K L m (.inr v)
    let Q := localGLHomeomorph K (m * l) (.inr v)
    have hp : P rᵥ = localRational K L m (.inr v) r' := hr_loc (.inr v)
    have hq : Q qᵥ = restricted v := hq_loc (.inr v)
    have he : ιLocal (P rᵥ) = restricted v := by
      rw [hp, algebraRestrictionEmbedding_localRational]
    have hcosG := isTwistedCosetCondition_integral (placeIntegers K v) hγ hs
    have hcosW := induction_integralCosetCondition b r' hr v hv (by
      rw [← hp, he]
      exact hcosG)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change P rᵥ ∈ U
      exact (algebraRestrictionEmbedding_mem_integralSubgroup_iff hv m _).mp (he.symm ▸ hγ)
    · exact ordinaryCosetCondition_of_equiv P.toMulEquiv rᵥ _ U (fun _ => Iff.rfl)
        (hp.symm ▸ hcosW)
    · change Q qᵥ ∈ V
      exact hq.symm ▸ hγ
    · exact ordinaryCosetCondition_of_equiv Q.toMulEquiv qᵥ _ V (fun _ => Iff.rfl)
        (hq.symm ▸ hcosG)

end Langlands.TraceFormula
