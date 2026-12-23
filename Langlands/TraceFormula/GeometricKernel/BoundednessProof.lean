import Langlands.TraceFormula.GeometricKernel.Boundedness
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicRationalHeightSummability
import Langlands.Global.ArthurSiegelCosetSum
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.GroupScheme.AffineLinearEmbeddingProof

/-! # Summing the signed relative kernels over rational cosets -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RepresentationGrowth
  Automorphic.GroupSchemeFunctions
open RestrictionSplitCentre (canonicalNormOneProjection exists_canonicalSubgroup_mul_projection)

/-- On a nonzero coset, choose a representative in the set defining the indicator.
Only the product with the indicator needs to be invariant. -/
private theorem activeRepresentative {A : Type} [Group A] (Γ P : Subgroup A)
    (S : Set A) (L : A → ℂ) :
    let W := fun y => ((if ∃ t ∈ (P.subgroupOf Γ).map Γ.subtype, t * y ∈ S
      then (1 : ℤ) else 0 : ℤ) : ℂ) * L y
    (∀ t ∈ P, ∀ y, W (t * y) = W y) →
    ∀ (x : A) (δ : LeftCosetSpace (P.subgroupOf Γ)), W (δ.out.val * x) ≠ 0 →
      ∃ rep : Γ, LeftCosetSpace.mk (P.subgroupOf Γ) rep = δ ∧ rep.val * x ∈ S ∧
        W (δ.out.val * x) = L (rep.val * x) := by
  intro W hinv x δ hδ
  have h : ∃ t ∈ (P.subgroupOf Γ).map Γ.subtype, t * (δ.out.val * x) ∈ S := by
    by_contra hn
    exact hδ (by simp only [W, ite_eq_right hn, Int.cast_zero, zero_mul])
  obtain ⟨_, ⟨t, ht, rfl⟩, hmem⟩ := h
  refine ⟨t * δ.out, ?_, ?_, ?_⟩
  · exact (LeftCosetSpace.mk_subgroup_mul (P.subgroupOf Γ) ⟨t, ht⟩ δ.out).trans
      (Quotient.out_eq δ)
  · rw [Subgroup.coe_mul, mul_assoc]
    exact hmem
  · rw [Subgroup.coe_mul, mul_assoc, ← hinv t.val ht]
    have hone : ∃ a ∈ (P.subgroupOf Γ).map Γ.subtype, a * (t.val * (δ.out.val * x)) ∈ S :=
      ⟨1, Subgroup.one_mem _, by rwa [one_mul]⟩
    simp only [W, ite_eq_left hone, Int.cast_one, one_mul]

/-- A finite family of active cosets needs no height comparison at the original
point. Recenter the family at a translate of minimum height. -/
private theorem cosetBound (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) {N : ℕ}
    (ρ : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hρ : IsClosedSubgroup ρ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (P : Subgroup (rationalSubgroup F G))
      (x : AdelicGroupPoints F G) (R : LeftCosetSpace P → ℂ) (B : ℝ), 0 ≤ B →
      (Function.support R).Finite →
      (∀ δ, R δ ≠ 0 → ∃ rep : rationalSubgroup F G, LeftCosetSpace.mk P rep = δ ∧
        ‖R δ‖ * adelicHeight F G ρ (rep.val * x) ^ m ≤ B) →
      ‖∑' δ, R δ‖ ≤ C * B := by
  obtain ⟨d, hd⟩ := rationalAdelicHeightSummability F G ρ hN hρ
  obtain ⟨m, C, hC, hsum⟩ := siegelCosetSumDecay.{0, 0} F G ρ hN d hd 1 le_rfl 0
  refine ⟨m, C, hC, ?_⟩
  intro P x R B hB hfin hrep
  let J := Function.support R
  have hs : (∑' j : J, R j.val) = ∑' δ, R δ :=
    tsum_subtype_eq_of_support_subset (Set.Subset.refl _)
  rw [← hs]
  let : Fintype J := hfin.fintype
  cases isEmpty_or_nonempty J with
  | inl h =>
    rw [tsum_empty, norm_zero]
    exact mul_nonneg hC hB
  | inr h =>
    choose rep hclass hb using fun j : J => hrep j.val j.property
    let y (j : J) := (rep j).val * x
    obtain ⟨j₀, -, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun j => adelicHeight F G ρ (y j)) Finset.univ_nonempty
    have hq (j : J) : ∃ q, rational F G q = (rep j * (rep j₀)⁻¹).val :=
      (rep j * (rep j₀)⁻¹).property
    choose q hq using hq
    have hinj : Function.Injective q := by
      intro j k e
      have eq : rep j * (rep j₀)⁻¹ = rep k * (rep j₀)⁻¹ := by
        apply Subtype.ext
        rw [← hq, ← hq, e]
      exact Subtype.ext ((hclass j).symm.trans
        ((congrArg (LeftCosetSpace.mk P) (mul_right_cancel eq)).trans (hclass k)))
    let e : J ↪ RationalGroupPoints F G := ⟨q, hinj⟩
    have hshift (j : J) : rational F G (e j) * y j₀ = y j := by
      change rational F G (q j) * y j₀ = y j
      rw [hq, Subgroup.coe_mul, Subgroup.coe_inv]
      simp only [y, mul_assoc, inv_mul_cancel_left]
    have hbound := hsum (y j₀) J e (fun j => R j.val) B hB
      (fun j => by rw [hshift, one_mul]; exact hmin j (Finset.mem_univ _))
      (fun j => by rw [hshift]; exact hb j)
    simpa only [pow_zero, mul_one] using hbound.2

open scoped ENNReal in
/-- Uniform bound on the absolute sum over an arbitrary set of rational cosets.
The pointwise hypothesis need only hold at one representative of each active coset. -/
theorem cosetBound_enorm (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) {N : ℕ}
    (ρ : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hρ : IsClosedSubgroup ρ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (P : Subgroup (rationalSubgroup F G))
      (x : AdelicGroupPoints F G) (R : LeftCosetSpace P → ℂ) (B : ℝ), 0 ≤ B →
      (∀ δ, R δ ≠ 0 → ∃ rep : rationalSubgroup F G, LeftCosetSpace.mk P rep = δ ∧
        ‖R δ‖ * adelicHeight F G ρ (rep.val * x) ^ m ≤ B) →
      ∑' δ, ‖R δ‖ₑ ≤ ENNReal.ofReal (C * B) := by
  obtain ⟨m,C,hC,h⟩ := cosetBound F G ρ hN hρ
  refine ⟨m,C,hC,fun P x R B hB hrep => ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let g (δ : LeftCosetSpace P) : ℂ := if δ ∈ S then (‖R δ‖ : ℂ) else 0
  have hz (δ : LeftCosetSpace P) (hδ : δ ∉ S) : g δ = 0 := ite_eq_right hδ
  have hf : (Function.support g).Finite := S.finite_toSet.subset fun δ hδ =>
    by_contra fun hn => hδ (hz δ hn)
  have hb := h P x g B hB hf (fun δ hδ => by
    have hδ' : δ ∈ S := by_contra fun hn => hδ (hz δ hn)
    obtain ⟨rep,he,hle⟩ := hrep δ (fun he => hδ (by simp [g,he]))
    refine ⟨rep,he,?_⟩
    simpa only [g, hδ', ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_norm] using hle)
  have he : ∑' δ, g δ = ((∑ δ ∈ S, ‖R δ‖ : ℝ) : ℂ) := by
    rw [tsum_eq_sum hz, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun δ hδ => ite_eq_left hδ
  have h0 : 0 ≤ ∑ δ ∈ S, ‖R δ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at hb
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_norm]
    using ENNReal.ofReal_le_ofReal hb

set_option maxHeartbeats 1800000 in
/-- The expansion threshold suffices for a uniform bound on the full adelic group. -/
theorem boundedness : BoundednessStatement := by
  intro hcut hexp hpair hsupp hgrowth hrad hdecay F _ _ G _ _ _ hG T i _ hi ν hν
    D θ hθ b hb K hK hρ C T₁ hC hcover hpart A
  obtain ⟨c, hc⟩ := hexp hcut F G hG T i hi ν hν D θ b K hK hρ C T₁ hC hcover hpart
  refine ⟨c, ?_⟩
  intro p hp ω f s hf hs k hcentral
  obtain ⟨hinv, hexpand⟩ := hc p hp ω f s (fun I => (hs I).2)
  obtain ⟨_, σ, hσ⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  let hsm := hG.smoothDimension_spec
  obtain ⟨N, ρ, hN, hclosed, -⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup σ hσ hsm
    (adelicDifferentialCommutator_of_smooth F G hsm)
  obtain ⟨m, M, hM, hsum⟩ := cosetBound F G ρ hN hclosed
  obtain ⟨B, hB, hdec⟩ := hdecay hpair hsupp hgrowth hrad F G hG T i hi ν hν D θ hθ b hb
    K hK hρ C hC N ρ hN hclosed f hf T₁ p m
  let Qs := (simpleFinset ν hG hi).powerset
  refine ⟨∑ _Q ∈ Qs, M * B, Finset.sum_nonneg (fun _ _ => mul_nonneg hM hB), ?_⟩
  intro x
  let x₁ := canonicalNormOneProjection hG x
  obtain ⟨z, hz⟩ := exists_canonicalSubgroup_mul_projection hG x
  have hk : k x = k x₁.val := (congrArg k hz).trans (hcentral z.val z.property x₁.val)
  obtain ⟨hfin, heq⟩ := hexpand x₁.val
  rw [hk, show k x₁.val = _ from heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro Q hQ
  have hroots : (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    fun _ ha => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp hQ ha)
  let P := parabolic i ν Q
  let Γ := rationalSubgroup F G
  let S := truncatedSiegelSet hG hi D hK hρ C Q T₁ p
  let L := relativeKernel hG hi D b hK hρ Q p ω f s
  let W := fun y => (siegelIndicator hG hi D hK hρ C Q T₁ p y : ℂ) * L y
  let R := fun δ : LeftCosetSpace (P.subgroupOf Γ) => W (δ.out.val * x₁.val)
  refine hsum (P.subgroupOf Γ) x₁.val R B hB (hfin Q hQ) ?_
  intro δ hδ
  obtain ⟨rep, hclass, hmem, hval⟩ := activeRepresentative Γ P S L (hinv Q hQ) x₁.val δ hδ
  refine ⟨rep, hclass, ?_⟩
  have hnorm : rep.val * x₁.val ∈ normOneSubgroup F G :=
    Subgroup.mul_mem _ (rationalSubgroup_le_normOneSubgroup F G rep.property) x₁.property
  rw [show R δ = L (rep.val * x₁.val) from hval]
  exact hdec ω s (fun I => (hs I).1) Q hroots _ hmem hnorm

end Langlands.TraceFormula.GeometricKernel.Adelic
