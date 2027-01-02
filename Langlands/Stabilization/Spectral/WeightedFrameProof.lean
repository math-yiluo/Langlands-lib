import Langlands.Stabilization.Spectral.WeightedFrame
import Langlands.Automorphic.GroupSchemeAdaptedCasimirWithForm

/-! # The inverse tensor of an adapted frame

The signed basis and Cartan involution constructions below follow the
`WithForm` variants of `SignedCartanCasimir`, `AdaptedCasimirAssembly` and
`GroupSchemeAdaptedCasimir`. We retain the real dual basis identity throughout
and index the place family with multiplicity.
-/

noncomputable section
universe u w

set_option autoImplicit false
open scoped Manifold ContDiff TensorProduct Matrix

namespace Langlands.Stabilization.Spectral

section Signed
open Module Langlands.Algebra.SignedCartanCasimir Langlands.Algebra.LieCasimir
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Choose the signed squares and the inverse tensor from the same real basis. -/
private theorem signedFrame
    (B : LinearMap.BilinForm ℝ L) (hsymm : ∀ x y, B x y = B y x)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (s : L →ₗ[ℝ] L) (hs : ∀ x, s (s x) = x) (hBs : ∀ x y, B (s x) (s y) = B x y)
    (hpos : ∀ x, x ≠ 0 → 0 < B x (s x)) :
    ∃ (n : ℕ) (X : Fin n → L) (J : Finset (Fin n)),
      Submodule.span ℝ (Set.range X) = ⊤ ∧ (∀ j ∈ J, s (X j) = -X j) ∧
      IsComplexCasimir B (∑ i, UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] X i) ^ 2 -
        (2 : ℂ) • ∑ j ∈ J, UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] L)
          ((1 : ℂ) ⊗ₜ[ℝ] X j) ^ 2) ∧
      ∀ Y : L, (∑ i, ((if i ∈ J then -1 else 1) * B Y (X i)) • X i) = Y := by
  classical
  -- the two eigenspaces
  let P : Submodule ℝ L := LinearMap.ker (s - LinearMap.id)
  let K : Submodule ℝ L := LinearMap.ker (s + LinearMap.id)
  have hP (x : L) : x ∈ P ↔ s x = x := by
    change (s - LinearMap.id : L →ₗ[ℝ] L) x = 0 ↔ _
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have hK (x : L) : x ∈ K ↔ s x = -x := by
    change (s + LinearMap.id : L →ₗ[ℝ] L) x = 0 ↔ _
    rw [LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  have hPK : IsCompl P K := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxP hxK
      have h1 := (hP x).mp hxP
      have h2 := (hK x).mp hxK
      have h3 : (2 : ℝ) • x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        rw [h2, neg_add_cancel]
      exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = (2 : ℝ)⁻¹ • (x + s x) + (2 : ℝ)⁻¹ • (x - s x) := by
        rw [← smul_add]
        rw [show x + s x + (x - s x) = (2 : ℝ) • x by rw [two_smul]; abel]
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [hx]
      apply Submodule.add_mem_sup
      · rw [hP, map_smul, map_add, hs, add_comm]
      · rw [hK, map_smul, map_sub, hs, ← smul_neg, neg_sub]
  have hposP : ∀ x ∈ P, x ≠ 0 → 0 < B x x := by
    intro x hx hx0
    have := hpos x hx0
    rwa [(hP x).mp hx] at this
  have hposK : ∀ x ∈ K, x ≠ 0 → 0 < (-B) x x := by
    intro x hx hx0
    have := hpos x hx0
    rw [(hK x).mp hx, LinearMap.BilinForm.neg_right] at this
    simpa using this
  have hsymmK : ∀ x y, (-B) x y = (-B) y x := by
    intro x y
    simp only [LinearMap.neg_apply, hsymm x y]
  obtain ⟨p, bP, hbP⟩ := exists_orthonormal_basis_of_pos B hsymm P hposP
  obtain ⟨k, bK, hbK⟩ := exists_orthonormal_basis_of_pos (-B) hsymmK K hposK
  have horth (x y : L) (hx : x ∈ P) (hy : y ∈ K) : B x y = 0 := by
    have h := hBs x y
    rw [(hP x).mp hx, (hK y).mp hy, LinearMap.BilinForm.neg_right] at h
    have h2 : (2 : ℝ) * B x y = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- the adapted basis
  let e : (P × K) ≃ₗ[ℝ] L := Submodule.prodEquivOfIsCompl P K hPK
  let b0 : Basis (Fin p ⊕ Fin k) ℝ L := (bP.prod bK).map e
  have hb0l (i : Fin p) : b0 (Sum.inl i) = (bP i : L) := by
    simp [b0, e, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  have hb0r (i : Fin k) : b0 (Sum.inr i) = (bK i : L) := by
    simp [b0, e, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  let b : Basis (Fin (p + k)) ℝ L := b0.reindex finSumFinEquiv
  let J : Finset (Fin (p + k)) := Finset.univ.filter fun i => (finSumFinEquiv.symm i).isRight
  let ε : Fin (p + k) → ℝ := fun i => if i ∈ J then -1 else 1
  have hJ (σ : Fin p ⊕ Fin k) : finSumFinEquiv σ ∈ J ↔ σ.isRight := by
    simp [J]
  have hb (σ : Fin p ⊕ Fin k) : b (finSumFinEquiv σ) = b0 σ := by
    simp only [b, Basis.reindex_apply, Equiv.symm_apply_apply]
  have hpair (i j : Fin (p + k)) : B (b i) (b j) = if i = j then ε i else 0 := by
    obtain ⟨σ, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨τ, rfl⟩ := finSumFinEquiv.surjective j
    simp only [hb, ε, hJ, finSumFinEquiv.injective.eq_iff]
    rcases σ with σ | σ <;> rcases τ with τ | τ
    · rw [hb0l, hb0l]
      simpa [Sum.inl.injEq] using hbP σ τ
    · rw [hb0l, hb0r, horth _ _ (bP σ).2 (bK τ).2]
      simp
    · rw [hb0r, hb0l, hsymm, horth _ _ (bP τ).2 (bK σ).2]
      simp
    · rw [hb0r, hb0r]
      have := hbK σ τ
      simp only [LinearMap.neg_apply] at this
      by_cases h : σ = τ
      · subst h
        simp only [↓reduceIte] at this
        simp only [↓reduceIte, Sum.isRight_inr]
        linarith
      · rw [ite_eq_right h] at this
        simp only [Sum.inr.injEq, h, ↓reduceIte]
        linarith
  have hε (i : Fin (p + k)) : ε i * ε i = 1 := by
    simp only [ε]
    split_ifs <;> norm_num
  have hB : B.Nondegenerate := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · by_contra hx0
      have h := hpos x hx0
      rw [hx (s x)] at h
      exact lt_irrefl _ h
    · by_contra hy0
      have h := hpos y hy0
      rw [hsymm, hy (s y)] at h
      exact lt_irrefl _ h
  have hdual (i : Fin (p + k)) : B.dualBasis hB b i = ε i • b i := by
    apply (B.dualBasis hB b).repr.injective
    ext j
    rw [Basis.repr_self, LinearMap.BilinForm.dualBasis_repr_apply,
      LinearMap.BilinForm.smul_left, hpair, Finsupp.single_apply]
    by_cases h : i = j
    · subst h
      simp [hε]
    · simp [h]
  -- the Casimir
  let f := realGenerator (L := L)
  have hcas : Langlands.Algebra.LieCasimir.casimirImage B hB b f =
      ∑ i, (if i ∈ J then (-1 : ℂ) else 1) •
        UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] b i) ^ 2 := by
    unfold Langlands.Algebra.LieCasimir.casimirImage
    apply Finset.sum_congr rfl
    intro i _
    rw [hdual, map_smul, realGenerator_apply, mul_smul_comm, pow_two]
    by_cases hi : i ∈ J
    · simp only [ε, hi, ↓reduceIte, neg_one_smul]
    · simp only [ε, hi, ↓reduceIte, one_smul]
  refine ⟨p + k, b, J, b.span_eq, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨σ, rfl⟩ := finSumFinEquiv.surjective j
    have hj' : σ.isRight := (hJ σ).mp hj
    rw [hb]
    rcases σ with σ | σ
    · simp at hj'
    · rw [hb0r]
      exact (hK _).mp (bK σ).2
  · rw [← sum_signed_eq J, ← hcas]
    exact isComplexCasimir_image B hB hInv b
  · intro Y
    refine Eq.trans ?_ ((B.dualBasis hB b).sum_repr Y)
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.BilinForm.dualBasis_repr_apply, hdual, smul_smul, mul_comm]

end Signed

set_option backward.isDefEq.respectTransparency false
open Langlands.Geometry.Manifold.MatrixCoefficientLie
open Langlands.Geometry.Manifold.AdaptedCasimirAssembly

section Assembly
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {G : Type w} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

variable {ι : Type*} [Fintype ι] {𝕜' : ι → Type*} [∀ v, RCLike (𝕜' v)]
  {N' : ι → Type*} [∀ v, Fintype (N' v)] [∀ v, DecidableEq (N' v)]

/-- Apply the signed construction to the matrix trace form and integrate the negative
directions to smooth curves fixed by the involution. -/
private theorem assembleFrame (φ : ∀ v, G →* Matrix (N' v) (N' v) (𝕜' v))
    (hφ : ∀ v a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, 𝕜' v) ∞ (fun g => φ v g a b))
    (θ : G → G) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ) (hθθ : ∀ g, θ (θ g) = g)
    (hθ1 : θ 1 = 1) (hθφ : ∀ v g, φ v (θ g) * (φ v g)ᴴ = 1)
    (hinj : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G,
      (∀ v, matrixDifferential 𝓘(ℝ, E) (φ v) X = 0) → X = 0)
    (K : Set G) (hK : ∀ g, θ g = g → g ∈ K) :
    letI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    letI : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    ∃ (n : ℕ) (X : Fin n → GroupLieAlgebra 𝓘(ℝ, E) G) (J : Finset (Fin n)),
      Submodule.span ℝ (Set.range X) = ⊤ ∧
      (∀ j ∈ J, ∃ c : ℝ → G, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ c ∧ c 0 = 1 ∧ (∀ t : ℝ, c t ∈ K) ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = X j) ∧
      Langlands.Algebra.SignedCartanCasimir.IsComplexCasimir (traceForm (E := E) φ)
        (∑ i, UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)
            ((1 : ℂ) ⊗ₜ[ℝ] X i) ^ 2 -
          (2 : ℂ) • ∑ j ∈ J, UniversalEnvelopingAlgebra.ι ℂ
            (L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ((1 : ℂ) ⊗ₜ[ℝ] X j) ^ 2) ∧
      ∀ Y : GroupLieAlgebra 𝓘(ℝ, E) G,
        (∑ i, ((if i ∈ J then -1 else 1) * traceForm (E := E) φ Y (X i)) • X i) = Y := by
  let : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let D := fun v => matrixDifferential 𝓘(ℝ, E) (φ v)
  let dθ : GroupLieAlgebra 𝓘(ℝ, E) G →L[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ 1
  have hDθ (v : ι) (X : GroupLieAlgebra 𝓘(ℝ, E) G) : D v (dθ X) = -(D v X)ᴴ :=
    matrixDifferential_theta (φ v) (hφ v) θ hθ hθ1 (hθφ v) X
  have hdθdθ (X : GroupLieAlgebra 𝓘(ℝ, E) G) : dθ (dθ X) = X := by
    apply sub_eq_zero.mp
    apply hinj
    intro v
    change D v (dθ (dθ X) - X) = 0
    rw [map_sub, hDθ, hDθ]
    simp
  let s : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G := -(dθ : _ →ₗ[ℝ] _)
  have hs_apply (X : GroupLieAlgebra 𝓘(ℝ, E) G) : s X = -dθ X := rfl
  have hDs (v : ι) (X : GroupLieAlgebra 𝓘(ℝ, E) G) : D v (s X) = (D v X)ᴴ := by
    rw [hs_apply, map_neg, hDθ, neg_neg]
  let B := traceForm (E := E) (G := G) φ
  have hsymm : ∀ X Y, B X Y = B Y X := by
    intro X Y
    simp only [B, traceForm_apply]
    exact Finset.sum_congr rfl fun v _ => by rw [Matrix.trace_mul_comm]
  have hInv : ∀ X Y Z, B ⁅X, Y⁆ Z = B X ⁅Y, Z⁆ := by
    intro X Y Z
    simp only [B, traceForm_apply]
    apply Finset.sum_congr rfl
    intro v _
    rw [matrixDifferential_lie (I := 𝓘(ℝ, E)) (φ v) (hφ v),
      matrixDifferential_lie (I := 𝓘(ℝ, E)) (φ v) (hφ v)]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    set A := matrixDifferential 𝓘(ℝ, E) (φ v) X
    set A' := matrixDifferential 𝓘(ℝ, E) (φ v) Y
    set A'' := matrixDifferential 𝓘(ℝ, E) (φ v) Z
    rw [Matrix.mul_assoc A A' A'', Matrix.mul_assoc A' A A'', Matrix.trace_mul_comm A',
      Matrix.mul_assoc]
  have hs : ∀ X, s (s X) = X := by
    intro X
    rw [hs_apply, hs_apply, map_neg, neg_neg, hdθdθ]
  have hBs : ∀ X Y, B (s X) (s Y) = B X Y := by
    intro X Y
    simp only [B, traceForm_apply]
    apply Finset.sum_congr rfl
    intro v _
    change RCLike.re (Matrix.trace (D v (s X) * D v (s Y))) =
      RCLike.re (Matrix.trace (D v X * D v Y))
    rw [hDs, hDs, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, RCLike.star_def,
      RCLike.conj_re, Matrix.trace_mul_comm]
  have hpos : ∀ X, X ≠ 0 → 0 < B X (s X) := by
    intro X hX
    simp only [B, traceForm_apply]
    have hne : ∃ v, D v X ≠ 0 := by
      by_contra h
      push Not at h
      exact hX (hinj X h)
    obtain ⟨v, hv⟩ := hne
    refine Finset.sum_pos' (fun w _ => ?_) ⟨v, Finset.mem_univ v, ?_⟩
    · change 0 ≤ RCLike.re (Matrix.trace (D w X * D w (s X)))
      rw [hDs, re_trace_mul_conjTranspose]
      positivity
    · change 0 < RCLike.re (Matrix.trace (D v X * D v (s X)))
      rw [hDs]
      exact re_trace_mul_conjTranspose_pos _ hv
  obtain ⟨n, X, J, hspan, hJ, hcent, hdual⟩ :=
    signedFrame B hsymm hInv s hs hBs hpos
  refine ⟨n, X, J, hspan, ?_, hcent, hdual⟩
  intro j hj
  have hfix : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ 1 (X j) = X j := by
    have h := hJ j hj
    rw [hs_apply, neg_inj] at h
    exact h
  obtain ⟨c, hc, hc0, hcfix, hcv⟩ :=
    Langlands.Geometry.Manifold.InvolutionFixedCurve.exists_contMDiff_curve_fixed θ hθ hθθ 1 hθ1 (X j) hfix
  exact ⟨c, hc, hc0, fun t => hK _ (hcfix t), hcv⟩

end Assembly

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open scoped _root_.CategoryTheory.MonObj
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem weightedFrame : WeightedFrameStatement := by
  intro F _ _ G _ _ d n₀ hsmooth hG Kinf hK τ hτ
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.smoothChartedSpace F G v hsmooth
  let := smoothChartedSpace F G hsmooth
  have : IsManifold 𝓘(ℝ, smoothModel F d) ∞ (InfiniteAdelicGroupPoints F G) :=
    smoothIsManifold F G hsmooth
  have : LieGroup 𝓘(ℝ, smoothModel F d) ∞ (InfiniteAdelicGroupPoints F G) :=
    smoothLieGroup F G hsmooth
  have : IsTopologicalGroup (InfiniteAdelicGroupPoints F G) :=
    G.affinePointsIsTopologicalGroup (CommAlgCat.of F (InfiniteAdeleRing F))
  -- the place-wise closed self-adjoint realizations
  have hGv (v : NumberField.InfinitePlace F) :
      IsConnectedReductive (InfinitePlaceGroupPoints.completionBaseChange F G v) :=
    InfinitePlaceGroupPoints.isConnectedReductive_completionBaseChange F G hG v
  let N := fun _ : NumberField.InfinitePlace F => n₀
  have hdata (v : NumberField.InfinitePlace F) :=
    SelfAdjointRealization.exists_starStable_conjugate (hGv v)
      (τ.baseChange (Spec.algebraMap F v.Completion))
      (τ.isClosedSubgroup_baseChange _ hτ)
  choose ρ b hρclosed hρstar hb using hdata
  have hρ (v : NumberField.InfinitePlace F) := And.intro (hρclosed v) (hρstar v)
  let := fun v : NumberField.InfinitePlace F =>
    (InfinitePlaceGroupPoints.completionBaseChange F G v).affinePointsTopologicalSpace
      (CommAlgCat.of v.Completion v.Completion)
  let R : ∀ v, InfinitePlaceGroupPoints F G v →* GL (Fin (N v)) v.Completion := fun v =>
    InfinitePlaceGroupPoints.realizationMatrix F G v (ρ v)
  have hRce (v : NumberField.InfinitePlace F) : Topology.IsClosedEmbedding (R v) :=
    ((ρ v).isClosedEmbedding_affineMatrix (CommAlgCat.of v.Completion v.Completion)
      (hρ v).1).comp
      (InfinitePlaceGroupPoints.completionBaseChangeHomeomorph F G v).toHomeomorph.isClosedEmbedding
  have hRinj (v : NumberField.InfinitePlace F) : Function.Injective (R v) := (hRce v).injective
  have hRrange (v : NumberField.InfinitePlace F) :
      (R v).range = ((ρ v).affineMatrix (CommAlgCat.of v.Completion v.Completion)).range := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨(InfinitePlaceGroupPoints.completionBaseChangeHomeomorph F G v).symm x, ?_⟩
      exact congrArg ((ρ v).affineMatrix (CommAlgCat.of v.Completion v.Completion))
        ((InfinitePlaceGroupPoints.completionBaseChangeHomeomorph F G v).apply_symm_apply x)
  have hRstar := fun v : NumberField.InfinitePlace F =>
    star_mem_range_of_range_eq (R v) _ (hRrange v) (hρstar v)
  have hRpoly := fun v : NumberField.InfinitePlace F =>
    isPolynomiallyDefined_range_of_range_eq (R v) _ (hRrange v)
      (@MatrixRepresentation.affineMatrix_range_isPolynomiallyDefined _ _ _ _ _ _ (ρ v) (hρclosed v)
        v.Completion _ _)
  -- conjugate the compact projections of `Kinf` into the unitary groups
  let Kv : ∀ v : NumberField.InfinitePlace F, Subgroup (GL (Fin (N v)) v.Completion) :=
    fun v => Kinf.map ((R v).comp (atPlace F G v).toMonoidHom)
  have hKv_compact (v : NumberField.InfinitePlace F) :
      IsCompact ((Kv v : Subgroup (GL (Fin (N v)) v.Completion)) : Set (GL (Fin (N v)) v.Completion)) := by
    rw [Subgroup.coe_map]
    exact hK.1.image ((hRce v).continuous.comp (atPlace F G v).continuous)
  have hKv_le (v : NumberField.InfinitePlace F) : Kv v ≤ (R v).range := by
    rintro _ ⟨k, _, rfl⟩
    exact ⟨_, rfl⟩
  have hRclosed (v : NumberField.InfinitePlace F) :
      IsClosed (SetLike.coe (R v).range : Set (GL (Fin (N v)) v.Completion)) := by
    rw [MonoidHom.coe_range]
    exact (hRce v).isClosed_range
  have hconj := fun v : NumberField.InfinitePlace F =>
    Langlands.Group.PolynomialStarCompactConjugacy.exists_conj_unitary (R v).range (Kv v)
      (hRclosed v) (hRpoly v) (hRstar v) (hKv_compact v) (hKv_le v)
  choose a ha hau using hconj
  -- the Cartan involution
  let θv := fun v : NumberField.InfinitePlace F =>
    Langlands.Group.MatrixCartanInvolution.cartan (R v) (hRinj v) (hRstar v) (a v) (ha v)
  let θ : InfiniteAdelicGroupPoints F G → InfiniteAdelicGroupPoints F G :=
    fun g => (completions F G).symm (fun v => θv v (atPlace F G v g))
  have hθat (g : InfiniteAdelicGroupPoints F G) (v : NumberField.InfinitePlace F) :
      atPlace F G v (θ g) = θv v (atPlace F G v g) := by
    rw [← completions_apply]
    simp only [θ, ContinuousMulEquiv.apply_symm_apply]
  have hext (g g' : InfiniteAdelicGroupPoints F G)
      (h : ∀ v, atPlace F G v g = atPlace F G v g') : g = g' :=
    (completions F G).injective (funext h)
  have hθθ (g : InfiniteAdelicGroupPoints F G) : θ (θ g) = g :=
    hext _ _ fun v => by
      rw [hθat, hθat]
      exact Langlands.Group.MatrixCartanInvolution.cartan_cartan _ _ _ _ _ _
  have hθ1 : θ 1 = 1 :=
    hext _ _ fun v => by
      rw [hθat, map_one]
      exact Langlands.Group.MatrixCartanInvolution.cartan_one _ _ _ _ _
  -- smoothness of the realization entries
  have hplace (v : NumberField.InfinitePlace F) :
      ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, Fin d → v.Completion) ∞ (atPlace F G v) :=
    (contMDiff_iff_places F G 𝓘(ℝ, smoothModel F d) hsmooth id).mp contMDiff_id v
  have hentry (v : NumberField.InfinitePlace F) (i j : Fin (N v)) :
      ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, v.Completion) ∞
        (fun g => (R v (atPlace F G v g)).val i j) :=
    (InfinitePlaceGroupPoints.contMDiff_iff_realizationMatrix F G v 𝓘(ℝ, smoothModel F d)
      hsmooth (ρ v) (hρclosed v) (atPlace F G v)).mp (hplace v) i j
  -- the conjugated matrix representations
  let φ := fun v : NumberField.InfinitePlace F =>
    (Units.coeHom _).comp ((MulAut.conj (a v)⁻¹).toMonoidHom.comp
      ((R v).comp (atPlace F G v).toMonoidHom))
  have hφ_apply (v : NumberField.InfinitePlace F) (g : InfiniteAdelicGroupPoints F G) :
      φ v g = ((a v)⁻¹ * R v (atPlace F G v g) * a v).val := by
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      Units.coeHom_apply]
    rfl
  have hφsm (v : NumberField.InfinitePlace F) (i j : Fin (N v)) :
      ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, v.Completion) ∞ (fun g => φ v g i j) := by
    have h := contMDiff_mul_entries (hentry v) ((a v)⁻¹).val (a v).val i j
    convert h using 2 with g
    rw [hφ_apply, Units.val_mul, Units.val_mul]
  have hθsm : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, smoothModel F d) ∞ θ := by
    apply (contMDiff_iff_places F G 𝓘(ℝ, smoothModel F d) hsmooth θ).mpr
    intro v
    apply (InfinitePlaceGroupPoints.contMDiff_iff_realizationMatrix F G v 𝓘(ℝ, smoothModel F d)
      hsmooth (ρ v) (hρclosed v) (fun g => atPlace F G v (θ g))).mpr
    intro i j
    have hinvent (k l : Fin (N v)) : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, v.Completion) ∞
        (fun g => (R v (atPlace F G v g)⁻¹).val k l) := by
      have h := (hentry v k l).comp (contMDiff_inv 𝓘(ℝ, smoothModel F d) ∞)
      convert h using 2 with g
      simp only [Function.comp_apply, map_inv]
    have h := contMDiff_cartan_entries (R v) (hRinj v) (hRstar v) (a v) (ha v)
      (f := atPlace F G v) hinvent i j
    convert h using 2 with g
    rw [hθat]
  -- joint injectivity of the differentials
  have hinj : ∀ X : GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G),
      (∀ v, Langlands.Geometry.Manifold.MatrixCoefficientLie.matrixDifferential
        𝓘(ℝ, smoothModel F d) (φ v) X = 0) → X = 0 := by
    intro X hX
    apply eq_zero_of_zeroDeriv_realization F G hsmooth ρ hρclosed X
    intro v i j
    have hφZ (k l : Fin (N v)) :
        Langlands.Geometry.Manifold.ZeroDirectionalDerivative.ZeroDeriv X
          (fun g => φ v g k l) := by
      refine ⟨mfderiv 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, v.Completion) (fun g => φ v g k l) 1,
        ((hφsm v k l).mdifferentiableAt (by simp)).hasMFDerivAt, ?_⟩
      have h := congrArg (fun m => m k l) (hX v)
      exact h
    have hsum : Langlands.Geometry.Manifold.ZeroDirectionalDerivative.ZeroDeriv X
        (fun g => ∑ l, ∑ k, (a v).val i k * φ v g k l * ((a v)⁻¹).val l j) :=
      Langlands.Geometry.Manifold.ZeroDirectionalDerivative.zeroDeriv_finset_sum _
        fun l _ => Langlands.Geometry.Manifold.ZeroDirectionalDerivative.zeroDeriv_finset_sum _
          fun k _ =>
            ((Langlands.Geometry.Manifold.ZeroDirectionalDerivative.zeroDeriv_const _).mul
              (hφZ k l)).mul
              (Langlands.Geometry.Manifold.ZeroDirectionalDerivative.zeroDeriv_const _)
    refine hsum.congr (Filter.Eventually.of_forall fun g => ?_)
    have hR : (R v (atPlace F G v g)).val =
        (a v).val * φ v g * ((a v)⁻¹).val := by
      rw [hφ_apply, ← Units.val_mul, ← Units.val_mul]
      congr 1
      group
    show _ = (R v (atPlace F G v g)).val i j
    rw [hR]
    simp only [Matrix.mul_apply, Finset.sum_mul]
  -- the fixed points of the involution lie in `Kinf`
  let L : Subgroup (InfiniteAdelicGroupPoints F G) := ⨅ v : NumberField.InfinitePlace F,
    (Langlands.Group.MatrixCartanInvolution.cartanUnitary (R v) (a v)).comap
      (atPlace F G v).toMonoidHom
  have hmemL (g : InfiniteAdelicGroupPoints F G) :
      g ∈ L ↔ ∀ v, atPlace F G v g ∈
        Langlands.Group.MatrixCartanInvolution.cartanUnitary (R v) (a v) := by
    simp only [L, Subgroup.mem_iInf, Subgroup.mem_comap]
    rfl
  have hLset : (L : Set (InfiniteAdelicGroupPoints F G)) = (completions F G) ⁻¹'
      (Set.univ.pi fun v => (Langlands.Group.MatrixCartanInvolution.cartanUnitary (R v) (a v) :
        Set (InfinitePlaceGroupPoints F G v))) := by
    ext g
    rw [SetLike.mem_coe, hmemL, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  have hLc : IsCompact (L : Set (InfiniteAdelicGroupPoints F G)) := by
    rw [hLset]
    exact (completions F G).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun v =>
        Langlands.Group.MatrixCartanInvolution.isCompact_cartanUnitary (R v) (a v) (hRce v))
  have hle : Kinf ≤ L := by
    intro k hk
    rw [hmemL]
    intro v
    exact (Langlands.Group.MatrixCartanInvolution.mem_cartanUnitary_iff (R v) (a v) _).mpr
      (hau v _ ⟨k, hk, rfl⟩)
  have hLK : L = Kinf := hK.2 L hLc hle
  have hKfix (g : InfiniteAdelicGroupPoints F G) (hg : θ g = g) :
      g ∈ (Kinf : Set (InfiniteAdelicGroupPoints F G)) := by
    rw [SetLike.mem_coe, ← hLK, hmemL]
    intro v
    apply Langlands.Group.MatrixCartanInvolution.mem_cartanUnitary_of_cartan_eq (R v) (hRinj v)
      (hRstar v) (a v) (ha v)
    have h := hθat g v
    rw [hg] at h
    exact h.symm
  -- The trace over ℝ counts a real place once and a complex place twice.
  let Places := Σ v : NumberField.InfinitePlace F, Fin v.mult
  obtain ⟨n, X, J, hspan, hcurve, hcent, hdual⟩ :=
    assembleFrame (E := smoothModel F d) (G := InfiniteAdelicGroupPoints F G)
      (𝕜' := fun v : Places => v.1.Completion) (N' := fun v => Fin (N v.1))
      (fun v => φ v.1) (fun v => hφsm v.1) θ hθsm hθθ hθ1
      (fun ⟨v, _⟩ g => by
        rw [hφ_apply, hφ_apply, hθat]
        exact Langlands.Group.MatrixCartanInvolution.val_conj_cartan_mul_conjTranspose (R v)
          (hRinj v) (hRstar v) (a v) (ha v) (atPlace F G v g))
      (fun Y h => hinj Y fun v => h ⟨v, ⟨0, NumberField.InfinitePlace.mult_pos⟩⟩)
      (Kinf : Set (InfiniteAdelicGroupPoints F G)) hKfix
  refine ⟨n, X, J, ⟨hspan, hcurve, hcent.1⟩, ?_⟩
  -- Compare the form of the repeated family with the original embedding.
  intro Y
  refine Eq.trans ?_ (hdual Y)
  apply Finset.sum_congr rfl
  intro i _
  suffices heq : weightedTangentPairing hsmooth τ Y (X i) =
      traceForm (E := smoothModel F d) (𝕜' := fun v : Places => v.1.Completion)
        (N' := fun v => Fin (N v.1)) (fun v => φ v.1) Y (X i) by rw [heq]
  unfold weightedTangentPairing
  rw [algebraTrace_infiniteAdeleRing, traceForm_apply, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  change _ = ∑ _ : Fin v.mult, RCLike.re (Matrix.trace
    (matrixDifferential 𝓘(ℝ, smoothModel F d) (φ v) Y *
      matrixDifferential 𝓘(ℝ, smoothModel F d) (φ v) (X i)))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply congrArg ((v.mult : ℝ) * ·)
  apply congrArg RCLike.re
  let p := Pi.evalRingHom (fun w : NumberField.InfinitePlace F => w.Completion) v
  change p (Matrix.trace (adelicTangentMatrix F hsmooth τ Y *
    adelicTangentMatrix F hsmooth τ (X i))) = _
  rw [AddMonoidHom.map_trace, Matrix.map_mul, ← matrixDifferential_placeMatrix F hsmooth τ v Y,
    ← matrixDifferential_placeMatrix F hsmooth τ v (X i)]
  symm
  have hf (i j : Fin n₀) : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, v.Completion) ∞
      (fun g => placeMatrix F G τ v g i j) := by
    simp_rw [placeMatrix_apply]
    exact contMDiff_placePointValue F G hsmooth v _
  apply trace_matrixDifferential_conj hf ((a v)⁻¹ * b v)
  intro g
  have hRg : R v (atPlace F G v g) =
      b v * τ.affineMatrix (CommAlgCat.of F v.Completion) (atPlace F G v g) * (b v)⁻¹ := by
    unfold R InfinitePlaceGroupPoints.realizationMatrix
    rw [MonoidHom.comp_apply, hb]
    rw [MulEquiv.coe_toMonoidHom,
      MatrixRepresentation.baseChange_affineMatrix_affinePointsBaseChangeMulEquiv]
  rw [hφ_apply, hRg]
  change _ = (((a v)⁻¹ * b v) * τ.affineMatrix (CommAlgCat.of F v.Completion)
    (atPlace F G v g) * ((a v)⁻¹ * b v)⁻¹).val
  congr 1
  group

end Langlands.Stabilization.Spectral
