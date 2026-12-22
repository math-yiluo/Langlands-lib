import Langlands.TraceFormula.GeometricKernel.GLTwoOscillation
import Langlands.Automorphic.CuspidalL2.Decay
import Langlands.Automorphic.GeneralLinearConstantTermComparison
import Langlands.TraceFormula.GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank
import Langlands.Global.ArchimedeanEnvelopingSupportProof
import Langlands.Global.ArchimedeanBlockCutContraction

/-! # Variation under radical translation on the split GL₂ cusp: proof -/

noncomputable section
universe u
open scoped Classical
open NumberField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArchimedeanGL

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

/-- **Uniform first-order variation along conjugated block unipotents.** For a smooth
compactly supported function `f` on the infinite adelic group and compact sets `Q` of
conjugators and `𝒵` of blocks, the right translate of `f` by `q⁻¹ u(sZ) q` differs from `f`
by at most `M s` for `0 ≤ s ≤ 1`, uniformly in the point, `q ∈ Q` and `Z ∈ 𝒵`. -/
theorem exists_norm_sub_conj_blockUnipotent_le {a b : ℕ} (h : a + b = n)
    (f : SmoothCompactKernel K n) {Q : Set (InfiniteAdelicGL K n)} (hQ : IsCompact Q)
    {𝒵 : Set (Matrix (Fin a) (Fin b) (InfiniteAdeles K))} (h𝒵 : IsCompact 𝒵) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : InfiniteAdelicGL K n, ∀ q ∈ Q, ∀ Z ∈ 𝒵,
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖f.val.val (x * (q⁻¹ * GeneralLinear.blockUnipotent h
            (PositiveRealIdeles.infiniteRealEmbedding K s • Z) * q)) - f.val.val x‖ ≤ M * s := by
  -- Bounds for the basis derivatives.
  have hder : ∀ k, ∃ C : ℝ, ∀ y, ‖(smoothDifferential K n (lieDirection K n k) f.val).val y‖ ≤ C :=
    fun k => (ArchimedeanGL.continuous K n _).bounded_above_of_compact_support
      (IsCompact.of_isClosed_subset f.property (isClosed_tsupport _)
        (tsupport_smoothDifferential_subset K n _ _))
  choose C hC using hder
  -- Bound for the coefficients of the conjugated direction.
  obtain ⟨B, hB⟩ := (hQ.prod h𝒵).exists_bound_of_continuousOn
    (f := fun p : InfiniteAdelicGL K n × Matrix (Fin a) (Fin b) (InfiniteAdeles K) =>
      ∑ k, |(lieBasis K n).coord k (conjNilpotent h p.1 p.2)|)
    (Continuous.continuousOn (continuous_finsetSum _ fun k _ =>
      (((lieBasis K n).coord k).continuous_of_finiteDimensional.comp
        (continuous_conjNilpotent h)).abs))
  refine ⟨max B 0 * ∑ k, max (C k) 0, mul_nonneg (le_max_right _ _)
    (Finset.sum_nonneg fun k _ => le_max_right _ _), ?_⟩
  intro x q hq Z hZ s hs
  set Zm := conjNilpotent h q (PositiveRealIdeles.infiniteRealEmbedding K s • Z) with hZm
  have hZ2 : (realLieAlgebraToMatrix K n) ((realLieAlgebraToMatrix K n).symm Zm) *
      (realLieAlgebraToMatrix K n) ((realLieAlgebraToMatrix K n).symm Zm) = 0 := by
    rw [LinearEquiv.apply_symm_apply]
    exact conjNilpotent_mul_self h q _
  have hcoef : ∑ k, |(lieBasis K n).repr Zm k| ≤ s * max B 0 := by
    have hsm : Zm = s • conjNilpotent h q Z := by rw [hZm, conjNilpotent_smul]
    have hb := hB (q, Z) ⟨hq, hZ⟩
    simp only [Module.Basis.coord_apply] at hb
    rw [hsm]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs.1,
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (((Real.le_norm_self _).trans hb).trans (le_max_left _ _))
      hs.1
  have hmvt := norm_sub_le_of_squareZero f.val x ((realLieAlgebraToMatrix K n).symm Zm) hZ2
    (s * max B 0 * ∑ k, max (C k) 0) (by
      intro t _
      rw [smoothDifferential_val_eq_sum]
      have hterm : ∀ k, ‖(smoothDifferential K n (lieDirection K n k) f.val).val
          (x * squareZeroElement
            (t • (realLieAlgebraToMatrix K n) ((realLieAlgebraToMatrix K n).symm Zm))
            (smul_mul_smul_eq_zero hZ2 t))‖ ≤ max (C k) 0 :=
        fun k => (hC k _).trans (le_max_left _ _)
      calc _ ≤ ∑ k, ‖((lieBasis K n).repr Zm k : ℂ) *
              (smoothDifferential K n (lieDirection K n k) f.val).val
                (x * squareZeroElement
                  (t • (realLieAlgebraToMatrix K n) ((realLieAlgebraToMatrix K n).symm Zm))
                  (smul_mul_smul_eq_zero hZ2 t))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k, |(lieBasis K n).repr Zm k| * ∑ j, max (C j) 0 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((hterm k).trans
              (Finset.single_le_sum (fun j _ => le_max_right (C j) 0) (Finset.mem_univ k)))
              (abs_nonneg _)
        _ = (∑ k, |(lieBasis K n).repr Zm k|) * ∑ j, max (C j) 0 := by rw [Finset.sum_mul]
        _ ≤ s * max B 0 * ∑ k, max (C k) 0 :=
            mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun j _ => le_max_right _ _))
  have hpt : x * squareZeroElement
      ((realLieAlgebraToMatrix K n) ((realLieAlgebraToMatrix K n).symm Zm)) hZ2 =
      x * (q⁻¹ * GeneralLinear.blockUnipotent h
        (PositiveRealIdeles.infiniteRealEmbedding K s • Z) * q) := by
    rw [squareZeroElement_eq_conj h q _ _ hZ2 (by rw [LinearEquiv.apply_symm_apply])]
  rw [hpt] at hmvt
  refine hmvt.trans (le_of_eq ?_)
  ring

end Langlands.Global.ArchimedeanGL

namespace Langlands.TraceFormula

open Langlands.Global

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

/-- **Level and uniform archimedean variation of a compact smooth adelic test.** A test in the
span of tensors is right invariant under an open subgroup of the finite adelic group, and its
right translates by archimedean conjugates `q⁻¹ u(sZ) q` differ from it by at most `M s` for
`0 ≤ s ≤ 1`, uniformly on compact sets of `q` and `Z`. -/
theorem CompactSmoothAdelicGLTest.exists_level_uniform_conj_blockUnipotent {a b : ℕ}
    (h : a + b = n) (φ : CompactSmoothAdelicGLTest K n) :
    ∃ L : OpenSubgroup (FiniteAdelicGL K n),
      (∀ g, ∀ ℓ ∈ L, φ.val (g * AdelicGL.ofFinite K n ℓ) = φ.val g) ∧
      ∀ (Q : Set (InfiniteAdelicGL K n)), IsCompact Q →
      ∀ (𝒵 : Set (Matrix (Fin a) (Fin b) (InfiniteAdeles K))), IsCompact 𝒵 →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ g : AdelicGL K n, ∀ q ∈ Q, ∀ Z ∈ 𝒵, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖φ.val (g * AdelicGL.ofInfinite K n (q⁻¹ * GeneralLinear.blockUnipotent h
            (PositiveRealIdeles.infiniteRealEmbedding K s • Z) * q)) - φ.val g‖ ≤ M * s := by
  apply Submodule.span_induction (p := fun F _ => ∃ L : OpenSubgroup (FiniteAdelicGL K n),
      (∀ g, ∀ ℓ ∈ L, F (g * AdelicGL.ofFinite K n ℓ) = F g) ∧
      ∀ (Q : Set (InfiniteAdelicGL K n)), IsCompact Q →
      ∀ (𝒵 : Set (Matrix (Fin a) (Fin b) (InfiniteAdeles K))), IsCompact 𝒵 →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ g : AdelicGL K n, ∀ q ∈ Q, ∀ Z ∈ 𝒵, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖F (g * AdelicGL.ofInfinite K n (q⁻¹ * GeneralLinear.blockUnipotent h
            (PositiveRealIdeles.infiniteRealEmbedding K s • Z) * q)) - F g‖ ≤ M * s)
    _ _ _ _ φ.property
  · rintro _ ⟨α, β, rfl⟩
    obtain ⟨L, hL⟩ := CompactFiniteGLTest.exists_openSubgroup_biInvariant K n β
    refine ⟨L, fun g ℓ hℓ => ?_, fun Q hQ 𝒵 h𝒵 => ?_⟩
    · rw [(adelicTestTensor_ofFinite_mul K n α β ℓ g).2, (hL ℓ hℓ _).2]
      rfl
    · obtain ⟨Cb, hCb⟩ := β.val.continuous.bounded_above_of_compact_support β.property
      obtain ⟨Ma, hMa0, hMa⟩ := ArchimedeanGL.exists_norm_sub_conj_blockUnipotent_le h α hQ h𝒵
      refine ⟨Ma * max Cb 0, mul_nonneg hMa0 (le_max_right _ _), ?_⟩
      intro g q hq Z hZ s hs
      have hsplit : ∀ X : InfiniteAdelicGL K n,
          adelicTestTensor K n α β (g * AdelicGL.ofInfinite K n X) =
            α.val.val (AdelicGL.infinite K n g * X) * β.val (AdelicGL.finite K n g) := by
        intro X
        change ArchimedeanGL.kernelToContinuousMap K n α (AdelicGL.infinite K n _) *
          β.val (AdelicGL.finite K n _) = _
        rw [map_mul (AdelicGL.infinite K n), map_mul (AdelicGL.finite K n),
          AdelicGL.infinite_ofInfinite, AdelicGL.finite_ofInfinite, mul_one,
          ArchimedeanGL.kernelToContinuousMap_apply]
      have hg : adelicTestTensor K n α β g =
          α.val.val (AdelicGL.infinite K n g) * β.val (AdelicGL.finite K n g) := rfl
      rw [hsplit, hg, ← sub_mul, norm_mul]
      calc _ ≤ (Ma * s) * max Cb 0 :=
            mul_le_mul (hMa _ q hq Z hZ s hs) ((hCb _).trans (le_max_left _ _))
              (norm_nonneg _) (mul_nonneg hMa0 hs.1)
        _ = Ma * max Cb 0 * s := by ring
  · refine ⟨⊤, fun g ℓ _ => rfl, fun Q _ 𝒵 _ => ⟨0, le_rfl, fun g q _ Z _ s _ => ?_⟩⟩
    simp
  · rintro F G - - ⟨L₁, hL₁, hM₁⟩ ⟨L₂, hL₂, hM₂⟩
    refine ⟨L₁ ⊓ L₂, fun g ℓ hℓ => ?_, fun Q hQ 𝒵 h𝒵 => ?_⟩
    · simp only [Pi.add_apply]
      rw [hL₁ g ℓ (OpenSubgroup.mem_inf.mp hℓ).1, hL₂ g ℓ (OpenSubgroup.mem_inf.mp hℓ).2]
    · obtain ⟨M₁, hM₁0, hM₁⟩ := hM₁ Q hQ 𝒵 h𝒵
      obtain ⟨M₂, hM₂0, hM₂⟩ := hM₂ Q hQ 𝒵 h𝒵
      refine ⟨M₁ + M₂, add_nonneg hM₁0 hM₂0, fun g q hq Z hZ s hs => ?_⟩
      simp only [Pi.add_apply]
      rw [add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hM₁ g q hq Z hZ s hs) (hM₂ g q hq Z hZ s hs))
  · rintro c F - ⟨L, hL, hM⟩
    refine ⟨L, fun g ℓ hℓ => ?_, fun Q hQ 𝒵 h𝒵 => ?_⟩
    · simp only [Pi.smul_apply]
      rw [hL g ℓ hℓ]
    · obtain ⟨M, hM0, hM⟩ := hM Q hQ 𝒵 h𝒵
      refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg _) hM0, fun g q hq Z hZ s hs => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hM g q hq Z hZ s hs) (norm_nonneg c)).trans
        (le_of_eq (by ring))

end Langlands.TraceFormula

namespace Langlands.GeneralLinear

variable {R : Type*} [CommRing R]

/-- The entries of the `(1, 1)` block unipotent in `GL₂`. -/
theorem blockUnipotent_one_one_apply (Y : Matrix (Fin 1) (Fin 1) R) (i j : Fin 2) :
    (blockUnipotent (rfl : 1 + 1 = 2) Y : Matrix (Fin 2) (Fin 2) R) i j =
      !![1, Y 0 0; 0, 1] i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Conjugating the upper unipotent of `GL₂` by an upper triangular matrix `B` rescales its
entry by `B₀₀⁻¹ B₁₁`. -/
theorem inv_mul_blockUnipotent_mul_of_upper (B : GeneralLinear 2 R)
    (hB : (B : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) (Y : Matrix (Fin 1) (Fin 1) R) :
    B⁻¹ * blockUnipotent (rfl : 1 + 1 = 2) Y * B =
      blockUnipotent (rfl : 1 + 1 = 2) (Matrix.of fun _ _ =>
        ((B⁻¹ : GeneralLinear 2 R) : Matrix (Fin 2) (Fin 2) R) 0 0 * Y 0 0 *
          (B : Matrix (Fin 2) (Fin 2) R) 1 1) := by
  have h1 : ((B⁻¹ : GeneralLinear 2 R) : Matrix (Fin 2) (Fin 2) R) 0 0 *
      (B : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) B.inv_mul
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hB, mul_zero, add_zero,
      Matrix.one_apply_eq] at this
    exact this
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Matrix.coe_units_inv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      blockUnipotent_one_one_apply, hB]
  linear_combination (-(Y 0 0 * (B : Matrix (Fin 2) (Fin 2) R) 1 1)) * h1

end Langlands.GeneralLinear

namespace Langlands.Global

variable {K : Type u} [Field K] [NumberField K]

/-- The infinite projection of the positive diagonal is the archimedean torus element. -/
theorem PrimitiveAdelicHeight.infinite_positiveDiagonal {r : ℕ} (x : Fin r → ℝ) :
    AdelicGL.infinite K r (PrimitiveAdelicHeight.positiveDiagonal K r (Multiplicative.ofAdd x)) =
      torInf K r x := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [AdelicGL.infinite_apply, torInf_val]
  change (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
    (fun i => PositiveRealIdeles.full K (PositiveRealTorus.expUnit (x i))) i j).1 = _
  rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
    rfl

/-- The positive diagonal is purely archimedean. -/
theorem PrimitiveAdelicHeight.positiveDiagonal_eq_ofInfinite {r : ℕ} (x : Fin r → ℝ) :
    PrimitiveAdelicHeight.positiveDiagonal K r (Multiplicative.ofAdd x) =
      AdelicGL.ofInfinite K r (torInf K r x) := by
  conv_lhs => rw [AdelicGL.eq_ofInfinite_mul_ofFinite K r
    (PrimitiveAdelicHeight.positiveDiagonal K r (Multiplicative.ofAdd x))]
  rw [PrimitiveAdelicHeight.infinite_positiveDiagonal, PrimitiveAdelicHeight.finite_positiveDiagonal,
    map_one, mul_one]

omit [NumberField K] in
/-- Conjugation by the torus element with logarithms `(u/2, -u/2)` scales the upper unipotent
entry of `GL₂` by `e^{-u}`. -/
theorem torInf_ray_inv_mul_blockUnipotent_mul (u : ℝ) (Z : Matrix (Fin 1) (Fin 1) (InfiniteAdeles K)) :
    (torInf K 2 (fun j : Fin 2 => if j = 0 then u / 2 else -(u / 2)))⁻¹ *
        GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2) Z *
        torInf K 2 (fun j : Fin 2 => if j = 0 then u / 2 else -(u / 2)) =
      GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2)
        (PositiveRealIdeles.infiniteRealEmbedding K (Real.exp (-u)) • Z) := by
  rw [torInf_inv_mul_blockUnipotent_mul]
  congr 1
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have he1 : (finSumFinEquiv.trans (finCongr (rfl : 1 + 1 = 2))) (Sum.inr (0 : Fin 1)) =
      (1 : Fin 2) := rfl
  have he0 : (finSumFinEquiv.trans (finCongr (rfl : 1 + 1 = 2))) (Sum.inl (0 : Fin 1)) =
      (0 : Fin 2) := rfl
  simp only [he1, he0]
  congr 3
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
  ring

/-- **Conjugating the radical into the Siegel position.** For `A` upper triangular, the conjugate
of `u(Y)` by `A · ray(u) · k` has archimedean part `k∞⁻¹ u(e^{-u} A∞,₀₀⁻¹ Y∞ A∞,₁₁) k∞` and
finite part `(A_f k_f)⁻¹ u(Y_f) (A_f k_f)`. -/
theorem conj_blockUnipotent_ray (A Kk : AdelicGL K 2)
    (hA : (A : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0) (u : ℝ)
    (Y : Matrix (Fin 1) (Fin 1) (Adeles K)) :
    (A * PrimitiveAdelicHeight.positiveDiagonal K 2
        (Multiplicative.ofAdd (fun j : Fin 2 => if j = 0 then u / 2 else -(u / 2))) * Kk)⁻¹ *
        GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2) Y *
        (A * PrimitiveAdelicHeight.positiveDiagonal K 2
          (Multiplicative.ofAdd (fun j : Fin 2 => if j = 0 then u / 2 else -(u / 2))) * Kk) =
      AdelicGL.ofInfinite K 2 ((AdelicGL.infinite K 2 Kk)⁻¹ *
          GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2)
            (PositiveRealIdeles.infiniteRealEmbedding K (Real.exp (-u)) •
              Matrix.of fun _ _ =>
                (((AdelicGL.infinite K 2 A)⁻¹ : InfiniteAdelicGL K 2) :
                  Matrix (Fin 2) (Fin 2) (InfiniteAdeles K)) 0 0 *
                (Y 0 0).1 *
                ((AdelicGL.infinite K 2 A : InfiniteAdelicGL K 2) :
                  Matrix (Fin 2) (Fin 2) (InfiniteAdeles K)) 1 1) *
          AdelicGL.infinite K 2 Kk) *
        AdelicGL.ofFinite K 2 ((AdelicGL.finite K 2 (A * Kk))⁻¹ *
          GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2)
            (Y.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles K))) *
          AdelicGL.finite K 2 (A * Kk)) := by
  have hAi : ((AdelicGL.infinite K 2 A : InfiniteAdelicGL K 2) :
      Matrix (Fin 2) (Fin 2) (InfiniteAdeles K)) 1 0 = 0 := by
    rw [AdelicGL.infinite_apply, hA]
    rfl
  rw [AdelicGL.blockUnipotent_eq K 2 rfl Y, PrimitiveAdelicHeight.positiveDiagonal_eq_ofInfinite]
  refine AdelicGL.ext_infinite_finite K 2 ?_ ?_
  · simp only [map_mul, map_inv, AdelicGL.infinite_ofInfinite, AdelicGL.infinite_ofFinite,
      mul_one, inv_one]
    rw [show ∀ a t k U : InfiniteAdelicGL K 2,
        (a * t * k)⁻¹ * U * (a * t * k) = k⁻¹ * (t⁻¹ * (a⁻¹ * U * a) * t) * k by
      intro a t k U; group,
      GeneralLinear.inv_mul_blockUnipotent_mul_of_upper _ hAi,
      torInf_ray_inv_mul_blockUnipotent_mul]
    rfl
  · simp only [map_mul, map_inv, AdelicGL.finite_ofInfinite, AdelicGL.finite_ofFinite,
      mul_one, one_mul, inv_one]

end Langlands.Global

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Pointwise CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open Global GroupScheme

/-- **Uniform variation of the central average.** Given the central averaging statement, for
compact `S` and `H` there is a constant `μB` such that for every continuous `f` supported in
`S`, every `w ∈ H` and every bound `ε` for the variation of `f` under right translation by `w`,
the central average varies by at most `ε μB` under right translation by `w`. The constant is the
measure of a compact set of central elements that carries every relevant integrand. -/
theorem exists_norm_centralAverage_mul_sub_le (hc : CentralAverageStatement)
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {S : Set (AdelicGroupPoints F G)} (hS : IsCompact S)
    {H : Set (AdelicGroupPoints F G)} (hH : IsCompact H) :
    ∃ μB : ℝ, 0 ≤ μB ∧ ∀ f : AdelicGroupPoints F G → ℂ, Continuous f →
      Function.support f ⊆ S → ∀ g : AdelicGroupPoints F G, ∀ w ∈ H, ∀ ε : ℝ,
        (∀ x, ‖f (x * w) - f x‖ ≤ ε) →
        ‖centralAverage (RestrictionSplitCentre.canonicalSubgroup F G)
              (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG) f (g * w) -
            centralAverage (RestrictionSplitCentre.canonicalSubgroup F G)
              (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG) f g‖ ≤ ε * μB := by
  obtain ⟨hmult, -, hav⟩ := hc hG S hS
  set S' : Set (AdelicGroupPoints F G) := S ∪ S * H⁻¹ with hS'
  have hS'c : IsCompact S' := hS.union (hS.mul hH.inv)
  set D' : Set (AdelicGroupPoints F G) := S' ∪ S' * H with hD'
  have hD'c : IsCompact D' := hS'c.union (hS'c.mul hH)
  obtain ⟨B, hB, hBmem⟩ := hmult D' hD'c
  refine ⟨(RestrictionSplitCentre.positiveCentreHaarMeasure F G hG).real B,
    measureReal_nonneg, ?_⟩
  intro f hf hsupp g w hw ε hε
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 1)
  obtain ⟨hint, hkt, hsupp₁, -⟩ := hav f hf hsupp
  by_cases hg : ∃ a : RestrictionSplitCentre.canonicalSubgroup F G, ∃ c ∈ S', g = a.val * c
  · obtain ⟨a, c, hc', rfl⟩ := hg
    rw [mul_assoc, hkt.character a (c * w), hkt.character a c]
    simp only [MonoidHom.one_apply, inv_one, Circle.coe_one, one_mul]
    unfold centralAverage
    rw [← integral_sub (hint (c * w)) (hint c)]
    have hzero : ∀ z ∉ B, f (z.val * (c * w)) - f (z.val * c) = 0 := by
      intro z hz
      have h1 : f (z.val * (c * w)) = 0 := by
        by_contra hne
        exact hz (hBmem (c * w) (Or.inr ⟨c, hc', w, hw, rfl⟩) z (hsupp hne))
      have h2 : f (z.val * c) = 0 := by
        by_contra hne
        exact hz (hBmem c (Or.inl hc') z (hsupp hne))
      rw [h1, h2, sub_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine norm_setIntegral_le_of_norm_le_const hB.measure_lt_top (fun z _ => ?_)
    rw [← mul_assoc]
    exact hε _
  · have h1 : centralAverage (RestrictionSplitCentre.canonicalSubgroup F G)
        (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG) f g = 0 := by
      by_contra hne
      obtain ⟨z, c, hc', rfl⟩ := hsupp₁ g hne
      exact hg ⟨z, c, Or.inl hc', rfl⟩
    have h2 : centralAverage (RestrictionSplitCentre.canonicalSubgroup F G)
        (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG) f (g * w) = 0 := by
      by_contra hne
      obtain ⟨z, c, hc', hgw⟩ := hsupp₁ _ hne
      refine hg ⟨z, c * w⁻¹, Or.inr ⟨c, hc', w⁻¹, Set.inv_mem_inv.mpr hw, rfl⟩, ?_⟩
      rw [← mul_assoc, ← hgw, mul_inv_cancel_right]
    rw [h1, h2, sub_zero, norm_zero]
    exact mul_nonneg hε0 measureReal_nonneg

end Langlands.TraceFormula.GeometricKernel

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- **Uniform variation of the centrally averaged `GL₂` test in the cusp.** -/
theorem oscillationStatement : OscillationStatement := by
  intro hc N Λ φ f
  set ψ := GeneralLinearGroupPoints.adelicHomeomorph ℚ 2 with hψ
  have hf : Continuous f := (CompactSmoothAdelicGLTest.continuous ℚ 2 φ).comp ψ.continuous
  have hfc : HasCompactSupport f :=
    (CompactSmoothAdelicGLTest.hasCompactSupport ℚ 2 φ).comp_homeomorph ψ.toHomeomorph
  refine ⟨hf, hfc, fun C hC => ?_⟩
  obtain ⟨L, hLinv, hLvar⟩ :=
    CompactSmoothAdelicGLTest.exists_level_uniform_conj_blockUnipotent (n := 2) (a := 1) (b := 1)
      rfl φ
  -- Finite absorption on the finite parts of products of two points of `C`.
  set Qf : Set (FiniteAdelicGL ℚ 2) :=
    (fun p : Points × Points => AdelicGL.finite ℚ 2 (ψ p.1 * ψ p.2)) '' (C ×ˢ C) with hQf
  have hQfc : IsCompact Qf := (hC.prod hC).image ((map_continuous (AdelicGL.finite ℚ 2)).comp
    ((ψ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)))
  obtain ⟨δ, hδ, hδL⟩ := exists_nsmul_conj_blockUnipotent_mem ℚ 2 (rfl : 1 + 1 = 2)
    (L : Subgroup (FiniteAdelicGL ℚ 2)) L.isOpen hQfc
  -- Representatives of the radical quotient.
  set 𝒲 : Set (Matrix (Fin 1) (Fin 1) (Adeles ℚ)) := {W | ∀ i j,
    (W i j).1 ∈ archimedeanFundamentalSet ℚ ∧ (W i j).2 ∈ integralFiniteAdeles ℚ} with h𝒲def
  have h𝒲 : IsCompact 𝒲 := by
    have : 𝒲 = Set.univ.pi fun _ => Set.univ.pi fun _ =>
        archimedeanFundamentalSet ℚ ×ˢ (integralFiniteAdeles ℚ : Set (FiniteAdeles ℚ)) := by
      ext W
      exact ⟨fun hW i _ j _ => hW i j, fun hW i j => hW i (Set.mem_univ _) j (Set.mem_univ _)⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      (isCompact_archimedeanFundamentalSet ℚ).prod (isCompact_integralFiniteAdeles ℚ)
  set emb : Matrix (Fin 1) (Fin 1) (Adeles ℚ) → N := fun W =>
    (GeneralLinearBlockUnipotent.adelicCoordinates ℚ (rfl : 1 + 1 = 2)).symm
      (Multiplicative.ofAdd ((δ : Adeles ℚ) • W)) with hemb
  set R : Set N := emb '' 𝒲 with hRdef
  have hR : IsCompact R := h𝒲.image
    ((GeneralLinearBlockUnipotent.adelicCoordinates ℚ (rfl : 1 + 1 = 2)).symm.continuous.comp
      (continuous_ofAdd.comp (continuous_const_smul _)))
  -- Archimedean conjugators and blocks.
  set Q : Set (InfiniteAdelicGL ℚ 2) := (fun c => AdelicGL.infinite ℚ 2 (ψ c)) '' C with hQdef
  have hQ : IsCompact Q := hC.image ((map_continuous (AdelicGL.infinite ℚ 2)).comp ψ.continuous)
  set zfun : N × Points → Matrix (Fin 1) (Fin 1) (InfiniteAdeles ℚ) := fun p =>
    Matrix.of fun _ _ =>
      (((AdelicGL.infinite ℚ 2 (ψ p.2))⁻¹ : InfiniteAdelicGL ℚ 2) :
        Matrix (Fin 2) (Fin 2) (InfiniteAdeles ℚ)) 0 0 *
      ((GeneralLinearBlockUnipotent.adelicCoordinates ℚ (rfl : 1 + 1 = 2) p.1).toAdd 0 0).1 *
      ((AdelicGL.infinite ℚ 2 (ψ p.2) : InfiniteAdelicGL ℚ 2) :
        Matrix (Fin 2) (Fin 2) (InfiniteAdeles ℚ)) 1 1 with hzfun
  have hzc : Continuous zfun := by
    have hinf : Continuous fun p : N × Points => AdelicGL.infinite ℚ 2 (ψ p.2) :=
      (map_continuous (AdelicGL.infinite ℚ 2)).comp (ψ.continuous.comp continuous_snd)
    have hco : Continuous fun p : N × Points =>
        (GeneralLinearBlockUnipotent.adelicCoordinates ℚ (rfl : 1 + 1 = 2) p.1).toAdd :=
      continuous_toAdd.comp
        ((GeneralLinearBlockUnipotent.adelicCoordinates ℚ (rfl : 1 + 1 = 2)).continuous.comp
          continuous_fst)
    refine continuous_matrix fun _ _ => ?_
    exact (((Units.continuous_coe_inv.comp hinf).matrix_elem 0 0).mul
      (continuous_fst.comp (hco.matrix_elem 0 0))).mul
      ((Units.continuous_val.comp hinf).matrix_elem 1 1)
  set 𝒵 := zfun '' (R ×ˢ C) with h𝒵def
  have h𝒵 : IsCompact 𝒵 := (hR.prod hC).image hzc
  obtain ⟨M, hM0, hM⟩ := hLvar Q hQ 𝒵 h𝒵
  -- The archimedean translates.
  set hfun : InfiniteAdelicGL ℚ 2 × Matrix (Fin 1) (Fin 1) (InfiniteAdeles ℚ) × ℝ → Points :=
    fun p => ψ.symm (AdelicGL.ofInfinite ℚ 2 (p.1⁻¹ *
      GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2)
        (PositiveRealIdeles.infiniteRealEmbedding ℚ p.2.2 • p.2.1) * p.1)) with hhfun
  have hhc : Continuous hfun := ψ.symm.continuous.comp ((map_continuous (AdelicGL.ofInfinite ℚ 2)).comp
    ((continuous_fst.inv.mul ((GeneralLinear.continuous_blockUnipotent (rfl : 1 + 1 = 2)).comp
      (((PositiveRealIdeles.continuous_infiniteRealEmbedding ℚ).comp
        (continuous_snd.comp continuous_snd)).smul (continuous_fst.comp continuous_snd)))).mul
      continuous_fst))
  set H := hfun '' (Q ×ˢ (𝒵 ×ˢ Set.Icc 0 1)) with hHdef
  have hH : IsCompact H := (hQ.prod (h𝒵.prod isCompact_Icc)).image hhc
  obtain ⟨μB, hμB0, hcent⟩ := exists_norm_centralAverage_mul_sub_le hc
    (isConnectedReductive_generalLinear ℚ (Fin 2)) hfc hH
  set D : Set Points := C ∪ (fun p : N × Points => p.1.val * p.2) '' (R ×ˢ C) with hDdef
  have hD : IsCompact D := hC.union ((hR.prod hC).image
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))
  refine ⟨R, D, M * μB, hR, hD, Set.subset_union_left, mul_nonneg hM0 hμB0, ?_, ?_⟩
  · intro q
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Λ q
    obtain ⟨ξ, W, hW, hY⟩ := exists_matrix_decomposition ℚ hδ
      (GeneralLinearBlockUnipotent.adelicCoordinates ℚ (rfl : 1 + 1 = 2) x).toAdd
    refine ⟨emb W, ⟨W, hW, rfl⟩, ?_⟩
    apply GeneralLinearBlockUnipotent.quotientCoordinates_injective ℚ (rfl : 1 + 1 = 2)
    rw [GeneralLinearBlockUnipotent.quotientCoordinates_mk,
      GeneralLinearBlockUnipotent.quotientCoordinates_mk, hY]
    simp only [hemb, ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd]
    exact (GeneralLinearBlockUnipotent.matrixQuotientMap_rational_add ℚ ξ _).symm
  · rintro u hu y ⟨b, hb, k, hk, hb10, rfl⟩ n hn
    obtain ⟨W, hW, rfl⟩ := hn
    set Y := (GeneralLinearBlockUnipotent.adelicCoordinates ℚ (rfl : 1 + 1 = 2) (emb W)).toAdd
      with hYdef
    have hYW : Y = (δ : Adeles ℚ) • W := by
      simp only [hYdef, hemb, ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd]
    have hψn : ψ (emb W).val = GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2) Y :=
      (GeneralLinearBlockUnipotent.blockUnipotent_adelicCoordinates ℚ (rfl : 1 + 1 = 2) (emb W)).symm
    have hψray : ψ (ray u) = PrimitiveAdelicHeight.positiveDiagonal ℚ 2
        (Multiplicative.ofAdd (fun j : Fin 2 => if j = 0 then u / 2 else -(u / 2))) :=
      ψ.apply_symm_apply _
    constructor
    · refine ⟨(emb W).val * b, Or.inr ⟨(emb W, b), ⟨⟨W, hW, rfl⟩, hb⟩, rfl⟩, k, Or.inl hk, ?_,
        by simp only [mul_assoc]⟩
      rw [map_mul, hψn, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        GeneralLinear.blockUnipotent_one_one_apply, GeneralLinear.blockUnipotent_one_one_apply]
      simp [hb10]
    · intro g
      have hconj : ψ ((b * ray u * k)⁻¹ * (emb W).val * (b * ray u * k)) =
          AdelicGL.ofInfinite ℚ 2 ((AdelicGL.infinite ℚ 2 (ψ k))⁻¹ *
            GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2)
              (PositiveRealIdeles.infiniteRealEmbedding ℚ (Real.exp (-u)) • zfun (emb W, b)) *
            AdelicGL.infinite ℚ 2 (ψ k)) *
          AdelicGL.ofFinite ℚ 2 ((AdelicGL.finite ℚ 2 (ψ b * ψ k))⁻¹ *
            GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2)
              (Y.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeles ℚ))) *
            AdelicGL.finite ℚ 2 (ψ b * ψ k)) := by
        rw [show ψ ((b * ray u * k)⁻¹ * (emb W).val * (b * ray u * k)) =
            (ψ b * ψ (ray u) * ψ k)⁻¹ * ψ (emb W).val * (ψ b * ψ (ray u) * ψ k) by
          simp only [map_mul, map_inv], hψn, hψray]
        exact conj_blockUnipotent_ray _ _ hb10 u Y
      have hFf : (AdelicGL.finite ℚ 2 (ψ b * ψ k))⁻¹ *
          GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2)
            (Y.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeles ℚ))) *
          AdelicGL.finite ℚ 2 (ψ b * ψ k) ∈ L := by
        have hYf : Y.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeles ℚ)) =
            δ • W.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeles ℚ)) := by
          rw [hYW]
          refine Matrix.ext fun i j => ?_
          change ((δ : Adeles ℚ) * W i j).2 = δ • (W i j).2
          rw [Prod.snd_mul, Prod.snd_natCast, nsmul_eq_mul]
        rw [hYf]
        exact hδL _ (fun i j => (hW i j).2) _ ⟨(b, k), ⟨hb, hk⟩, rfl⟩
      have hs : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
      have hkQ : AdelicGL.infinite ℚ 2 (ψ k) ∈ Q := ⟨k, hk, rfl⟩
      have hz𝒵 : zfun (emb W, b) ∈ 𝒵 := ⟨(emb W, b), ⟨⟨W, hW, rfl⟩, hb⟩, rfl⟩
      set w' := hfun (AdelicGL.infinite ℚ 2 (ψ k), zfun (emb W, b), Real.exp (-u)) with hw'
      have hw'H : w' ∈ H := ⟨_, ⟨hkQ, hz𝒵, hs⟩, rfl⟩
      have hψw' : ψ w' = AdelicGL.ofInfinite ℚ 2 ((AdelicGL.infinite ℚ 2 (ψ k))⁻¹ *
            GeneralLinear.blockUnipotent (rfl : 1 + 1 = 2)
              (PositiveRealIdeles.infiniteRealEmbedding ℚ (Real.exp (-u)) • zfun (emb W, b)) *
            AdelicGL.infinite ℚ 2 (ψ k)) :=
        ψ.apply_symm_apply _
      have hkey : ∀ x : Points,
          f (x * ((b * ray u * k)⁻¹ * (emb W).val * (b * ray u * k))) = f (x * w') := by
        intro x
        change φ.val (ψ (x * _)) = φ.val (ψ (x * w'))
        rw [map_mul ψ x, hconj, map_mul ψ x w', hψw', ← mul_assoc, hLinv _ _ hFf]
      have hvar : ∀ x : Points, ‖f (x * w') - f x‖ ≤ M * Real.exp (-u) := by
        intro x
        change ‖φ.val (ψ (x * w')) - φ.val (ψ x)‖ ≤ _
        rw [map_mul ψ x w', hψw']
        exact hM (ψ x) _ hkQ _ hz𝒵 _ hs
      have havg : average f (g * ((b * ray u * k)⁻¹ * (emb W).val * (b * ray u * k))) =
          average f (g * w') := by
        unfold average centralAverage
        congr 1
        funext z
        rw [← mul_assoc, hkey, mul_assoc]
      rw [havg]
      have hfin := hcent f hf (subset_tsupport f) g w' hw'H _ hvar
      unfold average
      refine hfin.trans (le_of_eq ?_)
      ring

end Langlands.TraceFormula.GeometricKernel.GLTwo
