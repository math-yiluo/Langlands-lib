import Langlands.TraceFormula.GeometricKernel.RelativeDecay
import Langlands.TraceFormula.GeometricKernel.StructureProof
import Langlands.Global.ArthurSiegelPartitionProof
import Langlands.Global.ArthurSigmaTorusBounds
import Langlands.Global.AdelicRepresentationHeightPropernessProof
import Langlands.Global.AdelicStandardLeviHeightRestriction
import Langlands.Global.AdelicIwasawaHeight

/-! # Rapid decay of the signed relative kernel on truncated Siegel sets -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

section Combinatorics

/-- Adding an orbit outside `I` lowers the number of orbits outside the Levi by one. -/
theorem exponent_insert_add_one {X : Type*} {Δ : Set X} (σ : Equiv.Perm Δ) [Finite (Orbit σ)]
    {o : Orbit σ} {I : Index σ} (ho : o ∉ I) :
    exponent σ (insert o I) + 1 = exponent σ I := by
  unfold exponent
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  have hc : (Iᶜ : Set (Orbit σ)) = insert o (insert o I)ᶜ := by
    ext y
    by_cases hy : y = o
    · subst hy
      simp [ho]
    · simp [hy]
  rw [hc, Set.ncard_insert_of_notMem (by simp)]

/-- The roots added by inserting one orbit lie in that orbit. -/
theorem roots_insert_diff_subset {X : Type*} {Δ : Set X} (σ : Equiv.Perm Δ) (o : Orbit σ)
    (I : Index σ) : roots σ (insert o I) \ roots σ I ⊆ roots σ {o} := by
  rintro a ⟨⟨ha, hmem⟩, hnot⟩
  refine ⟨ha, ?_⟩
  rcases Set.mem_insert_iff.mp hmem with h | h
  · exact Set.mem_singleton_iff.mpr h
  · exact absurd ⟨ha, h⟩ hnot

/-- A finite sum over all subsets, grouped into pairs `I`, `insert o I` with `o ∉ I`. -/
theorem sum_eq_sum_filter_insert {X M : Type*} [AddCommMonoid M] [Fintype (Set X)] (o : X)
    (g : Set X → M) :
    ∑ I, g I = ∑ I ∈ Finset.univ.filter (fun I : Set X => o ∉ I), (g I + g (insert o I)) := by
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : Set X => o ∉ I) g]
  congr 1
  refine Finset.sum_nbij' (fun I => I \ {o}) (insert o) ?_ ?_ ?_ ?_ ?_
  · intro I _
    simp
  · intro I _
    simp
  · intro I hI
    have ho : o ∈ I := by simpa using hI
    ext y
    by_cases hy : y = o
    · subst hy
      simp [ho]
    · simp [hy]
  · intro I hI
    have ho : o ∉ I := by simpa using hI
    ext y
    by_cases hy : y = o
    · subst hy
      simp [ho]
    · simp [hy]
  · intro I hI
    have ho : o ∈ I := by simpa using hI
    congr 1
    ext y
    by_cases hy : y = o
    · subst hy
      simp [ho]
    · simp [hy]

end Combinatorics

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}

section RationalSum

variable {A : Type*} [Group A]

/-- The unimodular character factor of a rational sum. -/
theorem rationalSum_eq_mul (P : Subgroup A) (θ : A ≃* A) (ω : A →* Circle) (f₁ : A → ℂ)
    (s : Set A) (x y n : A) :
    rationalSum P θ ω f₁ s x y n =
      (ω y : ℂ) * ∑' p : P, s.indicator (fun d => f₁ (x⁻¹ * d * θ (n * y))) p.val := by
  unfold rationalSum
  rw [← tsum_mul_left]
  exact tsum_congr fun p => Set.indicator_mul_right _ _ _

end RationalSum

section Kernel

omit [Mono i.hom.hom.left] in
/-- The rational sum over `P` is, up to a unimodular factor, the restricted
rational sum over `G(F)` in the form used for kernel growth. -/
theorem norm_rationalSum_parabolic (hG : IsConnectedReductive G) (J : Set (characterLattice T))
    (θ : G ≅ G) (ω : AdelicGroupPoints F G →* Circle) (f : AdelicGroupPoints F G → ℂ)
    (s : Set (AdelicGroupPoints F G)) (x n : AdelicGroupPoints F G) :
    ‖rationalSum (parabolic i ν J) (adelicPointsIso F θ).toMulEquiv ω (average hG f) s x x n‖ =
      ‖rationalSum (rationalSubgroup F G) (adelicPointsIso F θ).toMulEquiv 1 (average hG f)
        (s ∩ (parabolic i ν J : Set (AdelicGroupPoints F G))) x (n * x) 1‖ := by
  rw [rationalSum_eq_mul, rationalSum_eq_mul, norm_mul, norm_mul, Circle.norm_coe,
    Circle.norm_coe, one_mul, one_mul]
  simp only [one_mul]
  have hsub : ∀ (S : Subgroup (AdelicGroupPoints F G)) (h : AdelicGroupPoints F G → ℂ),
      ∑' q : S, h q.val = ∑' d, (S : Set (AdelicGroupPoints F G)).indicator h d :=
    fun S h => tsum_subtype (S : Set (AdelicGroupPoints F G)) h
  rw [hsub, hsub]
  congr 2
  funext d
  rw [Set.indicator_indicator, Set.indicator_indicator]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hy, hys⟩
    exact ⟨parabolic_le_rational i ν J hy, hys, hy⟩
  · rintro ⟨-, hys, hy⟩
    exact ⟨hy, hys⟩

/-- An integral against a measure of total mass at most one is bounded by any
pointwise bound of the integrand. -/
theorem norm_integral_le_of_measure_univ_le_one {X : Type*} [MeasurableSpace X]
    (dq : Measure X) (hμ : dq Set.univ ≤ 1) {g : X → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ q, ‖g q‖ ≤ M) : ‖∫ q, g q ∂dq‖ ≤ M := by
  have : IsFiniteMeasure dq := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall h)).trans ?_
  have hreal : dq.real Set.univ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ)
  calc M * dq.real Set.univ ≤ M * 1 := mul_le_mul_of_nonneg_left hreal hM
    _ = M := mul_one M

/-- The mass-normalized rational quotient measure has total mass at most one. -/
theorem normalizedRationalQuotientHaarMeasure_univ_le_one
    (U : Langlands.GroupScheme.SubgroupFunctor G)
    [IsClosed (AdelicSubgroupPoints.adelicPoints F G U : Set (AdelicGroupPoints F G))] :
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G U Set.univ ≤ 1 := by
  simp only [AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure,
    Measure.smul_apply, smul_eq_mul, AdelicSubgroupPoints.quotientMassNormalizer]
  set c := AdelicSubgroupPoints.rationalQuotientHaarMeasure F G U Set.univ
  by_cases h0 : c = 0
  · simp [h0]
  by_cases htop : c = ⊤
  · simp [htop]
  rw [ENNReal.inv_mul_cancel h0 htop]

omit [Mono i.hom.hom.left] in
/-- Pointwise bounds on the rational sum bound the parabolic kernel, since the
normalized quotient measure has mass at most one. -/
theorem norm_kernel_le (hG : IsConnectedReductive G) (J : Set (characterLattice T))
    (θ : G ≅ G) (ω : AdelicGroupPoints F G →* Circle) (f : AdelicGroupPoints F G → ℂ)
    (s : Set (AdelicGroupPoints F G)) (x : AdelicGroupPoints F G) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ n ∈ unipotent i ν J, ‖rationalSum (parabolic i ν J) (adelicPointsIso F θ).toMulEquiv
      ω (average hG f) s x x n‖ ≤ M) :
    ‖kernel i ν hG J θ ω f s x x‖ ≤ M := by
  have : IsClosed (unipotent i ν J : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (Standard.unipotentHom i ν J)
  exact norm_integral_le_of_measure_univ_le_one _
    (normalizedRationalQuotientHaarMeasure_univ_le_one (radical i ν J)) hM
    fun q => h _ (q.out).property

omit [Mono i.hom.hom.left] in
/-- A nonzero parabolic kernel has an active rational summand. -/
theorem exists_of_kernel_ne_zero (hG : IsConnectedReductive G) (J : Set (characterLattice T))
    (θ : G ≅ G) (ω : AdelicGroupPoints F G →* Circle) (f : AdelicGroupPoints F G → ℂ)
    (s : Set (AdelicGroupPoints F G)) (x : AdelicGroupPoints F G)
    (h : kernel i ν hG J θ ω f s x x ≠ 0) :
    ∃ d ∈ parabolic i ν J, d ∈ s ∧ ∃ n ∈ unipotent i ν J,
      ∃ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
        f (z * (x⁻¹ * d * adelicPointsIso F θ (n * x))) ≠ 0 := by
  by_contra hne
  push Not at hne
  apply h
  have hzero : ∀ n ∈ unipotent i ν J, rationalSum (parabolic i ν J)
      (adelicPointsIso F θ).toMulEquiv ω (average hG f) s x x n = 0 := by
    intro n hn
    unfold rationalSum
    refine (tsum_congr fun d => ?_).trans tsum_zero
    by_cases hd : d.val ∈ s
    · rw [Set.indicator_of_mem hd]
      have hav : average hG f (x⁻¹ * d.val * (adelicPointsIso F θ).toMulEquiv (n * x)) = 0 := by
        unfold average centralAverage
        have hz : ∀ z : RestrictionSplitCentre.canonicalSubgroup F G,
            f (z.val * (x⁻¹ * d.val * (adelicPointsIso F θ).toMulEquiv (n * x))) = 0 :=
          fun z => hne d.val d.property hd n hn z.val z.property
        simp only [hz]
        exact integral_zero _ _
      simp only [hav, mul_zero]
    · exact Set.indicator_of_notMem hd _
  unfold kernel parabolicKernel quotientSum
  simp only [hzero _ (Subtype.property _)]
  exact integral_zero _ _

omit [Mono i.hom.hom.left] in
/-- Kernel growth gives a polynomial bound for the parabolic kernel on the diagonal,
uniformly in the parabolic, the character and the restriction. -/
theorem exists_kernel_bound (hKG : KernelGrowthStatement) [IsAffine G.X.left]
    (hG : IsConnectedReductive G) {N : ℕ} (ρ : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (hρ : IsClosedSubgroup ρ) (θ : G ≅ G) (f : AdelicGroupPoints F G → ℂ)
    (hf : IsAdelicTestFunction F G f) :
    ∃ (B : ℝ) (e : ℕ), 0 ≤ B ∧ ∀ (J : Set (characterLattice T))
      (ω : AdelicGroupPoints F G →* Circle) (s : Set (AdelicGroupPoints F G))
      (x : AdelicGroupPoints F G),
        ‖kernel i ν hG J θ ω f s x x‖ ≤ B * RepresentationGrowth.adelicHeight F G ρ x ^ e := by
  obtain ⟨L, e, -, -, hw⟩ := hKG F G hG _ hG.smoothDimension_spec N ρ hN hρ θ f hf
  obtain ⟨B, hB, hbound⟩ := hw []
  have h0 : ∀ g, 0 ≤ RepresentationGrowth.adelicHeight F G ρ g := fun g =>
    zero_le_one.trans (RepresentationGrowth.one_le_adelicHeight F G ρ hN g)
  refine ⟨B, e, hB, fun J ω s x => norm_kernel_le hG J θ ω f s x
    (mul_nonneg hB (pow_nonneg (h0 x) e)) fun n _ => ?_⟩
  rw [norm_rationalSum_parabolic]
  exact hbound (s ∩ (parabolic i ν J : Set (AdelicGroupPoints F G))) x (n * x)

end Kernel

section Height

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- Every point of a Siegel set lies in the Siegel set with no chamber condition. -/
theorem mem_siegelSet_empty {K : Subgroup (AdelicGroupPoints F G)} (hi : IsMaximalSplitTorus i)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    {Q : Finset (characterLattice T)} {T₁ : V T} {x : AdelicGroupPoints F G}
    (hx : x ∈ siegelSet hi hK hρ C Q T₁) : x ∈ siegelSet hi hK hρ C ∅ 0 := by
  rw [mem_siegelSet_iff] at hx ⊢
  obtain ⟨n, hn, m, hm, a, -, k, hk, hx⟩ := hx
  exact ⟨n, hn, m, hm, a, fun β hβ => by simp at hβ, k, hk, hx⟩

open PositiveRealTorus in
/-- On a Siegel set in the norm-one group, the matrix height is exponentially
bounded by any bound for the absolute simple-root coordinates of the height. -/
theorem exists_siegel_height_bound {K : Subgroup (AdelicGroupPoints F G)}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) {N : ℕ} (ρ : MatrixRepresentation G (Fin N)) (hN : 0 < N) :
    ∃ A κ : ℝ, 1 ≤ A ∧ 0 ≤ κ ∧ ∀ x ∈ siegelSet hi hK hρ C ∅ 0, x ∈ normOneSubgroup F G →
      ∀ M : ℝ, 0 ≤ M → (∀ α ∈ simpleRelativeRoots i ν, |eval T α (height hi hK hρ x)| ≤ M) →
        RepresentationGrowth.adelicHeight F G ρ x ≤ A * Real.exp (κ * M) := by
  have hc := RepresentationGrowth.continuous_adelicHeight F G ρ hN
  have h0 : ∀ g, 0 ≤ RepresentationGrowth.adelicHeight F G ρ g := fun g =>
    zero_le_one.trans (RepresentationGrowth.one_le_adelicHeight F G ρ hN g)
  have hmul := RepresentationGrowth.adelicHeight_mul_le F G ρ hN
  obtain ⟨BN, hBN⟩ := (C.compact_omegaN.image
    (hc.comp (map F _ G (Standard.unipotentHom i ν ∅)).continuous)).bddAbove
  obtain ⟨BM, hBM⟩ := (C.compact_omegaM.image (hc.comp
    ((map F _ G (Standard.leviHom i ν ∅)).continuous.comp continuous_subtype_val))).bddAbove
  obtain ⟨BK, hBK⟩ := (hK.isCompact.image hc).bddAbove
  have hspan := simpleRelativeRoots_restrictedCharacters_ratSpan_eq_top F G T i ν hG hi hν
  obtain ⟨C₀, r₀, hC₀, hr₀, htorus⟩ :=
    RepresentationGrowth.adelicPositiveTorusLogHeightBound i ρ _ hi.isSplitSubtorus.1 hspan hN
  have h1N := le_max_left 1 BN
  have h1M := le_max_left 1 BM
  have h1K := le_max_left 1 BK
  refine ⟨max 1 BN * max 1 BM * C₀ * max 1 BK, r₀, ?_, hr₀, ?_⟩
  · calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  intro x hx hxn M hM hroots
  obtain ⟨n, hn, m, hm, a, -, k, hk, rfl, hheight⟩ :=
    exists_height_eq_of_mem_siegelSet hG hi hν hK hρ C hC hx
  have hkK : k ∈ K := hC ▸ hk
  have hU := RepresentationGrowth.isUnipotent_standardUnipotentScheme F G T i ν hG hi hν ∅
    (Set.empty_subset _)
  have hP : positiveTorusMap F i a ∈ normOneSubgroup F G := by
    have hx0 := (characterLog_eq_zero_iff F G _).mpr hxn
    rw [characterLog_mul, characterLog_mul, characterLog_mul, characterLog_map,
      characterLog_eq_zero_of_isUnipotent hU, map_zero, zero_add, characterLog_map,
      (characterLog_eq_zero_iff F _ _).mpr m.2, map_zero, zero_add,
      characterLog_eq_zero_on_compactSubgroup F G K hK.isCompact hkK, add_zero] at hx0
    exact (characterLog_eq_zero_iff F G _).mp hx0
  have hav : positiveTorusMap F i a = map F T.toGrp G i a.val := by
    change map F T.toGrp G (CommGroupScheme.groupHom (𝟙 T) ≫ i) a.val = _
    rw [show CommGroupScheme.groupHom (𝟙 T) = 𝟙 T.toGrp from rfl, Category.id_comp]
  have hbound : ∀ ψ ∈ simpleRelativeRoots i ν ∪ Set.range (torusCharacterRestrict i),
      |logNormHom F T a.val ψ| ≤ M := by
    intro ψ hψ
    rcases hψ with hψ | ⟨χ, rfl⟩
    · have h := hroots ψ hψ
      rwa [hheight, eval_height_positiveTorusMap hi hK hρ ψ a] at h
    · rw [hav] at hP
      change |Real.log ((normCharacter F T (torusCharacterRestrict i χ) a.val : NNReal) : ℝ)| ≤ M
      rw [normCharacter_restrict_eq_one_of_map_mem_normOne F G T i hP χ]
      simpa using hM
  have hPt := htorus a M hM hbound
  rw [← hav] at hPt
  have hnb : RepresentationGrowth.adelicHeight F G ρ
      (map F _ G (Standard.unipotentHom i ν ∅) n) ≤ max 1 BN :=
    (hBN ⟨n, hn, rfl⟩).trans (le_max_right _ _)
  have hmb : RepresentationGrowth.adelicHeight F G ρ
      (map F _ G (Standard.leviHom i ν ∅) m) ≤ max 1 BM :=
    (hBM ⟨m, hm, rfl⟩).trans (le_max_right _ _)
  have hkb : RepresentationGrowth.adelicHeight F G ρ k ≤ max 1 BK :=
    (hBK ⟨k, hkK, rfl⟩).trans (le_max_right _ _)
  calc _ ≤ RepresentationGrowth.adelicHeight F G ρ (map F _ G (Standard.unipotentHom i ν ∅) n) *
          RepresentationGrowth.adelicHeight F G ρ (map F _ G (Standard.leviHom i ν ∅) m) *
          RepresentationGrowth.adelicHeight F G ρ (positiveTorusMap F i a) *
          RepresentationGrowth.adelicHeight F G ρ k := by
        refine (hmul _ _).trans (mul_le_mul_of_nonneg_right ((hmul _ _).trans
          (mul_le_mul_of_nonneg_right (hmul _ _) (h0 _))) (h0 _))
    _ ≤ max 1 BN * max 1 BM * (C₀ * Real.exp (r₀ * M)) * max 1 BK := by
        have hNM : 0 ≤ max 1 BN * max 1 BM := by positivity
        have hNMC : 0 ≤ max 1 BN * max 1 BM * (C₀ * Real.exp (r₀ * M)) :=
          mul_nonneg hNM (mul_nonneg (zero_le_one.trans hC₀) (Real.exp_pos _).le)
        exact mul_le_mul (mul_le_mul (mul_le_mul hnb hmb (h0 _) (by positivity)) hPt (h0 _) hNM)
          hkb (h0 _) hNMC
    _ =max 1 BN * max 1 BM * C₀ * max 1 BK * Real.exp (r₀ * M) := by ring

end Height

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
/-- Twisted coefficients take the values zero and one. -/
theorem norm_relativeCoefficient_le (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
    (Q : Finset (characterLattice T)) (I : Index b.perm) (v : V T) :
    ‖(relativeCoefficient hG hi D b Q I v : ℂ)‖ ≤ 1 := by
  unfold relativeCoefficient ArthurRelative.tau ArthurCombinatorics.tau tauHat strict
  split_ifs <;> simp

local notation "A₀" => AdelicGroupPoints F G

/-- Decay for signed complex coefficients that pair along large orbits on a prescribed set
of heights. The bound is uniform in the upper index `U`. -/
theorem pairedDecay [IsAffine G.X.left]
    (hSS : SiegelSupportStatement) (hKG : KernelGrowthStatement) (hRD : RadicalDecayStatement)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (θ : G ≅ G) (hθ : FixesPair i ν θ)
    (b : BasedAction i ν θ) (hb : b.Transports) (K : Subgroup A₀)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) (N : ℕ) (ρ : MatrixRepresentation G (Fin N))
    (hN : 0 < N) (hρcl : IsClosedSubgroup ρ) (f : A₀ → ℂ) (hf : IsAdelicTestFunction F G f)
    (T₁ p : V T) (m : ℕ)
    (a : Finset (characterLattice T) → Index b.perm → Index b.perm → V T → ℂ)
    (P : Index b.perm → V T → Prop) (ha : ∀ Q I U v, ‖a Q I U v‖ ≤ 1)
    (hOP : ∃ r : ℝ, 0 < r ∧ ∀ d t₀ : ℝ, ∃ B : ℝ, 0 < B ∧
      ∀ Q : Finset (characterLattice T), (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
      ∀ (U : Index b.perm) (H : V T), (∀ α ∈ Q, 0 < eval T α (H - T₁)) →
      (∀ α ∈ Q, ArthurRelative.weight hG hi ν D Q α (H - p) ≤ 0) → P U (H - p) →
      let c := fun I => a Q I U (H - p)
      (∀ I, c I ≠ 0 → ∀ α ∈ roots b.perm I, -r ≤ eval T α H) ∧
      ((∀ α : simpleRelativeRoots i ν, |eval T α.val H - eval T (b.perm α).val H| ≤ d) →
        (∃ I, c I ≠ 0) →
        (∀ α ∈ simpleRelativeRoots i ν, |eval T α H| ≤ B) ∨
        ∃ (o : Orbit b.perm) (t : ℝ), max 1 t₀ ≤ t ∧
          (∀ α ∈ roots b.perm {o}, t ≤ eval T α H) ∧
          (∀ α ∈ simpleRelativeRoots i ν, |eval T α H| ≤ B * t) ∧
          ∀ I : Index b.perm, o ∉ I → c I = -c (insert o I))) :
    let := indices hG hi b.perm
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ω : A₀ →* Circle) (s : Set A₀),
    (∀ I : Index b.perm, let J := roots b.perm I
      ∀ d ∈ parabolic i ν J, ∀ u : lattice i ν J,
        d * adelicPointsIso F θ u.val.val ∈ s ↔ d ∈ s) →
    ∀ Q : Finset (characterLattice T), (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
    ∀ U : Index b.perm, ∀ x ∈ truncatedSiegelSet hG hi D hK hρ C Q T₁ p,
    x ∈ normOneSubgroup F G → P U (height hi hK hρ x - p) →
    ‖∑ I, a Q I U (height hi hK hρ x - p) * kernel i ν hG (roots b.perm I) θ ω f s x x‖ *
      RepresentationGrowth.adelicHeight F G ρ x ^ m ≤ B := by
  let := indices hG hi b.perm
  obtain ⟨r, hr, hOP'⟩ := hOP
  obtain ⟨c, hc, hsupp⟩ := hSS F G hG T i hi ν hν θ hθ b hb K hK hρ C hC (tsupport f) hf.2.1 r
  obtain ⟨c₀, e, hc₀, hrad⟩ :=
    hRD hSS hKG F G hG T i hi ν hν θ hθ b hb K hK hρ C hC N ρ hN hρcl f hf r
  obtain ⟨B₀, hB₀, hpair⟩ := hOP' c c₀
  obtain ⟨Ah, κ, hAh, hκ, hheight⟩ := exists_siegel_height_bound hG hi hν hK hρ C hC ρ hN
  obtain ⟨BK, eK, hBK, hgrowth⟩ := exists_kernel_bound (i := i) (ν := ν) hKG hG ρ hN hρcl θ f hf
  set m' : ℕ := ⌈((e + m : ℕ) : ℝ) * κ * B₀⌉₊ with hm'
  obtain ⟨Br, hBr, hrad'⟩ := hrad m'
  set card : ℝ := (Fintype.card (Index b.perm) : ℝ) with hcard
  set Hb : ℝ := Ah * Real.exp (κ * B₀) with hHb
  have hAh0 : 0 ≤ Ah := zero_le_one.trans hAh
  have hHb0 : 0 ≤ Hb := mul_nonneg hAh0 (Real.exp_pos _).le
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  have hbd0 : 0 ≤ BK * Hb ^ (eK + m) := mul_nonneg hBK (pow_nonneg hHb0 _)
  have hlg0 : 0 ≤ Br * Ah ^ (e + m) := mul_nonneg hBr (pow_nonneg hAh0 _)
  refine ⟨card * (BK * Hb ^ (eK + m) + Br * Ah ^ (e + m)),
    mul_nonneg hcard0 (add_nonneg hbd0 hlg0), ?_⟩
  intro ω s hs Q hQ U x hx hxn hP
  have h0 : ∀ g, 0 ≤ RepresentationGrowth.adelicHeight F G ρ g := fun g =>
    zero_le_one.trans (RepresentationGrowth.one_le_adelicHeight F G ρ hN g)
  set hx' := RepresentationGrowth.adelicHeight F G ρ x with hhx'
  have hx'0 : 0 ≤ hx' := h0 x
  set H := height hi hK hρ x with hH
  have hx0 : x ∈ siegelSet hi hK hρ C ∅ 0 := mem_siegelSet_empty hi hK hρ C hx.1
  obtain ⟨-, -, -, -, a₀, ha₀, -, -, -, hheq⟩ :=
    exists_height_eq_of_mem_siegelSet hG hi hν hK hρ C hC hx.1
  have hpos : ∀ α ∈ Q, 0 < eval T α (H - T₁) := fun α hα => by
    rw [hH, hheq]
    exact ha₀ α hα
  obtain ⟨hlow, hcase⟩ := hpair Q hQ U H hpos hx.2 hP
  let g : Index b.perm → ℂ := fun J =>
    a Q J U (H - p) * kernel i ν hG (roots b.perm J) θ ω f s x x
  change ‖∑ J, g J‖ * hx' ^ m ≤ _
  by_cases hL : ∑ J, g J = 0
  · rw [hL, norm_zero, zero_mul]
    exact mul_nonneg hcard0 (add_nonneg hbd0 hlg0)
  obtain ⟨I, -, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL
  have haI : a Q I U (H - p) ≠ 0 := by
    intro h0
    apply hI
    simp only [g, h0, zero_mul]
  have hKI : kernel i ν hG (roots b.perm I) θ ω f s x x ≠ 0 := by
    intro h0
    apply hI
    simp only [g, h0, mul_zero]
  obtain ⟨d, hdP, -, n, hn, z, hz, hfz⟩ := exists_of_kernel_ne_zero hG _ θ ω f s x hKI
  have hΩ : z * (x⁻¹ * d * adelicPointsIso F θ (n * x)) ∈ tsupport f := subset_tsupport f hfz
  have hdiff := (hsupp I x hx0 hxn (hlow I haI) d hdP n hn z hz hΩ).1
  have hterm : ∀ J, ‖g J‖ ≤ BK * hx' ^ eK := by
    intro J
    simp only [g]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha Q J U _)).trans
      (hgrowth _ ω s x)
  rcases hcase hdiff ⟨I, haI⟩ with hbd | ⟨o, t, ht, hto, htB, hinv⟩
  · -- every simple root coordinate is bounded
    have hxh : hx' ≤ Hb := by
      have := hheight x hx0 hxn B₀ hB₀.le hbd
      simpa [hHb] using this
    calc ‖∑ J, g J‖ * hx' ^ m ≤ (card * (BK * hx' ^ eK)) * hx' ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx'0 _)
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_card_nsmul _ _ _ fun J _ => hterm J).trans ?_
          simp [card, nsmul_eq_mul]
      _ = card * (BK * hx' ^ (eK + m)) := by ring
      _ ≤ card * (BK * Hb ^ (eK + m)) := by
          gcongr
      _ ≤ card * (BK * Hb ^ (eK + m) + Br * Ah ^ (e + m)) := by
          gcongr
          exact le_add_of_nonneg_right hlg0
  · -- a large orbit pairs the indices
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have htc : c₀ ≤ t := (le_max_right _ _).trans ht
    have hxt : hx' ≤ Ah * Real.exp (κ * (B₀ * t)) :=
      hheight x hx0 hxn (B₀ * t) (mul_nonneg hB₀.le ht0) htB
    have hexp : Real.exp (κ * (B₀ * t)) ^ (e + m) * Real.exp (-(m' : ℝ) * t) ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
      have h1 : ((e + m : ℕ) : ℝ) * κ * B₀ ≤ m' := Nat.le_ceil _
      have h2 : ((e + m : ℕ) : ℝ) * (κ * (B₀ * t)) ≤ m' * t := by
        have := mul_le_mul_of_nonneg_right h1 ht0
        calc _ = ((e + m : ℕ) : ℝ) * κ * B₀ * t := by ring
          _ ≤ _ := this
      rw [neg_mul]
      linarith
    have hpairterm : ∀ J : Index b.perm, o ∉ J →
        ‖g J + g (insert o J)‖ * hx' ^ m ≤ Br * Ah ^ (e + m) := by
      intro J hoJ
      have hJ' : a Q J U (H - p) = -a Q (insert o J) U (H - p) := hinv J hoJ
      have hgJ : g J + g (insert o J) = a Q J U (H - p) *
            (kernel i ν hG (roots b.perm J) θ ω f s x x -
              kernel i ν hG (roots b.perm (insert o J)) θ ω f s x x) := by
        simp only [g, hJ']
        ring
      by_cases haJ : a Q J U (H - p) = 0
      · rw [hgJ, haJ, zero_mul, norm_zero, zero_mul]
        exact hlg0
      have haJ' : a Q (insert o J) U (H - p) ≠ 0 := fun h => haJ (hJ'.trans (by rw [h, neg_zero]))
      have hdecay := hrad' J (insert o J) (Set.subset_insert o J) ω s (hs J) x hx0 hxn
        (hlow (insert o J) haJ') t htc
        (fun α hα => hto α (roots_insert_diff_subset b.perm o J hα))
      have hnorm : ‖g J + g (insert o J)‖ ≤
          ‖kernel i ν hG (roots b.perm (insert o J)) θ ω f s x x -
            kernel i ν hG (roots b.perm J) θ ω f s x x‖ := by
        rw [hgJ, norm_mul, norm_sub_rev]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha Q J U _)
      have hxe : hx' ^ (e + m) ≤ (Ah * Real.exp (κ * (B₀ * t))) ^ (e + m) :=
        pow_le_pow_left₀ hx'0 hxt _
      calc ‖g J + g (insert o J)‖ * hx' ^ m
          ≤ (Br * hx' ^ e * Real.exp (-(m' : ℝ) * t)) * hx' ^ m :=
            mul_le_mul_of_nonneg_right (hnorm.trans hdecay) (pow_nonneg hx'0 _)
        _ = Br * (hx' ^ (e + m) * Real.exp (-(m' : ℝ) * t)) := by ring
        _ ≤ Br * ((Ah * Real.exp (κ * (B₀ * t))) ^ (e + m) * Real.exp (-(m' : ℝ) * t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxe (Real.exp_pos _).le) hBr
        _ = Br * Ah ^ (e + m) *
              (Real.exp (κ * (B₀ * t)) ^ (e + m) * Real.exp (-(m' : ℝ) * t)) := by ring
        _ ≤ Br * Ah ^ (e + m) * 1 := mul_le_mul_of_nonneg_left hexp hlg0
        _ = Br * Ah ^ (e + m) := mul_one _
    rw [sum_eq_sum_filter_insert o g]
    calc ‖∑ J ∈ Finset.univ.filter (fun J : Index b.perm => o ∉ J), (g J + g (insert o J))‖ *
          hx' ^ m
        ≤ (∑ J ∈ Finset.univ.filter (fun J : Index b.perm => o ∉ J),
            ‖g J + g (insert o J)‖) * hx' ^ m :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hx'0 _)
      _ = ∑ J ∈ Finset.univ.filter (fun J : Index b.perm => o ∉ J),
            ‖g J + g (insert o J)‖ * hx' ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ J ∈ Finset.univ.filter (fun J : Index b.perm => o ∉ J), Br * Ah ^ (e + m) :=
          Finset.sum_le_sum fun J hJ => hpairterm J (Finset.mem_filter.mp hJ).2
      _ = ((Finset.univ.filter (fun J : Index b.perm => o ∉ J)).card : ℝ) *
            (Br * Ah ^ (e + m)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ card * (Br * Ah ^ (e + m)) := by
          refine mul_le_mul_of_nonneg_right ?_ hlg0
          rw [hcard, ← Finset.card_univ]
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ card * (BK * Hb ^ (eK + m) + Br * Ah ^ (e + m)) := by
          gcongr
          exact le_add_of_nonneg_left hbd0

/-- **Rapid decay of the signed relative kernel** on truncated Siegel sets, from
the orbit pairing, the Siegel support, the kernel growth and the radical decay. -/
theorem relativeDecay : RelativeDecayStatement := by
  intro hOP hSS hKG hRD F _ _ G _ _ _ hG T i _ hi ν hν D θ hθ b hb K hK hρ C hC N ρ hN hρcl
    A f hf T₁ p m
  let := indices hG hi b.perm
  have : Finite (Orbit b.perm) :=
    Finite.of_injective (fun o : Orbit b.perm => ({o} : Set (Orbit b.perm)))
      Set.singleton_injective
  let a := fun Q I (_ : Index b.perm) v =>
    (-1 : ℂ) ^ exponent b.perm I * (relativeCoefficient hG hi D b Q I v : ℂ)
  have ha : ∀ Q I U v, ‖a Q I U v‖ ≤ 1 := by
    intro Q I U v
    simp only [a, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_relativeCoefficient_le hG hi D b Q I v
  obtain ⟨B,hB,hdec⟩ := pairedDecay hSS hKG hRD hG hi hν D θ hθ b hb K hK hρ C hC N ρ hN hρcl
    f hf T₁ p m a (fun _ _ => True) ha (by
      obtain ⟨r, hr, hOP'⟩ := hOP F G hG T i hi ν hν D θ hθ b hb T₁ p
      refine ⟨r,hr,fun d t₀ => ?_⟩
      obtain ⟨B,hB,hpair⟩ := hOP' d t₀
      refine ⟨B,hB,fun Q hQ U H hT hw _ => ?_⟩
      obtain ⟨hlow,hcase⟩ := hpair Q hQ H hT hw
      have hact : ∀ I, a Q I U (H - p) ≠ 0 → relativeCoefficient hG hi D b Q I (H - p) ≠ 0 :=
        fun I h he => h (by simp [a, he])
      refine ⟨fun I h => hlow I (hact I h), ?_⟩
      rintro hd ⟨I,hI⟩
      rcases hcase hd ⟨I,hact I hI⟩ with h | ⟨o,t,ht,-,hto,htB,hinv⟩
      · exact Or.inl h
      refine Or.inr ⟨o,t,ht,hto,htB,fun J hoJ => ?_⟩
      have hJ : relativeCoefficient hG hi D b Q J (H - p) =
          relativeCoefficient hG hi D b Q (insert o J) (H - p) := hinv J hoJ
      dsimp only [a]
      rw [← exponent_insert_add_one b.perm hoJ, pow_succ, hJ]
      ring)
  exact ⟨B,hB,fun ω s hs Q hQ x hx hxn => hdec ω s hs Q hQ Set.univ x hx hxn trivial⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
