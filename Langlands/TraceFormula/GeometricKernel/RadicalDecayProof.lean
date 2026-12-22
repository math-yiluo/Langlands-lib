import Langlands.TraceFormula.GeometricKernel.RadicalDecay
import Langlands.TraceFormula.GeometricKernel.StructureProof
import Langlands.Global.AdelicStandardLeviContractionModulo
import Langlands.Global.AdelicConstantTermComposition
import Langlands.Global.AdelicConstantTermDirectionalGrowth
import Langlands.Global.ArthurSiegelPartitionProof
import Langlands.Global.ArthurSiegelNormMinimality
import Langlands.Global.AdelicUniformTemperednessGrowth

/-! # Decay of a difference of radical averages: proof

This file proves `Adelic.RadicalDecayStatement`. On the Siegel set both parabolic kernels
are the character times the average, along their radical, of one sum over the rational
points of `s ∩ P_R(F)`. The difference of the two averages is telescoped over the omitted
simple roots, and each step is bounded by the decay estimate for unipotent constant terms
under the contraction by the positive torus. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Set
open scoped CategoryTheory.MonObj Manifold ContDiff NNReal Pointwise

namespace Langlands.TraceFormula.GeometricKernel.Adelic.RadicalDecayProof

open GroupScheme Global Global.AdelicSubgroupPoints Global.ConstantTermComposition

section Telescope

/-- Telescoping over the simple roots added one at a time. -/
theorem norm_sub_le_card_mul {X : Type*} [DecidableEq X] (Φ : Finset X → ℂ)
    (RF SF : Finset X) (hRS : RF ⊆ SF) (M : ℝ)
    (hstep : ∀ S' : Finset X, RF ⊆ S' → S' ⊆ SF → ∀ α ∈ S', α ∉ RF →
      ‖Φ S' - Φ (S'.erase α)‖ ≤ M) :
    ‖Φ SF - Φ RF‖ ≤ (SF \ RF).card * M := by
  have key : ∀ D : Finset X, D ⊆ SF \ RF → ‖Φ (RF ∪ D) - Φ RF‖ ≤ D.card * M := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | insert α D hαD ih =>
      intro hD
      have hα : α ∈ SF \ RF := hD (Finset.mem_insert_self α D)
      have hD' : D ⊆ SF \ RF := (Finset.subset_insert α D).trans hD
      have hαR : α ∉ RF := (Finset.mem_sdiff.mp hα).2
      have herase : (RF ∪ insert α D).erase α = RF ∪ D := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨hy, h | h | h⟩
          · exact Or.inl h
          · exact absurd h hy
          · exact Or.inr h
        · rintro (h | h)
          · exact ⟨fun e => hαR (e ▸ h), Or.inl h⟩
          · exact ⟨fun e => hαD (e ▸ h), Or.inr (Or.inr h)⟩
      have h1 := hstep (RF ∪ insert α D) Finset.subset_union_left
        (Finset.union_subset hRS (fun y hy => (Finset.mem_sdiff.mp (hD hy)).1))
        α (Finset.mem_union_right _ (Finset.mem_insert_self α D)) hαR
      rw [herase] at h1
      calc ‖Φ (RF ∪ insert α D) - Φ RF‖
          = ‖(Φ (RF ∪ insert α D) - Φ (RF ∪ D)) + (Φ (RF ∪ D) - Φ RF)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖Φ (RF ∪ insert α D) - Φ (RF ∪ D)‖ + ‖Φ (RF ∪ D) - Φ RF‖ := norm_add_le _ _
        _ ≤ M + D.card * M := add_le_add h1 (ih hD')
        _ = (insert α D).card * M := by
            rw [Finset.card_insert_of_notMem hαD]; push_cast; ring
  have h := key (SF \ RF) subset_rfl
  rwa [Finset.union_sdiff_of_subset hRS] at h

end Telescope

section Average

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "avg" => ConstantTermComposition.average

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Rational invariance passes to smaller subgroup functors. -/
theorem isRationalInvariant_mono {U V : SubgroupFunctor G} (h : U ≤ V) {φ : A → ℂ}
    (hφ : IsRationalInvariant F G V φ) : IsRationalInvariant F G U φ := by
  rintro _ ⟨q, rfl⟩ x
  exact hφ (rational F G V ⟨q.val, h _ q.2⟩) ⟨_, rfl⟩ x

variable {U : SubgroupFunctor G}
  [IsClosed (adelicPoints F G U : Set (AdelicGroupPoints F G))]
  [CompactSpace (RationalQuotient F G U)]

local instance radicalAverageBorel : BorelSpace (RationalQuotient F G U) :=
  rationalQuotientBorelSpace F G U

/-- The integrand of an average of a continuous rationally invariant function is integrable. -/
theorem integrable_average_integrand {φ : A → ℂ} (hφ : Continuous φ)
    (hinv : IsRationalInvariant F G U φ) (g : A) :
    Integrable (fun x : RationalQuotient F G U =>
      φ (((Quotient.out x : adelicPoints F G U) : A) * g))
      (normalizedRationalQuotientHaarMeasure F G U) := by
  let : IsProbabilityMeasure (normalizedRationalQuotientHaarMeasure F G U) :=
    normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U
  have hI := (continuous_descendedIntegrand hinv hφ g).integrable_of_hasCompactSupport
    («μ» := normalizedRationalQuotientHaarMeasure F G U) (HasCompactSupport.of_compactSpace _)
  exact hI.congr (Filter.Eventually.of_forall fun x => descendedIntegrand_out hinv g x)

/-- A pointwise bound passes to the average, since the normalized quotient measure is a
probability measure. -/
theorem norm_average_le {φ : A → ℂ} {M : ℝ} (hφ : ∀ y, ‖φ y‖ ≤ M) (g : A) :
    ‖avg U φ g‖ ≤ M := by
  let : IsProbabilityMeasure (normalizedRationalQuotientHaarMeasure F G U) :=
    normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U
  unfold ConstantTermComposition.average
  exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => hφ _)).trans_eq
    (by rw [probReal_univ, mul_one])

/-- Left translation by a rational point normalizing `U`, under which the function is
invariant, preserves the average along `U`. -/
theorem average_rational_mul {V : SubgroupFunctor G} (hUV : U.IsNormalizedBy V) {φ : A → ℂ}
    (hinv : IsRationalInvariant F G U φ) (q : rationalPoints F G V)
    (hq : ∀ y, φ (AdelicGroupPoints.rational F G q.val * y) = φ y) (g : A) :
    avg U φ (AdelicGroupPoints.rational F G q.val * g) = avg U φ g := by
  let Δ := rationalSubgroup F G U
  let a := adelicNormalizerConj F G hUV (rational F G V q⁻¹)
  have ha := adelicNormalizerConj_mem_rationalSubgroup_iff F G hUV q⁻¹
  let e := QuotientIntegration.quotientAutomorphism Δ a ha
  have he := measurePreserving_rationalQuotientAutomorphism F G U a ha
  have hrep : ∀ h : A, avg U φ h =
      ∫ x, descendedIntegrand hinv h x ∂normalizedRationalQuotientHaarMeasure F G U := by
    intro h
    unfold ConstantTermComposition.average
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun x => (descendedIntegrand_out hinv h x).symm))
  have hfun : descendedIntegrand hinv (AdelicGroupPoints.rational F G q.val * g) =
      descendedIntegrand hinv g ∘ e := by
    funext x
    obtain ⟨n, rfl⟩ := LeftCosetSpace.mk_surjective Δ x
    change φ ((n : A) * (AdelicGroupPoints.rational F G q.val * g)) = φ ((a n : A) * g)
    have hmul : (n : A) * (AdelicGroupPoints.rational F G q.val * g) =
        AdelicGroupPoints.rational F G q.val * ((a n : A) * g) := by
      simp [a, mul_assoc]
    rw [hmul]
    exact hq _
  rw [hrep, hrep, hfun]
  exact he.integral_comp e.measurableEmbedding _

/-- Composition of averages along a factorized pair of subgroup functors: if every point
of `I` is a product of points of `M` and `Q`, then for `φ` rationally invariant under `I`
the average along `M` of `avg Q φ - avg I φ` vanishes. -/
theorem average_average_sub_eq_zero {M Q I : SubgroupFunctor G}
    [IsClosed (adelicPoints F G M : Set A)] [CompactSpace (RationalQuotient F G M)]
    [IsClosed (adelicPoints F G Q : Set A)] [CompactSpace (RationalQuotient F G Q)]
    [IsClosed (adelicPoints F G I : Set A)] [CompactSpace (RationalQuotient F G I)]
    (hMI : M ≤ I) (hQI : Q ≤ I) (hMnI : M.IsNormalizedBy I) (hQnI : Q.IsNormalizedBy I)
    (hdecomp : ∀ n : adelicPoints F G I, ∃ a : adelicPoints F G M, ∃ b : adelicPoints F G Q,
      (n : A) = (a : A) * (b : A))
    {φ : A → ℂ} (hφ : Continuous φ) (hinv : IsRationalInvariant F G I φ)
    (hφQ : Continuous (avg Q φ)) (hφI : Continuous (avg I φ)) :
    avg M (avg Q φ - avg I φ) = 0 := by
  have hinvQ : IsRationalInvariant F G Q φ := isRationalInvariant_mono hQI hinv
  have hQ_I : IsRationalInvariant F G I (avg Q φ) := by
    rintro _ ⟨q, rfl⟩ x
    exact average_rational_mul hQnI hinvQ q (fun y => hinv _ ⟨q, rfl⟩ y) x
  have hQ_M : IsRationalInvariant F G M (avg Q φ) := isRationalInvariant_mono hMI hQ_I
  have hQQ : ∀ n : adelicPoints F G Q, ∀ x, avg Q φ ((n : A) * x) = avg Q φ x :=
    average_subgroup_mul hinvQ
  have hQnM : Q.IsNormalizedBy M := fun X v u hv hu => hQnI X v u (hMI X hv) hu
  have hψI : ∀ n : adelicPoints F G I, ∀ x,
      avg M (avg Q φ) ((n : A) * x) = avg M (avg Q φ) x := by
    intro n x
    obtain ⟨a, b, hab⟩ := hdecomp n
    rw [hab, mul_assoc, average_subgroup_mul hQ_M a, average_normal_mul hQnM hQQ b]
  have hII : ∀ n : adelicPoints F G M, ∀ x, avg I φ ((n : A) * x) = avg I φ x := by
    intro n x
    exact average_subgroup_mul hinv ⟨n.val, hMI _ n.2⟩ x
  have hIinvM : IsRationalInvariant F G M (avg I φ) := fun c _ x => hII c x
  funext g
  have h1 : avg M (avg Q φ) g = avg I φ g := by
    rw [← average_eq_self hψI g]
    exact (integral_integral_out_eq F G hMI hMnI hφQ hQ_I g).trans
      (integral_integral_out_eq F G hQI hQnI hφ hinv g)
  have h2 : avg M (avg I φ) g = avg I φ g := average_eq_self hII g
  have hsub : avg M (avg Q φ - avg I φ) g = avg M (avg Q φ) g - avg M (avg I φ) g := by
    unfold ConstantTermComposition.average
    simp only [Pi.sub_apply]
    exact integral_sub (integrable_average_integrand hφQ hQ_M g)
      (integrable_average_integrand hφI hIinvM g)
  rw [hsub, h1, h2, sub_self, Pi.zero_apply]

end Average

section Radicals

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (ν : cocharacterLattice T)

/-- Standard radicals shrink as the index set grows. -/
theorem radical_le_radical (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) {J K : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) (hK : K ⊆ simpleRelativeRoots i ν) (hJK : J ⊆ K) :
    Adelic.radical i ν K ≤ Adelic.radical i ν J := by
  rw [radical_eq, radical_eq]
  exact (((standardParabolicOrder F G hG T i hi ν hν).1 J K hJ hK).2 hJK).2

/-- Every standard radical is normalized by every other standard radical. -/
theorem radical_isNormalizedBy (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) {J K : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) (hK : K ⊆ simpleRelativeRoots i ν) :
    (Adelic.radical i ν K).IsNormalizedBy (Adelic.radical i ν J) := by
  intro S g x hg hx
  have hg0 : g ∈ (Adelic.radical i ν ∅).carrier S :=
    radical_le_radical i ν hG hi hν (Set.empty_subset _) hJ (Set.empty_subset _) S hg
  have hgP : g ∈ (standardParabolic i ν K).carrier S :=
    (((standardParabolicOrder F G hG T i hi ν hν).1 ∅ K (Set.empty_subset _) hK).1.mp
      (Set.empty_subset _)) S (radical_le_parabolic i ν ∅ hg0)
  exact conj_mem_radical i ν K hgP hx

/-- Every adelic point of the radical of `J ∩ K` is a product of adelic points of the
radicals of `J` and `K`. -/
theorem exists_mul_of_mem_radical_inter (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) {J K L : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) (hK : K ⊆ simpleRelativeRoots i ν) (hL : L = J ∩ K)
    (n : adelicPoints F G (Adelic.radical i ν L)) :
    ∃ a : adelicPoints F G (Adelic.radical i ν J), ∃ b : adelicPoints F G (Adelic.radical i ν K),
      (n : AdelicGroupPoints F G) = (a : AdelicGroupPoints F G) * (b : AdelicGroupPoints F G) := by
  subst hL
  obtain ⟨x, hn⟩ := n
  change x ∈ (Adelic.radical i ν (J ∩ K)).carrier _ at hn
  rw [radical_eq] at hn
  obtain ⟨a, ha, b, hb, hab⟩ := StandardConstantTerm.standardUnipotent_inter_subset_mul
    i ν hG hi hν hJ hK _ hn
  have ha' : a ∈ adelicPoints F G (Adelic.radical i ν J) := by
    change a ∈ (Adelic.radical i ν J).carrier _
    rw [radical_eq]
    exact ha
  have hb' : b ∈ adelicPoints F G (Adelic.radical i ν K) := by
    change b ∈ (Adelic.radical i ν K).carrier _
    rw [radical_eq]
    exact hb
  exact ⟨⟨a, ha'⟩, ⟨b, hb'⟩, hab.symm⟩

/-- The adelic points of a standard radical form a closed subgroup. -/
theorem isClosed_radical (J : Set (characterLattice T)) :
    IsClosed (adelicPoints F G (Adelic.radical i ν J) : Set (AdelicGroupPoints F G)) := by
  let : IsClosedImmersion (Standard.unipotentHom i ν J).hom.hom.left :=
    Standard.isClosedSubgroup_unipotentHom i ν J
  exact isClosed_adelicPoints_range F G (Standard.unipotentHom i ν J)

/-- The rational quotient of a standard radical is compact. -/
theorem compactSpace_radical (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) {J : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) :
    CompactSpace (RationalQuotient F G (Adelic.radical i ν J)) := by
  have h := (Standard.parabolicStructure i ν hG hi hν J hJ).2.2.1
  let : IsClosedImmersion (Standard.unipotentHom i ν J).hom.hom.left :=
    Standard.isClosedSubgroup_unipotentHom i ν J
  exact compactSpace_rationalQuotient_range_unipotent F (Standard.unipotentHom i ν J)
    h.1.smooth h.1.connectedSpace h.1.isUnipotent

end Radicals

attribute [local instance] isClosed_radical

section Step

open GroupScheme.RealTorusSpace AdelicGroupPoints InfiniteAdelicGroupPoints PositiveRealTorus
  RepresentationGrowth AdelicSiegelFactors Geometry.Manifold

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}

local notation "avg" => ConstantTermComposition.average

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The `n`-th power of the decay factor of a simple root as an exponential. -/
theorem relativeCharacterDecay_pow_log (α : characterLattice T) (a : intrinsicSubgroup F T)
    (n : ℕ) :
    relativeCharacterDecay (𝟙 T) α a ^ n =
      Real.exp (-(n : ℝ) / (Module.finrank ℚ F : ℝ) * logNormHom F T a.val α) := by
  have hpos : 0 < ((normCharacter F T ((𝟙 T) ≫ α) a : ℝ≥0) : ℝ) := by
    exact_mod_cast (normCharacter F T ((𝟙 T) ≫ α) a).ne_zero.bot_lt
  rw [relativeCharacterDecay, Real.rpow_def_of_pos hpos, ← Real.exp_nat_mul, Category.id_comp]
  change Real.exp (_ * (Real.log _ * _)) = Real.exp (_ * Real.log _)
  congr 1
  ring

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Rational invariance under a represented subgroup, in the form used by the decay
estimates for unipotent constant terms. -/
theorem map_rational_mul_of_isRationalInvariant {U : GroupScheme (Spec (CommRingCat.of F))}
    (j : U ⟶ G) {φ : AdelicGroupPoints F G → ℂ}
    (h : IsRationalInvariant F G (SubgroupFunctor.range j) φ) (q : RationalGroupPoints F U)
    (x : AdelicGroupPoints F G) :
    φ (AdelicGroupPoints.map F U G j (AdelicGroupPoints.rational F U q) * x) = φ x := by
  let z : adelicPoints F G (SubgroupFunctor.range j) :=
    ⟨_, ⟨AdelicGroupPoints.rational F U q, rfl⟩⟩
  have hz : z ∈ AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j) :=
    (mem_rationalSubgroup_range_iff j z).mpr ((mem_rationalImage_iff j _).mpr ⟨q, rfl⟩)
  exact h z hz x

open scoped Classical in
/-- **One step of the telescope.** For a simple root `α ∈ S`, the difference of the averages
along the radicals of `S` and of `S \ {α}` of a function invariant under the rational points
of the radical of `S \ {α}`, evaluated at `p a k` with `p` in a compact subset of the minimal
parabolic, `a` in a weak chamber of the positive torus and `k` in a compact set, is bounded by
the `n`-th power of the decay factor of `α` at `a` times a bound for the right derivatives of
order `n` of the function. -/
theorem step_decay (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) {d N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    (ρ : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (L : Subgroup (FiniteAdelicGroupPoints F G))
    (hL : IsOpen (L : Set (FiniteAdelicGroupPoints F G)))
    (S : Set (characterLattice T)) (hS : S ⊆ simpleRelativeRoots i ν)
    (α : characterLattice T) (hα : α ∈ S) (B : ℝ) (Ω Kc : Set (AdelicGroupPoints F G))
    (hΩ : IsCompact Ω) (hKc : IsCompact Kc)
    (hΩP : Ω ⊆ MonoidHom.range (ContinuousMonoidHom.toMonoidHom
      (AdelicGroupPoints.map F _ G (Standard.parabolicHom i ν ∅)))) (n : ℕ) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ g : AdelicGroupPoints F G → ℂ, Continuous g →
      (∀ b : FiniteAdelicGroupPoints F G, ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞
        (fun y : InfiniteAdelicGroupPoints F G => g (pair F G y b))) →
      (∀ l ∈ L, ∀ y, g (y * ofFinite F G l) = g y) →
      IsRationalInvariant F G (Adelic.radical i ν (S \ {α})) g →
      (∀ w : List (smoothModel F d), ∃ C : ℝ, 0 ≤ C ∧
        ∀ y, ‖adelicIteratedDirectionalValue hs w g y‖ ≤ C) →
      ∀ M : ℝ, 0 ≤ M → (∀ w : List (Fin (Module.finrank ℝ (smoothModel F d))), w.length = n →
        ∀ y, ‖adelicIteratedDirectionalValue hs (w.map (Module.finBasis ℝ (smoothModel F d))) g y‖
          ≤ M) →
      ∀ p ∈ Ω, ∀ a : intrinsicSubgroup F T, (∀ β ∈ S, -B ≤ logNormHom F T a.val β) →
      ∀ k ∈ Kc,
        ‖avg (Adelic.radical i ν S) g (p * positiveMap F G T i T (𝟙 T) a * k) -
          avg (Adelic.radical i ν (S \ {α})) g (p * positiveMap F G T i T (𝟙 T) a * k)‖ ≤
          C₁ * relativeCharacterDecay (𝟙 T) α a ^ n * M := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let Δ₀ := simpleRelativeRoots i ν
  let M' := Δ₀ \ {α}
  let U := Standard.unipotentScheme i ν M'
  let j := Standard.unipotentHom i ν M'
  let : IsAffine U.X.left := @isAffine_of_isAffineHom _ _ U.X.hom
    (Standard.isClosedSubgroup_unipotentHom i ν M').isAffineHom_source inferInstance
  let : IsClosedImmersion j.hom.hom.left := Standard.isClosedSubgroup_unipotentHom i ν M'
  have hS' : S \ {α} ⊆ Δ₀ := sdiff_subset.trans hS
  have hM' : M' ⊆ Δ₀ := sdiff_subset
  have hSM : S \ {α} ⊆ M' := sdiff_subset_sdiff_left hS
  let b₀ : ℝ≥0 := ⟨Real.exp (-B), (Real.exp_pos _).le⟩
  have hb₀ : 0 < b₀ := NNReal.coe_pos.mp (Real.exp_pos _)
  let b : ℝ≥0ˣ := Units.mk0 b₀ hb₀.ne'
  let Ch := standardLeviWeakChamber F T S b
  have hbLog : Real.log ((b : ℝ≥0) : ℝ) = -B := Real.log_exp _
  have hch (a : intrinsicSubgroup F T) (ha : ∀ β ∈ S, -B ≤ logNormHom F T a.val β) :
      a ∈ Ch := by
    intro β hβ
    rw [Category.id_comp]
    apply Units.val_le_val.mp
    apply NNReal.coe_le_coe.mp
    have ha0 : 0 < ((normCharacter F T β a : ℝ≥0) : ℝ) := by
      exact_mod_cast (normCharacter F T β a).ne_zero.bot_lt
    change Real.exp (-B) ≤ _
    rw [← Real.exp_log ha0]
    exact Real.exp_le_exp.mpr (ha β hβ)
  let Df : ℝ := Module.finrank ℚ F
  have hDf : 0 < Df := Nat.cast_pos.mpr Module.finrank_pos
  let ε (a : Ch) := relativeCharacterDecay (𝟙 T) α a.val
  have hε (a : Ch) : 0 ≤ ε a := (relativeCharacterDecay_pos (𝟙 T) α a.val).le
  have hεB (a : Ch) : ε a ≤ Real.exp (B / Df) := by
    have ha := a.prop α hα
    rw [Category.id_comp] at ha
    have hbpos : 0 < ((b : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr hb₀
    have hlo := Real.log_le_log hbpos (by exact_mod_cast Units.val_le_val.mpr ha)
    rw [hbLog] at hlo
    have hEq := relativeCharacterDecay_pow_log α a.val 1
    simp only [pow_one, Nat.cast_one] at hEq
    rw [show ε a = relativeCharacterDecay (𝟙 T) α a.val from rfl, hEq]
    apply Real.exp_le_exp.mpr
    change -B ≤ logNormHom F T a.val.val α at hlo
    rw [show -(1 : ℝ) / Df * logNormHom F T a.val.val α =
      (-logNormHom F T a.val.val α) / Df by ring]
    exact div_le_div_of_nonneg_right (by linarith) hDf.le
  obtain ⟨s, Ψ, hΨ₀, hΨ, hContraction⟩ := exists_standardLeviContractionModulo hG hi hν hs
    S hS α hα b Ω hΩ hΩP
  have hgeom := (Standard.parabolicStructure i ν hG hi hν M' hM').2.2.1
  let Yf := (finite F G '' Ω) * (finite F G '' Kc)
  have hYf : IsCompact Yf :=
    (hΩ.image (finite F G).continuous).mul (hKc.image (finite F G).continuous)
  have hxfin (p : AdelicGroupPoints F G) (hp : p ∈ Ω) (a : intrinsicSubgroup F T)
      (k : AdelicGroupPoints F G) (hk : k ∈ Kc) :
      finite F G (p * positiveMap F G T i T (𝟙 T) a * k) ∈ Yf := by
    have ha := finite_positiveMap F G T i T (𝟙 T) hi.isSplitSubtorus.1 a
    rw [map_mul, map_mul, ha, mul_one]
    exact Set.mul_mem_mul (mem_image_of_mem _ hp) (mem_image_of_mem _ hk)
  obtain ⟨K₁, -, -, C₁, hC₁, hIter⟩ := adelicUnipotentDecayModulo j hs Ω
    (fun a : Ch => positiveMap F G T i T (𝟙 T) a.val)
    (MonoidHom.range (ContinuousMonoidHom.toMonoidHom
      (AdelicGroupPoints.map F (Standard.unipotentScheme i ν S) G (Standard.unipotentHom i ν S))))
    Ψ ε inferInstance hgeom.1.smooth hgeom.1.connectedSpace hgeom.1.isUnipotent hε
    ⟨_, (Real.exp_pos _).le, hεB⟩ hContraction hΨ₀ hΨ Yf hYf L hL n Kc hKc
  refine ⟨2 * C₁, by positivity, ?_⟩
  intro g hg hgS hgL hgR hgB M hM hgM p hp a ha k hk
  have := compactSpace_radical i ν hG hi hν hS
  have := compactSpace_radical i ν hG hi hν hS'
  have := compactSpace_radical i ν hG hi hν hM'
  let jS := Standard.unipotentHom i ν S
  let jR := Standard.unipotentHom i ν (S \ {α})
  let : IsClosedImmersion jS.hom.hom.left := Standard.isClosedSubgroup_unipotentHom i ν S
  let : IsClosedImmersion jR.hom.hom.left :=
    Standard.isClosedSubgroup_unipotentHom i ν (S \ {α})
  have hgeomS := (Standard.parabolicStructure i ν hG hi hν S hS).2.2.1
  have hgeomR := (Standard.parabolicStructure i ν hG hi hν (S \ {α}) hS').2.2.1
  have hRS : Adelic.radical i ν S ≤ Adelic.radical i ν (S \ {α}) :=
    radical_le_radical i ν hG hi hν hS' hS sdiff_subset
  have hRM : Adelic.radical i ν M' ≤ Adelic.radical i ν (S \ {α}) :=
    radical_le_radical i ν hG hi hν hS' hM' hSM
  have hgS' : IsRationalInvariant F G (Adelic.radical i ν S) g := isRationalInvariant_mono hRS hgR
  have hgM' : IsRationalInvariant F G (Adelic.radical i ν M') g := isRationalInvariant_mono hRM hgR
  have hbound : ∀ w : List (smoothModel F d), ∃ C : ℝ, 0 ≤ C ∧ ∀ (_ : Unit) y,
      ‖adelicIteratedDirectionalValue hs w g y‖ ≤ C * adelicHeight F G ρ y ^ (0 : ℝ) * 1 := by
    intro w
    obtain ⟨C, hC, hb⟩ := hgB w
    exact ⟨C, hC, fun _ y => by simpa only [Real.rpow_zero, mul_one] using hb y⟩
  obtain ⟨hcS, hsS, hLS, hcomS, -⟩ := adelicConstantTermDirectionalGrowth jS hs ρ
    hgeomS.1.smooth hgeomS.1.connectedSpace hgeomS.1.isUnipotent hN L hL Unit (fun _ => g)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ => hg) (fun _ => hgS)
    (fun _ r y => map_rational_mul_of_isRationalInvariant jS hgS' r y) (fun _ => hgL) 0 le_rfl
    hbound
  obtain ⟨hcR, hsR, hLR, hcomR, -⟩ := adelicConstantTermDirectionalGrowth jR hs ρ
    hgeomR.1.smooth hgeomR.1.connectedSpace hgeomR.1.isUnipotent hN L hL Unit (fun _ => g)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ => hg) (fun _ => hgS)
    (fun _ r y => map_rational_mul_of_isRationalInvariant jR hgR r y) (fun _ => hgL) 0 le_rfl
    hbound
  let h := subgroupConstantTerm F jS g - subgroupConstantTerm F jR g
  have hcS' : Continuous (subgroupConstantTerm F jS g) := hcS ()
  have hcR' : Continuous (subgroupConstantTerm F jR g) := hcR ()
  have hsS' : ∀ b : FiniteAdelicGroupPoints F G, ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞
      (fun y : InfiniteAdelicGroupPoints F G => subgroupConstantTerm F jS g (pair F G y b)) :=
    hsS ()
  have hsR' : ∀ b : FiniteAdelicGroupPoints F G, ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞
      (fun y : InfiniteAdelicGroupPoints F G => subgroupConstantTerm F jR g (pair F G y b)) :=
    hsR ()
  have hhc : Continuous h := hcS'.sub hcR'
  have hhS : ∀ b : FiniteAdelicGroupPoints F G, ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞
      (fun y : InfiniteAdelicGroupPoints F G => h (pair F G y b)) :=
    fun b => (hsS' b).sub (hsR' b)
  have hhL : ∀ l ∈ L, ∀ y, h (y * ofFinite F G l) = h y := by
    intro l hl y
    change subgroupConstantTerm F jS g (y * ofFinite F G l) -
      subgroupConstantTerm F jR g (y * ofFinite F G l) = _
    rw [hLS () l hl y, hLR () l hl y]
    rfl
  have hhRat : IsRationalInvariant F G (Adelic.radical i ν M') h := by
    rintro _ ⟨q, rfl⟩ y
    have hmem : AdelicGroupPoints.rational F G q.val ∈
        adelicPoints F G (Adelic.radical i ν (S \ {α})) :=
      hRM _ (AdelicSubgroupPoints.rational F G (Adelic.radical i ν M') q).2
    have h1 := average_rational_mul (radical_isNormalizedBy i ν hG hi hν hM' hS) hgS' q
      (fun y => hgM' _ ⟨q, rfl⟩ y) y
    have h2 : avg (Adelic.radical i ν (S \ {α})) g (AdelicGroupPoints.rational F G q.val * y) =
        avg (Adelic.radical i ν (S \ {α})) g y :=
      average_subgroup_mul hgR ⟨AdelicGroupPoints.rational F G q.val, hmem⟩ y
    exact congrArg₂ (· - ·) h1 h2
  have hhL₀ : ∀ l ∈ MonoidHom.range (ContinuousMonoidHom.toMonoidHom
      (AdelicGroupPoints.map F (Standard.unipotentScheme i ν S) G (Standard.unipotentHom i ν S))),
      ∀ y, h (l * y) = h y := by
    rintro _ ⟨u, rfl⟩ y
    have hl : AdelicGroupPoints.map F _ G (Standard.unipotentHom i ν S) u ∈
        adelicPoints F G (Adelic.radical i ν S) := ⟨u, rfl⟩
    have h1 := average_subgroup_mul hgS' ⟨_, hl⟩ y
    have h2 := average_subgroup_mul hgR ⟨_, hRS _ hl⟩ y
    exact congrArg₂ (· - ·) h1 h2
  have hinter : S \ {α} = M' ∩ S := by
    ext β
    simp only [M', Δ₀, mem_sdiff, mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hS h1, h2⟩, h1⟩
    · rintro ⟨⟨-, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  have hhCT : subgroupConstantTerm F j h = 0 :=
    average_average_sub_eq_zero hRM hRS (radical_isNormalizedBy i ν hG hi hν hS' hM')
      (radical_isNormalizedBy i ν hG hi hν hS' hS)
      (fun n => exists_mul_of_mem_radical_inter i ν hG hi hν hM' hS hinter n) hg hgR hcS' hcR'
  have hDer : ∀ v : List (Fin (Module.finrank ℝ (smoothModel F d))), v.length = n → ∀ y,
      ‖adelicIteratedDirectionalValue hs (v.map (Module.finBasis ℝ (smoothModel F d))) h y‖ ≤
        2 * M := by
    intro v hw y
    set w := v.map (Module.finBasis ℝ (smoothModel F d))
    have hcS₁ : adelicIteratedDirectionalValue hs w (subgroupConstantTerm F jS g) =
        subgroupConstantTerm F jS (adelicIteratedDirectionalValue hs w g) := hcomS () w
    have hcR₁ : adelicIteratedDirectionalValue hs w (subgroupConstantTerm F jR g) =
        subgroupConstantTerm F jR (adelicIteratedDirectionalValue hs w g) := hcomR () w
    have hsub := StandardParabolicFamily.adelicIteratedDirectionalValue_sub hs w _ _ hsS' hsR'
    rw [hsub, Pi.sub_apply, hcS₁, hcR₁]
    have hb1 : ‖subgroupConstantTerm F jS (adelicIteratedDirectionalValue hs w g) y‖ ≤ M :=
      norm_average_le (U := Adelic.radical i ν S) (hgM v hw) y
    have hb2 : ‖subgroupConstantTerm F jR (adelicIteratedDirectionalValue hs w g) y‖ ≤ M :=
      norm_average_le (U := Adelic.radical i ν (S \ {α})) (hgM v hw) y
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ M + M := add_le_add hb1 hb2
      _ = 2 * M := by ring
  have key := hIter p hp ⟨a, hch a ha⟩ k hk (hxfin p hp a k hk) h hhc hhS
    (map_rational_mul_of_isRationalInvariant j hhRat) hhL hhL₀ hhCT (2 * M) (by positivity)
    (fun _ _ _ v hv => hDer v hv _)
  calc _ = ‖h (p * positiveMap F G T i T (𝟙 T) a * k)‖ := rfl
    _ ≤ C₁ * ε ⟨a, hch a ha⟩ ^ n * (2 * M) := key
    _ = 2 * C₁ * relativeCharacterDecay (𝟙 T) α a ^ n * M := by
      simp only [ε]
      ring

end Step

section Kernel

open AdelicGroupPoints AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (ν : cocharacterLattice T)

local notation "A" => AdelicGroupPoints F G
local notation "avg" => ConstantTermComposition.average

/-- A rational sum over `P` whose terms vanish off a subgroup `Q ≤ P` is the sum over the
ambient group `Γ ≥ Q` of the terms selected by `s ∩ Q`, with the character factored out. -/
theorem rationalSum_eq_mul {X : Type*} [Group X] (P Q Γ : Subgroup X) (hQP : Q ≤ P)
    (hQΓ : Q ≤ Γ) (θ : X ≃* X) (χ : X →* Circle) (f₁ : X → ℂ) (s : Set X) (x y n : X)
    (hsupp : ∀ p ∈ P, p ∈ s → f₁ (x⁻¹ * p * θ (n * y)) ≠ 0 → p ∈ Q) :
    rationalSum P θ χ f₁ s x y n = (χ y : ℂ) * rationalSum Γ θ 1 f₁ (s ∩ Q) x (n * y) 1 := by
  unfold rationalSum
  let g : X → ℂ := (s ∩ (Q : Set X)).indicator fun d => f₁ (x⁻¹ * d * θ (n * y))
  have h1 (p : P) : s.indicator (fun d => (χ y : ℂ) * f₁ (x⁻¹ * d * θ (n * y))) p.val =
      (χ y : ℂ) * g p.val := by
    by_cases hs : p.val ∈ s
    · rw [Set.indicator_of_mem hs]
      by_cases hf : f₁ (x⁻¹ * p.val * θ (n * y)) = 0
      · rw [hf, mul_zero, show g p.val = 0 from Set.indicator_apply_eq_zero.mpr fun _ => hf,
          mul_zero]
      · rw [show g p.val = f₁ (x⁻¹ * p.val * θ (n * y)) from
          Set.indicator_of_mem (show p.val ∈ s ∩ (Q : Set X) from ⟨hs, hsupp p.val p.2 hs hf⟩) _]
    · rw [Set.indicator_of_notMem hs,
        show g p.val = 0 from Set.indicator_of_notMem (fun h => hs h.1) _, mul_zero]
  have h2 (p : Γ) : (s ∩ (Q : Set X)).indicator
      (fun d => ((1 : X →* Circle) (n * y) : ℂ) * f₁ (x⁻¹ * d * θ (1 * (n * y)))) p.val =
      g p.val := by
    simp only [g, MonoidHom.one_apply, Circle.coe_one, one_mul]
  rw [tsum_congr h1, tsum_congr h2, tsum_mul_left]
  congr 1
  have hg : Function.support g ⊆ Q := fun d hd => (Set.support_indicator_subset hd).2
  exact (tsum_subtype_eq_of_support_subset (hg.trans fun _ h => hQP h)).trans
    (tsum_subtype_eq_of_support_subset (hg.trans fun _ h => hQΓ h)).symm

/-- The parabolic kernel at a diagonal point is the character times the radical average of a
function `φ`, once the integrand at every point of the radical is that multiple of `φ`. -/
theorem kernel_eq_mul_average (hG : IsConnectedReductive G) (J : Set (characterLattice T))
    (θ : G ≅ G) (χ : A →* Circle) (f : A → ℂ) (s : Set A) (x : A) (φ : A → ℂ)
    (h : ∀ n ∈ Adelic.unipotent i ν J, rationalSum (Adelic.parabolic i ν J)
      (adelicPointsIso F θ).toMulEquiv χ (Adelic.average hG f) s x x n = (χ x : ℂ) * φ (n * x)) :
    Adelic.kernel i ν hG J θ χ f s x x = (χ x : ℂ) * avg (Adelic.radical i ν J) φ x := by
  unfold Adelic.kernel parabolicKernel quotientSum ConstantTermComposition.average
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => h _ (Quotient.out q).2)

/-- If the centre average of `f` does not vanish at `g`, a central translate of `g` lies in
the closed support of `f`. -/
theorem exists_mem_tsupport_of_average_ne_zero (hG : IsConnectedReductive G) (f : A → ℂ)
    (g : A) (h : Adelic.average hG f g ≠ 0) :
    ∃ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, z * g ∈ tsupport f := by
  by_contra hne
  push Not at hne
  apply h
  unfold Adelic.average GeometricKernel.centralAverage
  exact integral_eq_zero_of_ae
    (Filter.Eventually.of_forall fun z => image_eq_zero_of_notMem_tsupport (hne z.val z.2))

/-- Rational images of standard parabolics grow with the index set. -/
theorem parabolic_le_parabolic (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) {J K : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) (hK : K ⊆ simpleRelativeRoots i ν) (hJK : J ⊆ K) :
    Adelic.parabolic i ν J ≤ Adelic.parabolic i ν K := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := (mem_parabolic_iff i ν J y).mp hy
  exact (mem_parabolic_iff i ν K _).mpr
    ⟨q, (((standardParabolicOrder F G hG T i hi ν hν).1 J K hJ hK).1.mp hJK) _ hq, rfl⟩

/-- The sum over the rational points of `s ∩ P_R(F)` is invariant under left translation by
the rational points of the radical of `R`, when `θ` preserves `P_R` and `s` is stable under
right translation of `P_R(F)` by `θ` of the rational points of the radical. -/
theorem isRationalInvariant_rationalSum (R : Set (characterLattice T)) (θ : G ≅ G)
    (hP : ∀ p : A, adelicPointsIso F θ p ∈ Adelic.parabolic i ν R ↔ p ∈ Adelic.parabolic i ν R)
    (s : Set A) (hs : ∀ d ∈ Adelic.parabolic i ν R, ∀ u : Adelic.lattice i ν R,
      d * adelicPointsIso F θ u.val.val ∈ s ↔ d ∈ s) (f₁ : A → ℂ) (x : A) :
    IsRationalInvariant F G (Adelic.radical i ν R) (fun z => rationalSum
      (AdelicGroupPoints.rationalSubgroup F G) (adelicPointsIso F θ).toMulEquiv 1 f₁
      (s ∩ Adelic.parabolic i ν R) x z 1) := by
  intro c hc z
  have hcP : adelicPointsIso F θ c.val ∈ Adelic.parabolic i ν R :=
    (hP _).mpr (lattice_mem_parabolic i ν R ⟨c, hc⟩)
  let gθ : AdelicGroupPoints.rationalSubgroup F G := ⟨_, parabolic_le_rational i ν R hcP⟩
  have hmem (p : A) : p * adelicPointsIso F θ c.val ∈ s ∩ (Adelic.parabolic i ν R : Set A) ↔
      p ∈ s ∩ (Adelic.parabolic i ν R : Set A) := by
    simp only [Set.mem_inter_iff, SetLike.mem_coe]
    by_cases hp : p ∈ Adelic.parabolic i ν R
    · have h1 := hs p hp ⟨c, hc⟩
      have h2 : p * adelicPointsIso F θ c.val ∈ Adelic.parabolic i ν R :=
        Subgroup.mul_mem _ hp hcP
      exact ⟨fun h => ⟨h1.mp h.1, hp⟩, fun h => ⟨h1.mpr h.1, h2⟩⟩
    · have h2 : p * adelicPointsIso F θ c.val ∉ Adelic.parabolic i ν R := fun h =>
        hp (by simpa using Subgroup.mul_mem _ h (Subgroup.inv_mem _ hcP))
      exact ⟨fun h => absurd h.2 h2, fun h => absurd h.2 hp⟩
  unfold rationalSum
  refine Eq.trans ?_ ((Equiv.mulRight gθ).tsum_eq _)
  refine tsum_congr fun p => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, gθ]
  by_cases hp : (p : A) ∈ s ∩ (Adelic.parabolic i ν R : Set A)
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((hmem _).mpr hp)]
    simp only [MonoidHom.one_apply, Circle.coe_one, one_mul, map_mul, mul_assoc]
    rfl
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt (hmem _).mp hp)]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The compact prefix of a Siegel set lies in the minimal standard parabolic. -/
theorem compactPrefix_subset_parabolic
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅)) :
    compactPrefix F G T i ν (canonicalStandardFactors F G T i ν) C ⊆
      MonoidHom.range (ContinuousMonoidHom.toMonoidHom
        (AdelicGroupPoints.map F _ G (Standard.parabolicHom i ν ∅))) := by
  let Q := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (Adeles F)))
  rintro _ ⟨_, ⟨n, _, rfl⟩, _, ⟨m, _, rfl⟩, rfl⟩
  apply (mem_range_map_iff_of_isRepresentedBy F (Standard.isRepresentedBy_parabolicHom i ν ∅)
    _).mpr
  apply Subgroup.mul_mem
  · exact standardUnipotent_le_standardParabolic i ν ∅ Q
      (unipotent_mem_standard F G T i ν (canonicalStandardFactors F G T i ν) n)
  · exact standardLevi_le_standardParabolic i ν ∅ Q
      (levi_mem_standard F G T i ν (canonicalStandardFactors F G T i ν) m.val)

end Kernel

end Langlands.TraceFormula.GeometricKernel.Adelic.RadicalDecayProof

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global Global.AdelicSubgroupPoints
  Global.ConstantTermComposition AdelicGroupPoints InfiniteAdelicGroupPoints PositiveRealTorus
  RepresentationGrowth AdelicSiegelFactors ArthurParabolicSpaces ArthurTruncation TwistedParabolic
  RadicalDecayProof

attribute [local instance] RadicalDecayProof.isClosed_radical

set_option maxHeartbeats 1000000 in
/-- **Decay of a difference of radical averages.** On the relative Siegel set, the difference
of the parabolic kernels of `S ⊇ R` at a diagonal point decays like any exponential of the
smallest omitted simple height, with a fixed polynomial loss in the matrix height. -/
theorem radicalDecay : RadicalDecayStatement := by
  intro hSS hKG F _ _ G _ _ _ hG T i _ hi ν hν θ hθ b hb K hK hρ C hC N ρ hN hρcl A f hf r
  classical
  let d := hG.smoothDimension
  have hs : SmoothOfRelativeDimension d G.X.hom := IsConnectedReductive.smoothDimension_spec hG
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  obtain ⟨c₀, hc₀, hsupp⟩ := hSS F G hG T i hi ν hν θ hθ b hb K hK hρ C hC (tsupport f) hf.2.1 r
  obtain ⟨L, e, hL, hreg, hgrowth⟩ := hKG F G hG d hs N ρ hN hρcl θ f hf
  refine ⟨c₀ + 1, e, by linarith, fun m => ?_⟩
  let Δ₀ := simpleRelativeRoots i ν
  have hfin : Δ₀.Finite := hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν
  have hDf : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  let n := m * Module.finrank ℚ F
  let Ω := compactPrefix F G T i ν (canonicalStandardFactors F G T i ν) C
  have hΩ : IsCompact Ω := isCompact_compactPrefix F G T i ν (canonicalStandardFactors F G T i ν) C
  have hΩP := compactPrefix_subset_parabolic i ν C
  have hKc : IsCompact (C.compactSubgroup : Set A) := C.compact_compactSubgroup
  let Idx := {p : Set (characterLattice T) × characterLattice T // p.1 ⊆ Δ₀ ∧ p.2 ∈ p.1}
  have : Finite Idx :=
    ((hfin.finite_subsets.prod hfin).subset fun p hp => ⟨hp.1, hp.1 hp.2⟩).to_subtype
  let := Fintype.ofFinite Idx
  choose cst hcst hstep using fun p : Idx => step_decay hG hi hν hs ρ hN L hL p.val.1 p.prop.1
    p.val.2 p.prop.2 r Ω C.compactSubgroup hΩ hKc hΩP n
  let Ctot := ∑ p, cst p
  have hCtot : 0 ≤ Ctot := Finset.sum_nonneg fun p _ => hcst p
  let basisG := Module.finBasis ℝ (smoothModel F d)
  choose Cw hCw hw using fun w : Fin n → Fin (Module.finrank ℝ (smoothModel F d)) =>
    hgrowth ((List.ofFn w).map basisG)
  let Cword := ∑ w, Cw w
  have hCword : 0 ≤ Cword := Finset.sum_nonneg fun w _ => hCw w
  let Δcard := hfin.toFinset.card
  refine ⟨(Δcard : ℝ) * Ctot * Cword,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCtot) hCword, ?_⟩
  intro I I' hII' R S χ s hmask x hx hxN H hr t ht hSR
  have hR0 : R ⊆ Δ₀ := roots_subset _ I
  have hS0 : S ⊆ Δ₀ := roots_subset _ I'
  have hRS : R ⊆ S := fun a ⟨h, hI⟩ => ⟨h, hII' hI⟩
  obtain ⟨nn, hnn, mm, hmm, a, -, k, hk, hxe⟩ := (mem_siegelSet_iff hi hK hρ C ∅ 0 x).mp hx
  have hHx : H = height hi hK hρ (positiveTorusMap F i a) := by
    have h := height_siegel_product hG hi hν hK hρ nn mm a (hC ▸ hk)
    rw [hxe] at h
    exact h
  have hev (α : characterLattice T) : eval T α H = logNormHom F T a.val α := by
    rw [hHx, eval_height_positiveTorusMap]
    rfl
  let p := map F _ G (Standard.unipotentHom i ν ∅) nn * map F _ G (Standard.leviHom i ν ∅) mm.val
  have hp : p ∈ Ω := Set.mem_mul.mpr ⟨_, ⟨nn, hnn, rfl⟩, _, ⟨mm, hmm, rfl⟩, rfl⟩
  have hxp : p * positiveMap F G T i T (𝟙 T) a * k = x := hxe
  let s' := s ∩ (Adelic.parabolic i ν R : Set A)
  let φ : A → ℂ := fun z => rationalSum (AdelicGroupPoints.rationalSubgroup F G)
    (adelicPointsIso F θ).toMulEquiv 1 (Adelic.average hG f) s' x z 1
  obtain ⟨hφc, hφs, hφL⟩ := hreg s' x
  have hPR : ∀ q : A, adelicPointsIso F θ q ∈ Adelic.parabolic i ν R ↔
      q ∈ Adelic.parabolic i ν R := by
    have h := (hb (roots b.perm I) (roots_subset _ I)).1
    rw [image_roots b I] at h
    exact adelicPointsIso_mem_parabolic i ν _ θ h
  have hφR : IsRationalInvariant F G (Adelic.radical i ν R) φ :=
    isRationalInvariant_rationalSum i ν R θ hPR s hmask _ x
  have hkS : Adelic.kernel i ν hG S θ χ f s x x =
      (χ x : ℂ) * ConstantTermComposition.average (Adelic.radical i ν S) φ x := by
    refine kernel_eq_mul_average i ν hG S θ χ f s x φ fun u hu => ?_
    refine rationalSum_eq_mul _ _ _ (parabolic_le_parabolic i ν hG hi hν hR0 hS0 hRS)
      (parabolic_le_rational i ν R) _ _ _ s x x u fun q hq _ hf0 => ?_
    obtain ⟨z, hz, hzt⟩ := exists_mem_tsupport_of_average_ne_zero hG f _ hf0
    exact (hsupp I' x hx hxN hr q hq u hu z hz hzt).2 R hRS fun α hα => by linarith [hSR α hα]
  have hkR : Adelic.kernel i ν hG R θ χ f s x x =
      (χ x : ℂ) * ConstantTermComposition.average (Adelic.radical i ν R) φ x :=
    kernel_eq_mul_average i ν hG R θ χ f s x φ fun u _ =>
      rationalSum_eq_mul _ _ _ le_rfl (parabolic_le_rational i ν R) _ _ _ s x x u
        fun _ hq _ _ => hq
  let Hx := RepresentationGrowth.adelicHeight F G ρ x
  have hHx0 : 0 ≤ Hx ^ e := pow_nonneg (zero_le_one.trans (one_le_adelicHeight F G ρ hN x)) e
  let M := Cword * Hx ^ e
  have hM : 0 ≤ M := mul_nonneg hCword hHx0
  have hφM : ∀ v : List (Fin (Module.finrank ℝ (smoothModel F d))), v.length = n → ∀ y,
      ‖adelicIteratedDirectionalValue hs (v.map basisG) φ y‖ ≤ M := by
    intro v hv y
    let word : Fin n → Fin (Module.finrank ℝ (smoothModel F d)) :=
      fun j => v.get (Fin.cast hv.symm j)
    have hwEq : List.ofFn word = v :=
      List.ext_get (by simp [hv]) fun j _ _ => by simp [word]
    rw [← hwEq]
    exact (hw word s' x y).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := Cw) (fun w _ => hCw w) (Finset.mem_univ _)) hHx0)
  have hφB : ∀ w : List (smoothModel F d), ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ y, ‖adelicIteratedDirectionalValue hs w φ y‖ ≤ C' := by
    intro w
    obtain ⟨B', hB', hb'⟩ := hgrowth w
    exact ⟨B' * Hx ^ e, mul_nonneg hB' hHx0, fun y => hb' s' x y⟩
  have hRfin : R.Finite := hfin.subset hR0
  have hSfin : S.Finite := hfin.subset hS0
  let RF := hRfin.toFinset
  let SF := hSfin.toFinset
  have hRSF : RF ⊆ SF := Set.Finite.toFinset_subset_toFinset.mpr hRS
  let Φ (S' : Finset (characterLattice T)) : ℂ :=
    ConstantTermComposition.average (Adelic.radical i ν (S' : Set (characterLattice T))) φ x
  have hstep' : ∀ S' : Finset (characterLattice T), RF ⊆ S' → S' ⊆ SF → ∀ α ∈ S', α ∉ RF →
      ‖Φ S' - Φ (S'.erase α)‖ ≤ Ctot * Real.exp (-(m : ℝ) * t) * M := by
    intro S' hRS' hS'S α hα hαR
    have hS'S0 : (S' : Set (characterLattice T)) ⊆ S := fun β hβ => hSfin.mem_toFinset.mp (hS'S hβ)
    let q : Idx := ⟨((S' : Set (characterLattice T)), α), hS'S0.trans hS0, hα⟩
    have hRα : R ⊆ (S' : Set (characterLattice T)) \ {α} := fun β hβ =>
      ⟨hRS' (hRfin.mem_toFinset.mpr hβ), fun h => hαR (by
        rw [← Set.mem_singleton_iff.mp h]
        exact hRfin.mem_toFinset.mpr hβ)⟩
    have hφα : IsRationalInvariant F G
        (Adelic.radical i ν ((S' : Set (characterLattice T)) \ {α})) φ :=
      isRationalInvariant_mono (radical_le_radical i ν hG hi hν hR0
        (sdiff_subset.trans (hS'S0.trans hS0)) hRα) hφR
    have hlow : ∀ β ∈ (S' : Set (characterLattice T)), -r ≤ logNormHom F T a.val β :=
      fun β hβ => (hev β) ▸ hr β (hS'S0 hβ)
    have key := hstep q φ hφc hφs hφL hφα hφB M hM hφM p hp a hlow k hk
    rw [hxp] at key
    have hαS : α ∈ S := hS'S0 hα
    have hαR' : α ∉ R := fun h => hαR (hRfin.mem_toFinset.mpr h)
    have hdec : relativeCharacterDecay (𝟙 T) α a ^ n ≤ Real.exp (-(m : ℝ) * t) := by
      rw [relativeCharacterDecay_pow_log, ← hev α]
      apply Real.exp_le_exp.mpr
      have h1 : t ≤ eval T α H := hSR α ⟨hαS, hαR'⟩
      have h2 : -((n : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ) * eval T α H =
          -(m : ℝ) * eval T α H := by
        simp only [n, Nat.cast_mul]
        field_simp
      rw [h2]
      exact mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr (Nat.cast_nonneg m))
    have hcq : cst q ≤ Ctot :=
      Finset.single_le_sum (f := cst) (fun p _ => hcst p) (Finset.mem_univ q)
    have hΦ : Φ S' - Φ (S'.erase α) =
        ConstantTermComposition.average (Adelic.radical i ν (S' : Set (characterLattice T))) φ x -
          ConstantTermComposition.average
            (Adelic.radical i ν ((S' : Set (characterLattice T)) \ {α})) φ x := by
      simp only [Φ, Finset.coe_erase]
    rw [hΦ]
    calc _ ≤ cst q * relativeCharacterDecay (𝟙 T) α a ^ n * M := key
      _ ≤ Ctot * Real.exp (-(m : ℝ) * t) * M := by
        apply mul_le_mul_of_nonneg_right _ hM
        exact mul_le_mul hcq hdec (pow_nonneg (relativeCharacterDecay_pos (𝟙 T) α a).le _)
          hCtot
  have htel := norm_sub_le_card_mul Φ RF SF hRSF _ hstep'
  have hΦS : Φ SF = ConstantTermComposition.average (Adelic.radical i ν S) φ x := by
    simp only [Φ, SF, Set.Finite.coe_toFinset]
  have hΦR : Φ RF = ConstantTermComposition.average (Adelic.radical i ν R) φ x := by
    simp only [Φ, RF, Set.Finite.coe_toFinset]
  rw [hΦS, hΦR] at htel
  have hcard : ((SF \ RF).card : ℝ) ≤ Δcard := by
    exact_mod_cast Finset.card_le_card fun β hβ =>
      hfin.mem_toFinset.mpr (hS0 (hSfin.mem_toFinset.mp (Finset.mem_sdiff.mp hβ).1))
  rw [hkS, hkR, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
  calc _ ≤ ((SF \ RF).card : ℝ) * (Ctot * Real.exp (-(m : ℝ) * t) * M) := htel
    _ ≤ Δcard * (Ctot * Real.exp (-(m : ℝ) * t) * M) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg hCtot (Real.exp_pos _).le) hM)
    _ = Δcard * Ctot * Cword * Hx ^ e * Real.exp (-(m : ℝ) * t) := by
      simp only [M]
      ring

end Langlands.TraceFormula.GeometricKernel.Adelic
