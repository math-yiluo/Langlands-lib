import Langlands.TraceFormula.GeometricKernel.GLTwoArthur
import Langlands.Endoscopy.Truncation.KernelFinitenessProof
import Langlands.Global.AdelicNormOneQuotientClosedEmbedding
import Langlands.Global.AdelicPositiveImageClosed
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Group.GL.SingletonBlocks

/-! # The split Borel kernel as a full radical integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme AdelicGroupPoints QuotientIntegration

namespace ArthurProof

/-- Local finiteness of the two rational indices on compact sets of the radical
implies a uniform finite set of diagonal indices and compact radical support. -/
private theorem support_bounds {U M : Type} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] [LocallyCompactSpace U]
    (L : Subgroup U) [CompactSpace (LeftCosetSpace L)] (R : M → U → ℂ)
    (hfin : ∀ B : Set U, IsCompact B →
      {p : L × M | ∃ b ∈ B, R p.2 (p.1.val * b) ≠ 0}.Finite) :
    ∃ (S : Finset M) (K : Set U), IsCompact K ∧
      ∀ a n, R a n ≠ 0 → a ∈ S ∧ n ∈ K := by
  classical
  obtain ⟨B, hB, hrep⟩ := LeftCosetSpace.exists_isCompact_representatives L
  let T := {p : L × M | ∃ b ∈ B, R p.2 (p.1.val * b) ≠ 0}
  have hT : T.Finite := hfin B hB
  refine ⟨(hT.image Prod.snd).toFinset, ⋃ p ∈ T, (fun b => p.1.val * b) '' B,
    hT.isCompact_biUnion (fun p _ => hB.image (continuous_const.mul continuous_id)), ?_⟩
  intro a n hn
  obtain ⟨r, hr⟩ := hrep n
  have he : (r⁻¹ : L).val * (r.val * n) = n := inv_mul_cancel_left _ _
  have hp : (r⁻¹, a) ∈ T := ⟨_, hr, by change R a ((r⁻¹ : L).val * _) ≠ 0; rwa [he]⟩
  exact ⟨Set.Finite.mem_toFinset _ |>.mpr ⟨_, hp, rfl⟩,
    Set.mem_iUnion₂.mpr ⟨_, hp, _, hr, he⟩⟩

/-- Apply the counting-measure integration formula to the sum over the
rational diagonal. The same finite set suffices for the absolute exchange. -/
private theorem unfold_sum {U M : Type} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] [T2Space U] [LocallyCompactSpace U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] (L : Subgroup U) (hL : IsDiscrete (L : Set U))
    [CompactSpace (LeftCosetSpace L)] [BorelSpace (LeftCosetSpace L)]
    (dn : Measure U) [IsFiniteMeasureOnCompacts dn] (dq : Measure (LeftCosetSpace L))
    (hcompat : IsCompatible L dn Measure.count dq)
    (R : M → U → ℂ) (hc : ∀ a, Continuous (R a))
    (hfin : ∀ B : Set U, IsCompact B →
      {p : L × M | ∃ b ∈ B, R p.2 (p.1.val * b) ≠ 0}.Finite)
    (k : ℂ) (hk : k = ∫ q, ∑' p : L × M, R p.2 (p.1.val * (q.out : U)) ∂dq) :
    (∀ n, Summable (fun a => R a n)) ∧
    (∀ a, Integrable (R a) dn) ∧
    Summable (fun a => ∫ n, ‖R a n‖ ∂dn) ∧
    Integrable (fun n => ∑' a, R a n) dn ∧
    HasSum (fun a => ∫ n, R a n ∂dn) k ∧
    k = ∫ n, ∑' a, R a n ∂dn := by
  classical
  obtain ⟨S, K, hK, hbound⟩ := support_bounds L R hfin
  have hz (a : M) (ha : a ∉ S) (n : U) : R a n = 0 :=
    Classical.byContradiction fun h => ha (hbound a n h).1
  have hsum (n : U) : HasSum (fun a => R a n) (∑ a ∈ S, R a n) :=
    hasSum_sum_of_ne_finset_zero fun a ha => hz a ha n
  have hi (a : M) : Integrable (R a) dn :=
    (hc a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun n hn => (hbound a n hn).2)
  let F := fun n => ∑' a, R a n
  have he : F = fun n => ∑ a ∈ S, R a n := funext fun n => (hsum n).tsum_eq
  have hFc : Continuous F := by rw [he]; exact continuous_finsetSum _ fun a _ => hc a
  have hFs : HasCompactSupport F := by
    refine HasCompactSupport.intro hK fun n hn => ?_
    rw [he]
    exact Finset.sum_eq_zero fun a _ => Classical.byContradiction fun h => hn (hbound a n h).2
  have hF : k = ∫ n, F n ∂dn := by
    rw [hk, ← hcompat.integral_formula F hFc hFs]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun q => ?_
    let b : U := q.out
    have hs : Summable (fun p : L × M => R p.2 (p.1.val * b)) :=
      summable_of_hasFiniteSupport ((hfin {b} isCompact_singleton).subset
        fun p hp => ⟨b, rfl, hp⟩)
    have hq : quotientAverage L Measure.count F q =
        ∫ r : L, F (r.val * b) ∂Measure.count := by
      exact congrArg (quotientAverage L Measure.count F) (Quotient.out_eq q).symm
    let := LeftCosetSpace.countable_of_isDiscrete L hL
    let := LeftCosetSpace.isFiniteMeasureOnCompacts_count L hL
    rw [hq, integral_countable (integrable_subgroup_mul_of_hasCompactSupport L
      (L.isClosed_of_isDiscrete hL) Measure.count F hFc hFs b)]
    simpa only [count_real_singleton, one_smul, F] using hs.tsum_prod
  refine ⟨fun n => (hsum n).summable, hi, ?_, hFc.integrable_of_hasCompactSupport hFs,
    ?_, hF⟩
  · refine summable_of_ne_finset_zero (s := S) fun a ha => ?_
    simp only [hz a ha, norm_zero, integral_zero]
  · rw [hF, he, integral_finsetSum S (fun a _ => hi a)]
    refine hasSum_sum_of_ne_finset_zero fun a ha => ?_
    simp only [hz a ha, integral_zero]

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

local notation "N" => AdelicSubgroupPoints.adelicPoints ℚ group radical
local notation "Λ" => AdelicSubgroupPoints.rationalSubgroup ℚ group radical
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup ℚ group
local notation "D" => Fin 2 → ℚˣ
local notation "A₂" => GeneralLinearGroupPoints.adelicHomeomorph ℚ 2
local notation "Q₂" => GeneralLinearGroupPoints.rationalEquiv ℚ 2
local notation "ρ" => AdelicGL.rational ℚ 2
local notation "E" => RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2

local notation "GLQ" => Matrix.GeneralLinearGroup (Fin 2) ℚ
local notation "inclQ" => MonoidHom.comp (rational ℚ group) (MulEquiv.toMonoidHom (MulEquiv.symm Q₂))
local notation "wt" => Langlands.GeneralLinear.twoBlockWeight (rfl : 1 + 1 = 2)

open PrimitiveAdelicHeight

private theorem triangular_iff {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    g ∈ GroupScheme.GeneralLinear.blockUnipotentSubgroup R wt ↔ IsUnitriangular g.val := by
  have hw : ∀ i j : Fin 2, wt i ≤ wt j ↔ j ≤ i := by decide
  rw [GroupScheme.GeneralLinear.mem_blockUnipotentSubgroup]
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have hj : j < i := hij
      rw [h i j ((hw i j).mpr hj.le), Matrix.one_apply_ne hj.ne']
    · rw [h i i le_rfl, Matrix.one_apply_eq]
  · rintro ⟨hu, hd⟩ i j hij
    rcases ((hw i j).mp hij).lt_or_eq with hj | rfl
    · rw [hu hj, Matrix.one_apply_ne hj.ne']
    · rw [hd, Matrix.one_apply_eq]

private theorem rational_radical (q : RationalGroupPoints ℚ group) :
    q ∈ AdelicSubgroupPoints.rationalPoints ℚ group radical ↔
    IsUnitriangular (Q₂ q).val :=
  (GroupScheme.GeneralLinear.mem_blockUnipotent_affinePoints_iff
    (CommRingCat.of ℚ) (CommAlgCat.of ℚ ℚ) wt q).trans (triangular_iff _)

private theorem lattice_as_matrix (r : Λ) :
    ∃ g : GLQ, IsUnitriangular g.val ∧ inclQ g = r.val.val := by
  obtain ⟨q, hq⟩ := r.property
  refine ⟨Q₂ q.val, (rational_radical _).mp q.property, ?_⟩
  change rational ℚ group ((Q₂).symm (Q₂ q.val)) = _
  rw [MulEquiv.symm_apply_apply]
  exact congrArg (fun n : N => n.val) hq

private theorem matrix_as_lattice (g : GLQ) (hg : IsUnitriangular g.val) :
    ∃ r : Λ, inclQ g = r.val.val := by
  have hq : (Q₂).symm g ∈ AdelicSubgroupPoints.rationalPoints ℚ group radical :=
    (rational_radical _).mpr (by rwa [MulEquiv.apply_symm_apply])
  let q : AdelicSubgroupPoints.rationalPoints ℚ group radical := ⟨_, hq⟩
  exact ⟨⟨AdelicSubgroupPoints.rational ℚ group radical q, q, rfl⟩, rfl⟩

private theorem borel_le : borel ≤ principal := by
  let p := (GeneralLinearStandardFamily.family ℚ 2).p
    (GeneralLinearStandardFamily.blockIndex ℚ 2 (Langlands.GeneralLinear.BlockShape.singletons 2))
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  exact ⟨GroupScheme.affinePointsTarget _ p (CommAlgCat.of ℚ ℚ) q,
    DFunLike.congr_fun (rational_naturality ℚ _ p) q⟩

private theorem inclQ_matrix (g : GLQ) : A₂ (inclQ g) = ρ g := by
  change A₂ (rational ℚ group ((Q₂).symm g)) = _
  rw [GeneralLinearGroupPoints.adelicHomeomorph_rational, MulEquiv.apply_symm_apply]

private theorem inclQ_injective : Function.Injective inclQ :=
  (rational_injective ℚ group).comp (Q₂).symm.injective

private theorem inclQ_eq (c : principal) : inclQ (E c) = c.val := by
  apply (A₂).injective
  rw [inclQ_matrix]
  exact RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv ℚ 2 c

private theorem mem_borel (c : principal) : c.val ∈ borel ↔ (E c).val.IsUpperTriangular :=
  (GeneralLinearStandardFamily.mem_parabolicRationalSubgroup_blockIndex_iff
    (Langlands.GeneralLinear.BlockShape.singletons 2) c).trans
    (Langlands.GeneralLinear.BlockShape.singletons_mem_parabolic_iff ℚ _)

private theorem diagonal_product_mem (a : D) (r : Λ) :
    inclQ (diagonalGL a) * r.val.val ∈ borel := by
  obtain ⟨g, hg, he⟩ := lattice_as_matrix r
  let c : principal := (E).symm (diagonalGL a * g)
  have hc : E c = diagonalGL a * g := (E).apply_symm_apply _
  rw [← he, ← map_mul, ← hc, inclQ_eq, mem_borel, hc]
  exact Matrix.BlockTriangular.mul (Matrix.blockTriangular_diagonal _) hg.1

private theorem diagonal_product_inj {a b : D} {r s : Λ}
    (h : inclQ (diagonalGL a) * r.val.val = inclQ (diagonalGL b) * s.val.val) : a = b := by
  obtain ⟨g, hg, he⟩ := lattice_as_matrix r
  obtain ⟨k, hk, he'⟩ := lattice_as_matrix s
  rw [← he, ← he', ← map_mul, ← map_mul] at h
  funext i
  apply Units.ext
  have hi := congrArg (fun t : GLQ => t.val i i) (inclQ_injective h)
  change (Matrix.diagonal (fun j => (a j : ℚ)) * g.val) i i =
    (Matrix.diagonal (fun j => (b j : ℚ)) * k.val) i i at hi
  simpa only [Matrix.diagonal_mul, hg.2, hk.2, mul_one] using hi

/-- Factor on the right by the rational radical, so its parameter is
adjacent to the variable integrated over the left quotient. -/
private theorem borel_equiv :
    ∃ e : Λ × (D) ≃ borel, ∀ r a, (e (r, a)).val = inclQ (diagonalGL a) * r.val.val := by
  let k : Λ × (D) → borel := fun p => ⟨_, diagonal_product_mem p.2 p.1⟩
  have hi : Function.Injective k := by
    rintro ⟨r, a⟩ ⟨s, b⟩ h
    have he : inclQ (diagonalGL a) * r.val.val = inclQ (diagonalGL b) * s.val.val :=
      congrArg Subtype.val h
    obtain rfl := diagonal_product_inj he
    have hrs : r = s := Subtype.ext (Subtype.ext (mul_left_cancel he))
    exact congrArg (fun u => (u, a)) hrs
  have hs : Function.Surjective k := by
    intro p
    let c : principal := ⟨p.val, borel_le p.property⟩
    let g := E c
    have hg : g.val.IsUpperTriangular := (mem_borel c).mp p.property
    let a := diagonalUnit g hg
    have hu : IsUnitriangular ((diagonalGL a)⁻¹ * g).val := by
      change IsUnitriangular (Matrix.diagonal (fun i => (((a i)⁻¹ : ℚˣ) : ℚ)) * g.val)
      refine ⟨Matrix.BlockTriangular.mul (Matrix.blockTriangular_diagonal _) hg, fun i => ?_⟩
      rw [Matrix.diagonal_mul]
      exact inv_diag_mul_diag hg i
    obtain ⟨r, hr⟩ := matrix_as_lattice _ hu
    refine ⟨(r, a), Subtype.ext ?_⟩
    change inclQ (diagonalGL a) * r.val.val = p.val
    rw [← hr, ← map_mul, mul_inv_cancel_left]
    exact inclQ_eq c
  exact ⟨Equiv.ofBijective k ⟨hi, hs⟩, fun _ _ => rfl⟩

private theorem continuous_average {f : Points → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Continuous (average f) := by
  have hZ : IsClosed (Z : Set Points) := by
    rw [RestrictionSplitCentre.canonicalSubgroup_eq_imageSubgroup]
    have h := RestrictionSplitCentre.isSplitComponent_canonicalComponent ℚ group
    let : IsClosedImmersion (RestrictionSplitCentre.canonicalComponent ℚ group).hom.hom.left :=
      h.1.1.2
    let : IsAffine (RestrictionSplitCentre.canonicalTorus ℚ group).X.left :=
      isAffine_of_isAffineHom (RestrictionSplitCentre.canonicalComponent ℚ group).hom.hom.left
    exact PositiveRealTorus.isClosed_imageSubgroup ℚ group _ _
  let dz := RestrictionSplitCentre.positiveCentreHaarMeasure ℚ group
    (isConnectedReductive_generalLinear ℚ (Fin 2))
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨B, hB, hg⟩ := exists_compact_mem_nhds g
  let K : Set Z := Subtype.val ⁻¹' (tsupport f * B⁻¹)
  have hK : IsCompact K := hZ.isClosedEmbedding_subtypeVal.isCompact_preimage (hs.mul hB.inv)
  have hp : ContinuousOn (fun p : Points × Z => f (p.2.val * p.1)) (B ×ˢ Set.univ) :=
    (hc.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).continuousOn
  have hz : ∀ b, ∀ z : Z, b ∈ B → z ∉ K → f (z.val * b) = 0 := by
    intro b z hb hz
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hz ⟨z.val * b, h, b⁻¹, by simpa, mul_inv_cancel_right _ _⟩
  exact (continuousOn_integral_of_compact_support («μ» := dz) hK hp hz).continuousAt hg

private theorem average_support (f : Points → ℂ) (g : Points) (h : average f g ≠ 0) :
    ∃ z : Z, ∃ c ∈ tsupport f, g = z.val * c := by
  by_contra hzero
  apply h
  unfold average centralAverage
  have hfun : (fun z : Z => f (z.val * g)) = fun _ => 0 := by
    funext z
    apply image_eq_zero_of_notMem_tsupport
    exact fun hc => hzero ⟨z⁻¹, _, hc, (inv_mul_cancel_left z.val g).symm⟩
  rw [hfun, integral_zero]

open Endoscopy.Truncation

private theorem pinned_matrix_fixed {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (hg : IsUnitriangular g.val) :
    pinnedMatrix 2 R g = g := by
  have hd (i : Fin 2) : (g⁻¹).val i i = 1 := by
    simpa only [hg.2, mul_one] using inv_diag_mul_diag hg.1 i
  have ht : g.val 1 0 = 0 := hg.1 (show (0 : Fin 2) < 1 by decide)
  have ht' : (g⁻¹).val 1 0 = 0 := isUpperTriangular_inv hg.1 (show (0 : Fin 2) < 1 by decide)
  have he : (g⁻¹).val 0 1 = -g.val 0 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 1) g.inv_val
    change ((g⁻¹).val * g.val) 0 1 = (1 : Matrix (Fin 2) (Fin 2) R) 0 1 at h
    rw [Matrix.mul_apply, Fin.sum_univ_two, hd, hg.2, one_mul, mul_one,
      Matrix.one_apply_ne (by decide)] at h
    exact eq_neg_of_add_eq_zero_right h
  apply Units.ext
  ext i j
  rw [pinnedMatrix_entry]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.rev_zero, show (1 : Fin 2).rev = 0 by decide, show Fin.last 1 = 1 by decide,
      hd, ht, ht', he, hg.2]

private theorem twist_fixed (θ : group ≅ group) (hθ : θ = Iso.refl group ∨ θ = pinned)
    (n : N) : adelicPointsIso ℚ θ n.val = n.val := by
  rcases hθ with rfl | rfl
  · change n.val ≫ 𝟙 group.X = n.val
    exact Category.comp_id _
  · have hn := (GroupScheme.GeneralLinear.mem_blockUnipotent_affinePoints_iff
      (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ)) wt n.val).mp n.property
    apply (A₂).injective
    exact (affinePointsEquiv_pinnedIso (CommRingCat.of ℚ) 2 (CommAlgCat.of ℚ (Adeles ℚ))
      n.val).trans (pinned_matrix_fixed _ ((triangular_iff _).mp hn))

private theorem twist_kernel (θ : group ≅ group) (hθ : θ = Iso.refl group ∨ θ = pinned)
    (ω : Points →* Circle) (f : Points → ℂ) (x y : Points) :
    twistedBorelKernel θ ω f x y = (ω y : ℂ) * borelKernel f x (adelicPointsIso ℚ θ y) := by
  unfold twistedBorelKernel borelKernel ordinaryKernel parabolicKernel
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  unfold quotientSum rationalSum
  simp only [Set.indicator_univ, MulEquiv.refl_apply, MonoidHom.one_apply,
    Circle.coe_one, one_mul]
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  change (ω y : ℂ) * average f (x⁻¹ * p.val * adelicPointsIso ℚ θ ((q.out : N).val * y)) = _
  rw [map_mul, twist_fixed θ hθ]

private local instance : IsClosed (N : Set Points) :=
  GeneralLinearBlockUnipotent.isClosed_adelicPoints ℚ (rfl : 1 + 1 = 2)

local notation "dn₀" => AdelicSubgroupPoints.normalizedHaarMeasure ℚ group radical
local notation "dq₀" => AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure ℚ group radical

private theorem finite_pairs (f : Points → ℂ) (hs : HasCompactSupport f) (x y : Points)
    (e : Λ × (D) ≃ borel) (B : Set N) (hB : IsCompact B) :
    {p : Λ × (D) | ∃ b ∈ B, average f (x⁻¹ * (e p).val * (b.val * y)) ≠ 0}.Finite := by
  let j : Λ × (D) → principal := fun p => ⟨(e p).val, borel_le (e p).property⟩
  have hj : Function.Injective j := fun _ _ h =>
    e.injective (Subtype.ext (congrArg (fun u : principal => u.val) h))
  have hfin := KernelFinitenessProof.finite_support (F := ℚ) (G := group) (f := average f)
    (isConnectedReductive_generalLinear ℚ (Fin 2)) (K := tsupport f) hs (average_support f)
    (θ := id) continuous_id (isCompact_singleton (x := x))
    (hB.image (continuous_subtype_val.mul_const y))
  apply (hfin.preimage hj.injOn).subset
  rintro p ⟨b, hb, h⟩
  exact ⟨x, rfl, b.val * y, ⟨b, hb, rfl⟩, h⟩

private theorem comparison (f : Points → ℂ) (hc : Continuous f) (hs : HasCompactSupport f)
    (x y : Points) :
    let m := fun a : D => (A₂).symm (ρ (diagonalGL a))
    let R := fun (a : D) (n : N) => average f (x⁻¹ * m a * n.val * y)
    (∀ n, Summable (fun a => R a n)) ∧
    (∀ a, Integrable (R a) dn₀) ∧
    Summable (fun a => ∫ n, ‖R a n‖ ∂dn₀) ∧
    Integrable (fun n => ∑' a, R a n) dn₀ ∧
    HasSum (fun a => ∫ n, R a n ∂dn₀) (borelKernel f x y) ∧
    borelKernel f x y = ∫ n, ∑' a, R a n ∂dn₀ := by
  intro m R
  have hclosed : IsClosed (N : Set Points) := inferInstance
  let : LocallyCompactSpace N := hclosed.locallyCompactSpace
  let : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
  let : CompactSpace (LeftCosetSpace Λ) :=
    GeneralLinearBlockUnipotent.rationalQuotientCompactSpace ℚ (rfl : 1 + 1 = 2)
  let : BorelSpace (LeftCosetSpace Λ) :=
    AdelicSubgroupPoints.rationalQuotientBorelSpace ℚ group radical
  let : (Measure.haar : Measure N).IsMulRightInvariant := by
    constructor
    intro n
    have he : (fun b : N => b * n) = fun b : N => n * b :=
      funext fun b => GeneralLinearBlockUnipotent.adelicPoints_mul_comm ℚ
        (rfl : 1 + 1 = 2) b n
    rw [he, map_mul_left_eq_self]
  let : IsFiniteMeasureOnCompacts dn₀ := IsFiniteMeasureOnCompacts.smul Measure.haar
    (AdelicSubgroupPoints.quotientMassNormalizer_ne_top ℚ group radical)
  obtain ⟨e, he⟩ := borel_equiv
  have hm (a : D) : m a = inclQ (diagonalGL a) :=
    (A₂).symm_apply_eq.mpr (inclQ_matrix _).symm
  have hR (p : Λ × (D)) (b : N) :
      R p.2 (p.1.val * b) = average f (x⁻¹ * (e p).val * (b.val * y)) := by
    rcases p with ⟨r, a⟩
    change average f (x⁻¹ * m a * (r.val.val * b.val) * y) = _
    rw [hm, he]
    simp only [mul_assoc]
  refine unfold_sum Λ (AdelicSubgroupPoints.isDiscrete_rationalSubgroup ℚ group radical)
    dn₀ dq₀ (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isCompatible
      ℚ group radical) R ?_ ?_ (borelKernel f x y) ?_
  · intro a
    exact (continuous_average hc hs).comp ((continuous_const.mul continuous_subtype_val).mul
      continuous_const)
  · intro B hB
    apply (finite_pairs f hs x y e B hB).subset
    rintro p ⟨b, hb, h⟩
    exact ⟨b, hb, (hR p b) ▸ h⟩
  · unfold borelKernel ordinaryKernel parabolicKernel
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun q => ?_
    unfold quotientSum rationalSum
    rw [← e.tsum_eq]
    refine tsum_congr fun p => ?_
    rw [hR]
    simp only [Set.indicator_univ, MulEquiv.refl_apply, MonoidHom.one_apply,
      Circle.coe_one, one_mul]

end ArthurProof

/-- The probability-quotient Borel term is Arthur's full radical integral in
both orders, including the signed diagonal for either of the two twists. -/
theorem arthur : ArthurStatement := by
  intro f hc hs R K
  have h := ArthurProof.comparison f hc hs
  have hk (x y : Points) : borelKernel f x y = K x y :=
    (h x y).2.2.2.2.1.tsum_eq.symm
  refine ⟨h, ?_, ?_⟩
  · intro t x
    unfold diagonal parabolicDiagonal
    exact congrArg (groupKernel f x x - ·) (tsum_congr fun c =>
      congrArg (cutoff t ((c.out : principal).val * x) * ·) (hk _ _))
  · intro θ hθ ω _ _ _ t x
    unfold twistedDiagonal parabolicDiagonal
    refine congrArg (twistedGroupKernel θ ω f x x - ·) (tsum_congr fun c => ?_)
    dsimp only
    rw [ArthurProof.twist_kernel θ hθ, hk]

end Langlands.TraceFormula.GeometricKernel.GLTwo
