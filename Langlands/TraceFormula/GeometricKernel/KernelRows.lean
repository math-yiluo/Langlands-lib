import Langlands.TraceFormula.GeometricKernel.ParabolicRows
import Langlands.TraceFormula.GeometricKernel.UnfoldingProof
import Langlands.TraceFormula.GeometricKernel.CentralProof

/-! # Simultaneous finite Levi support for the two radical averages -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints TwistedParabolic Endoscopy.Truncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (hν : IsGenericCocharacter i ν) {θ : G ≅ G} (b : BasedAction i ν θ)
  (hb : b.Transports) (I : Index b.perm)

local notation "A" => AdelicGroupPoints F G
local notation "J" => roots b.perm I
local notation "P" => parabolic i ν J
local notation "M" => standardLeviPoints i ν J
local notation "N" => standardUnipotentPoints i ν J
local notation "U" => unipotent i ν J
local notation "τ" => adelicPointsIso F θ
local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G (radical i ν J)

attribute [local instance] RadicalDecayProof.isClosed_radical

/-- The centrally averaged test with both outer variables fixed. -/
def kernelTestAt (θ : G ≅ G) (ω : A →* Circle) (f : A → ℂ) (x y d : A) : ℂ :=
  (ω y : ℂ) * average hG f (x⁻¹ * d * adelicPointsIso F θ y)

section Rows

variable (o : Classes θ) (φ : AdelicGroupPoints F G → ℂ)

include hG hi hν hb in
private theorem row_argument (u v : U) (m : M) (n : N) :
    ∃ t : U, u.val⁻¹ * principal F G (n.val * m.val) * τ v.val =
      t.val * principal F G m.val := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,ha⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  obtain ⟨e,he,-⟩ := ha (leviEquiv i ν J m)
  refine ⟨u⁻¹ * (latticeEquiv i ν J n).val * e v, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, latticeEquiv_val, he,
    leviEquiv_val, map_mul]
  group

include hG hi hν hb in
private theorem sum_left_rows (hθ : FixesPair i ν θ) (u v : U)
    (hs : Summable fun p : P => o.val.indicator (fun d => φ (u.val⁻¹ * d * τ v.val)) p.val)
    (S : Finset M) (hsel : ∀ m ∈ S, principal F G m.val ∈ o.val)
    (hbnd : ∀ m : M, principal F G m.val ∈ o.val →
      ∀ t : U, φ (t.val * principal F G m.val) ≠ 0 → m ∈ S) :
    (∑' p : P, o.val.indicator (fun d => φ (u.val⁻¹ * d * τ v.val)) p.val) =
      ∑ m ∈ S, ∑' n : N, φ (u.val⁻¹ * principal F G (n.val * m.val) * τ v.val) := by
  rw [tsum_parabolicRows hG hi hν b hb I hθ o _ hs]
  refine (tsum_eq_sum (s := S) ?_).trans (Finset.sum_congr rfl ?_)
  · intro m hm
    apply Set.indicator_apply_eq_zero.mpr
    intro hmo
    refine Eq.trans ?_ (show (∑' _ : N, (0 : ℂ)) = 0 from tsum_zero)
    refine tsum_congr fun n => ?_
    obtain ⟨t,ht⟩ := row_argument hG hi hν b hb I u v m n
    rw [ht]
    exact Classical.byContradiction fun h => hm (hbnd m hmo t h)
  · intro m hm
    exact Set.indicator_of_mem (show m ∈ {m : M | principal F G m.val ∈ o.val} from hsel m hm) _

end Rows

variable {f : AdelicGroupPoints F G → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
  (ω : AdelicGroupPoints F G →* Circle) (x y : AdelicGroupPoints F G)

local notation "φ" => kernelTestAt hG θ ω f x y

omit [Mono i.hom.hom.left] in
include hf hc in
private theorem summable_at (o : Classes θ) (u v : U) :
    Summable fun p : P => o.val.indicator (fun d => φ (u.val⁻¹ * d * τ v.val)) p.val := by
  have ht : KernelTest 1 (average hG f) :=
    ((centralAverageStatement hG (tsupport f) hc).2.2 f hf (subset_tsupport f)).2.1
  obtain ⟨K,hK,hs⟩ := ht.support
  have hfin := KernelFinitenessProof.finite_support hG hK hs (θ := τ) (τ).continuous
    (isCompact_singleton (x := u.val * x)) (isCompact_singleton (x := v.val * y))
  apply summable_of_hasFiniteSupport
  refine (hfin.preimage (Subgroup.inclusion_injective (parabolic_le_rational i ν J)).injOn).subset ?_
  intro p hp
  refine ⟨_,rfl,_,rfl,?_⟩
  by_contra hz
  apply hp
  apply Set.indicator_apply_eq_zero.mpr
  intro _
  unfold kernelTestAt
  apply mul_eq_zero_of_right
  rw [mul_inv_rev, map_mul] at hz
  simpa only [Subgroup.coe_inclusion, mul_assoc] using hz

include hi hν hb hf hc in
set_option maxHeartbeats 800000 in
/-- The same finite Levi support works for every pair of radical translates.
In particular it works for translation alone and for twisted conjugation. -/
theorem exists_finite_kernelRows (hθ : FixesPair i ν θ) (o : Classes θ) :
    ∃ S : Finset M, (∀ m ∈ S, principal F G m.val ∈ o.val) ∧
    (∀ m : M, Integrable (fun t : U => φ (t.val * principal F G m.val)) dn) ∧
    ∀ u v : U, rationalSum P (τ).toMulEquiv ω (average hG f) o.val (u.val * x) y v.val =
      ∑ m ∈ S, ∑' n : N, φ (u.val⁻¹ * principal F G (n.val * m.val) * τ v.val) := by
  classical
  have ht : KernelTest 1 (average hG f) :=
    ((centralAverageStatement hG (tsupport f) hc).2.2 f hf (subset_tsupport f)).2.1
  obtain ⟨hs,hconn,hu,hP,-,-,-,-,-,hmul,ha⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  let : IsClosedImmersion (Standard.unipotentHom i ν J).hom.hom.left :=
    Standard.isClosedSubgroup_unipotentHom i ν J
  obtain ⟨-,hd,hbnd,-⟩ := radicalUnfolding (Standard.unipotentHom i ν J) hG hs hconn hu
    P (levi i ν J) τ ω (average hG f) hP hmul ha ht
  obtain ⟨L,B,hB,hL⟩ := hbnd {x} {y} isCompact_singleton isCompact_singleton
  let e := leviEquiv i ν J
  let S := (L.image e.symm).filter (fun m => principal F G m.val ∈ o.val)
  have hsel : ∀ m ∈ S, principal F G m.val ∈ o.val := fun _ hm => (Finset.mem_filter.mp hm).2
  have hbound (m : M) (t : U) (h : φ (t.val * principal F G m.val) ≠ 0) :
      e m ∈ L ∧ t⁻¹ ∈ B := by
    apply hL x rfl y rfl (e m) t⁻¹
    rw [Subgroup.coe_inv, inv_inv, mul_assoc x⁻¹ t.val]
    exact right_ne_zero_of_mul h
  refine ⟨S,hsel,?_,?_⟩
  · intro m
    have : (dn).IsHaarMeasure := hd
    have hφ : Continuous (φ) := continuous_const.mul (ht.continuous.comp
      ((continuous_const.mul continuous_id).mul continuous_const))
    apply (hφ.comp (continuous_subtype_val.mul_const (principal F G m.val))).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hB.image continuous_inv)
    exact fun t ht' => ⟨t⁻¹,(hbound m t ht').2, inv_inv t⟩
  · intro u v
    refine Eq.trans ?_ (sum_left_rows hG hi hν b hb I o (φ) hθ u v
      (summable_at hG b I hf hc ω x y o u v) S hsel ?_)
    · unfold rationalSum
      refine tsum_congr fun p => ?_
      by_cases hp : p.val ∈ o.val
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        simp only [kernelTestAt, mul_inv_rev, map_mul, mul_assoc]
        rfl
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    · intro m hm t hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e m,(hbound m t hn).1,e.symm_apply_apply m⟩,hm⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
