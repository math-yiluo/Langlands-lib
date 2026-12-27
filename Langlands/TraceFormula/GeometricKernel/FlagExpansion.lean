import Langlands.TraceFormula.GeometricKernel.FlagWeight
import Langlands.TraceFormula.GeometricKernel.RegularOrbital
import Langlands.TraceFormula.GeometricKernel.RationalDiagonal

/-! # The rational diagonal organized by twisted elements -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "P" => fun I => parabolic i ν (roots b.perm I)
local notation "cut" => fun I p y => (tauHat hG hi D b.perm I (height hi hK hρ y - p) : ℂ)
local notation "w" => flagWeight hG hi D b hK hρ
local notation "K₀" => fun I => rationalKernel hG i ν (roots b.perm I) θ
local notation "k" => rationalDiagonal hG hi D b hK hρ
local notation "v" => orbitSummand hG θ

/-- The orbital summand multiplied by the signed incidence weight. -/
def flagSummand (p : V T) (ω : A →* Circle) (f : A → ℂ) (d x : A) : ℂ :=
  w p d x * v ω f d x

local notation "u" => flagSummand hG hi D b hK hρ

variable {ω : AdelicGroupPoints F G →* Circle}
  (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)

omit [Mono i.hom.hom.left] in
include hΓ in
set_option maxHeartbeats 700000 in
/-- A change of variables in one parabolic sum. -/
theorem rationalKernel_translate (I : Index b.perm) (o : Classes θ) (f : A → ℂ)
    (a : Γ) (x : A) :
    K₀ I ω f o.val (a.val * x) (a.val * x) =
      ∑' d : Γ, flagEntry b I d.val a.val * o.val.indicator (fun z => v ω f z x) d.val := by
  let j : P I → Γ := fun t => ⟨a.val⁻¹ * t.val * τ a.val,
    mul_mem (mul_mem (inv_mem a.property) (parabolic_le_rational i ν _ t.property))
      (twist_rational θ a.property)⟩
  have hj : Function.Injective j := by
    intro t r h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
  let g := fun d : Γ => flagEntry b I d.val a.val * o.val.indicator (fun z => v ω f z x) d.val
  have hg : Function.support g ⊆ Set.range j := by
    intro d hd
    have h : a.val * d.val * (τ a.val)⁻¹ ∈ P I := by
      by_contra hn
      exact hd (by unfold g flagEntry; rw [ite_eq_right hn, zero_mul])
    refine ⟨⟨_,h⟩,Subtype.ext ?_⟩
    simp only [j, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  change _ = ∑' d, g d
  rw [← hj.tsum_eq hg]
  unfold rationalKernel rationalSum
  refine tsum_congr fun t => ?_
  have ht : a.val * (j t).val * (τ a.val)⁻¹ = t.val := by
    simp only [j,mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left]
  have hs : (j t).val ∈ o.val ↔ t.val ∈ o.val :=
    ((jordan F G hG θ).2.2 o).2.2 a.val a.property _ (parabolic_le_rational i ν _ t.property)
  dsimp only [g]
  rw [flagEntry,ht,ite_eq_left t.property]
  by_cases h : t.val ∈ o.val
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hs.mpr h)]
    simp only [orbitSummand,j,map_mul,hΓ _ a.property,one_mul,mul_inv_rev,mul_assoc]
    rfl
  · simp only [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt hs.mp h),one_mul]

omit [Mono i.hom.hom.left] [IsAffineHom G.X.hom] in
theorem orbitSummand_finite (ω : A →* Circle) {f : A → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (x : A) : (Function.support (fun d : Γ => v ω f d.val x)).Finite := by
  have h := (centralAverageStatement hG (tsupport f) hc).2.2 f hf (subset_tsupport f)
  refine (h.2.2.2 (τ) {x} {x} isCompact_singleton isCompact_singleton).subset ?_
  intro d hd
  exact ⟨x,rfl,x,rfl,right_ne_zero_of_mul hd⟩

include hν hΓ in
set_option maxHeartbeats 1400000 in
/-- In each coarse class the flag sum is the coefficient of the
corresponding rational element in the modified rational diagonal. -/
theorem rationalDiagonal_flags (p : V T) (o : Classes θ) {f : A → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (x : A) :
    k p ω f o.val x = ∑' d : Γ, o.val.indicator (fun z => u p ω f z x) d.val := by
  let := indices hG hi b.perm
  let E := (orbitSummand_finite hG (θ := θ) ω hf hc x).toFinset
  let g := fun d : Γ => o.val.indicator (fun z => v ω f z x) d.val
  have hz (d : Γ) (hd : d ∉ E) : g d = 0 := by
    have he : v ω f d.val x = 0 := by
      by_contra hn
      exact hd ((orbitSummand_finite hG (θ := θ) ω hf hc x).mem_toFinset.mpr hn)
    simp [g,Set.indicator,he]
  have he (d : Γ) : o.val.indicator (fun z => u p ω f z x) d.val = w p d.val x * g d := by
    by_cases hd : d.val ∈ o.val <;> simp [g,hd,flagSummand]
  simp_rw [he]
  rw [tsum_eq_sum (s := E) (fun d hd => mul_eq_zero_of_right _ (hz d hd))]
  unfold rationalDiagonal familyDiagonal modifiedDiagonal flagWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := E)]
  refine Finset.sum_congr rfl fun I _ => ?_
  let B := (CutoffBoundsProof.finite_active hG hi hν D hK hρ b.perm I p {x} isCompact_singleton).toFinset
  have hcut (c : Cosets b.perm I) (hc' : c ∉ B) : cut I p (c.out.val * x) = 0 := by
    by_contra hn
    apply hc'
    unfold B
    rw [Set.Finite.mem_toFinset]
    exact ⟨x,rfl,hn⟩
  let a := fun c : Cosets b.perm I => c.out.val * x
  have hK' (c : Cosets b.perm I) : K₀ I ω f o.val (a c) (a c) =
      ∑ d ∈ E, flagEntry b I d.val c.out.val * g d :=
    (rationalKernel_translate hG b hΓ I o f c.out x).trans
      (tsum_eq_sum fun d hd => mul_eq_zero_of_right _ (hz d hd))
  have hflag (d : Γ) : (∑' c : Cosets b.perm I, cut I p (a c) * flagEntry b I d.val c.out.val) =
      ∑ c ∈ B, cut I p (a c) * flagEntry b I d.val c.out.val :=
    tsum_eq_sum fun c h => mul_eq_zero_of_left (hcut c h) _
  change (-1 : ℂ) ^ exponent b.perm I *
    (∑' c : Cosets b.perm I, cut I p (a c) * K₀ I ω f o.val (a c) (a c)) =
      ∑ d ∈ E, (-1 : ℂ) ^ exponent b.perm I *
        (∑' c : Cosets b.perm I, cut I p (a c) * flagEntry b I d.val c.out.val) * g d
  rw [tsum_eq_sum (s := B) fun c h => mul_eq_zero_of_left (hcut c h) _]
  simp only [hK',hflag,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

include hν hΓ in
set_option maxHeartbeats 1000000 in
/-- A regular class has a single rational orbit. Its diagonal is the
periodization of the weighted summand from the rational centralizer. -/
theorem rationalDiagonal_regular (hb : b.Transports) (p : V T) (s : Regular θ)
    {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (x : A) :
    k p ω f (regularClass s).val x =
      ∑' q : RationalCosets θ (regularPoint s).val, u p ω f (regularPoint s).val (q.out.val * x) := by
  let d := regularPoint s
  let g := fun t : Γ => (regularClass s).val.indicator (fun z => u p ω f z x) t.val
  have hg : Function.support g ⊆ Set.range (orbitIndex θ d) := by
    intro t ht
    have hs : t.val ∈ (regularClass s).val := Set.mem_of_indicator_ne_zero ht
    rw [regularClass_eq_twistedClass hG] at hs
    obtain ⟨a,ha,he⟩ := hs
    exact ⟨LeftCosetSpace.mk _ ⟨a,ha⟩,Subtype.ext ((orbitIndex_mk θ d ⟨a,ha⟩).trans he)⟩
  rw [rationalDiagonal_flags hG hi hν D b hK hρ hΓ p (regularClass s) hf hc x,
    ← (orbitIndex_injective θ d).tsum_eq hg]
  refine tsum_congr fun q => ?_
  have ht : (orbitIndex θ d q).val ∈ (regularClass s).val :=
    (((jordan F G hG θ).2.2 (regularClass s)).2.2 q.out.val q.out.property d.val d.property).mpr
      (regularPoint_mem s)
  unfold g
  rw [Set.indicator_of_mem ht]
  exact congrArg₂ (· * ·) (flagWeight_mul hG hi hν D b hK hρ hb p d.val q.out.property x).symm
    (orbitSummand_translate hG hΓ f d q x).symm

end Langlands.TraceFormula.GeometricKernel.Adelic
