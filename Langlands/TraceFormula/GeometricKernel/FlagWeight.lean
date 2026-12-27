import Langlands.TraceFormula.GeometricKernel.KernelFamily
import Langlands.TraceFormula.GeometricKernel.RationalOrbits
import Langlands.Global.EisensteinConstantTerm.Bruhat

/-! # Signed cutoff weights attached to rational flags -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "P" => fun I => parabolic i ν (roots b.perm I)
local notation "cut" => fun I p y => (tauHat hG hi D b.perm I (height hi hK hρ y - p) : ℂ)

/-- Incidence of a flag with a rational twisted element, using the
representative `t` of the left parabolic coset. -/
def flagEntry (I : Index b.perm) (d t : A) : ℂ :=
  if t * d * (τ t)⁻¹ ∈ P I then 1 else 0

/-- Incidence viewed as a family of diagonal kernels at a base point `x`.
The transport element at `y = t * x` is `t`. -/
def flagFamily (d x : A) (I : Index b.perm) (y _ : A) : ℂ :=
  flagEntry b I d (y * x⁻¹)

/-- Signed sum of twisted cutoffs over incident rational flags. -/
def flagWeight (p : V T) (d x : A) : ℂ :=
  letI := indices hG hi b.perm
  ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
    ∑' c : Cosets b.perm I, cut I p (c.out.val * x) * flagEntry b I d c.out.val

local notation "w" => flagWeight hG hi D b hK hρ

omit [Mono i.hom.hom.left] [LocallyOfFiniteType G.X.hom] in
theorem flagEntry_shift (I : Index b.perm) (d t a : A) :
    flagEntry b I d (t * a⁻¹) = flagEntry b I (a⁻¹ * d * τ a) t := by
  simp only [flagEntry,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc]

include hG hi hν in
theorem flagEntry_mul (hb : b.Transports) (I : Index b.perm) {a : A} (ha : a ∈ P I) (d t : A) :
    flagEntry b I d (a * t) = flagEntry b I d t := by
  obtain ⟨-,-,-,-,-,-,-,hτ,-⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  have he : a * t * d * (τ (a * t))⁻¹ = a * (t * d * (τ t)⁻¹) * (τ a)⁻¹ := by
    simp only [map_mul,mul_inv_rev,mul_assoc]
  have ht : τ a ∈ P I := (hτ a).mpr ha
  simp only [flagEntry,he,Subgroup.mul_mem_cancel_right _ (inv_mem ht),
    Subgroup.mul_mem_cancel_left _ ha]

include hG hi hν in
theorem flagFamily_invariant (hb : b.Transports) (d x : A) (I : Index b.perm)
    (a : A) (ha : a ∈ P I) (y : A) :
    flagFamily b d x I (a * y) (a * y) = flagFamily b d x I y y := by
  unfold flagFamily
  rw [mul_assoc,flagEntry_mul hG hi hν b hb I ha]

omit [LocallyOfFiniteType G.X.hom] in
theorem flagWeight_eq_familyDiagonal (p : V T) (d x : A) :
    w p d x = familyDiagonal hG hi D b hK hρ p (flagFamily b d x) x := by
  simp only [flagWeight,familyDiagonal,modifiedDiagonal,parabolicDiagonal,flagFamily,
    mul_inv_cancel_right]
  rfl

include hν in
set_option maxHeartbeats 800000 in
/-- Changing the adelic representative by a rational point conjugates
the index of the weight. -/
theorem flagWeight_mul (hb : b.Transports) (p : V T) (d : A) {a : A} (ha : a ∈ Γ) (x : A) :
    w p d (a * x) = w p (a⁻¹ * d * τ a) x := by
  let := indices hG hi b.perm
  rw [flagWeight_eq_familyDiagonal, flagWeight_eq_familyDiagonal]
  have he : flagFamily b d (a * x) = flagFamily b (a⁻¹ * d * τ a) x := by
    funext I y z
    unfold flagFamily
    rw [mul_inv_rev,← mul_assoc,flagEntry_shift]
  rw [he]
  unfold familyDiagonal modifiedDiagonal
  refine Finset.sum_congr rfl fun I _ => congrArg (_ * ·) ?_
  let L := flagFamily b (a⁻¹ * d * τ a) x
  refine EisensteinConstantTerm.tsum_out_mul_left (Gr := Γ) («P» := P I)
    (g := fun y => cut I p y * L I y y) ?_ ha x
  intro t ht y
  dsimp only [L]
  rw [ExpansionProof.twistedTauHat_mul_left hG hi hν D hK hρ b.perm I ht,
    flagFamily_invariant hG hi hν b hb _ _ I t ht]

include hν in
theorem measurable_flagWeight (p : V T) (d : A) : Measurable (w p d) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Countable Γ := LeftCosetSpace.countable_of_isDiscrete Γ (isDiscrete_rationalSubgroup F G)
  let := indices hG hi b.perm
  unfold flagWeight
  refine Finset.measurable_sum _ fun I _ => measurable_const.mul (Measurable.tsum fun c => ?_)
  exact ((CutoffBoundsProof.measurable_cut hG hi hν D hK hρ b.perm I p).comp
    (measurable_const.mul measurable_id)).mul measurable_const

include hν in
set_option maxHeartbeats 900000 in
/-- Uniformity in the element follows because the incidence test can only
discard flags from the finite set of active cutoffs. -/
theorem flagWeight_compact_bound (p : V T) (C : Set A) (hC : IsCompact C) :
    ∃ B : ℝ, ∀ d : A, ∀ x ∈ C, ‖w p d x‖ ≤ B := by
  let := indices hG hi b.perm
  let S (I : Index b.perm) :=
    (CutoffBoundsProof.finite_active hG hi hν D hK hρ b.perm I p C hC).toFinset
  refine ⟨∑ I, ∑ _c ∈ S I, (1 : ℝ),fun d x hx => ?_⟩
  unfold flagWeight
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  have hz (c : Cosets b.perm I) (hc : c ∉ S I) :
      cut I p (c.out.val * x) * flagEntry b I d c.out.val = 0 := by
    apply mul_eq_zero_of_left
    by_contra hn
    apply hc
    unfold S
    rw [Set.Finite.mem_toFinset]
    exact ⟨x,hx,hn⟩
  rw [tsum_eq_sum hz,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rcases CutoffBoundsProof.tauHat_eq_zero_or_one hG hi D b.perm I
      (height hi hK hρ (c.out.val * x) - p) with ht|ht <;>
    simp only [ht,flagEntry] <;> split <;> simp

end Langlands.TraceFormula.GeometricKernel.Adelic
