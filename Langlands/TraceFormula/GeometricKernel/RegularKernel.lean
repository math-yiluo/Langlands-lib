import Langlands.TraceFormula.GeometricKernel.KernelRows
import Langlands.TraceFormula.GeometricKernel.RadicalAverage
import Langlands.TraceFormula.GeometricKernel.DescentProof
import Langlands.Global.AdelicRadicalCharacterProof

/-! # Regular geometric kernels and their radical averages -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints TwistedParabolic Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (hν : IsGenericCocharacter i ν) {θ : G ≅ G} (b : BasedAction i ν θ)
  (hb : b.Transports) (I : Index b.perm)
  {f : AdelicGroupPoints F G → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
  {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)

local notation "A" => AdelicGroupPoints F G
local notation "J" => roots b.perm I
local notation "P" => parabolic i ν J
local notation "M" => standardLeviPoints i ν J
local notation "U" => unipotent i ν J
local notation "Λ" => lattice i ν J
local notation "τ" => adelicPointsIso F θ
local notation "dq" => AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (radical i ν J)

attribute [local instance] RadicalDecayProof.isClosed_radical

/-- The rational parabolic kernel before integration over the radical.
It includes every rational radical translate of each contributing Levi point. -/
def rationalKernel (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (R : Set (characterLattice T))
    (θ : G ≅ G) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (x y : A) : ℂ :=
  rationalSum (parabolic i ν R) (adelicPointsIso F θ).toMulEquiv ω (average hG f) s x y 1

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
include hG hi hν hω in
theorem character_unipotent (n : U) : ω n.val = 1 := by
  obtain ⟨u,hu⟩ := n.property
  have he : AdelicGroupPoints.map F _ G (Standard.unipotentHom i ν J) u = n.val := hu
  obtain ⟨hp,-,hr,-⟩ := Standard.parabolicStructure i ν hG hi hν J (roots_subset b.perm I)
  rw [← he, ← Standard.unipotentToParabolic_comp]
  exact (adelicRadicalCharacter F G _ _ _ _ ω hG hp hr hω).1 u

omit [IsAffine G.X.left] in
include hi hν hb in
/-- Invariance under the rational parabolic holds for every coarse class. -/
theorem rationalKernel_mul (o : Classes θ) (hΓ : ∀ g ∈ rationalSubgroup F G, ω g = 1)
    {t : A} (ht : t ∈ P) (x y : A) :
    rationalKernel hG i ν J θ ω f o.val (t * x) (t * y) =
      rationalKernel hG i ν J θ ω f o.val x y := by
  obtain ⟨-,-,-,hP,-,-,-,hτ,-⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  refine ParabolicDescent.rationalSum_reindex ht ((hτ t).mpr ht) ?_ x y (t * y) 1 1 ?_ ?_
  · exact fun p hp => (jordan F G hG θ).2.2 o |>.2.2 t (hP ht) p (hP hp)
  · rw [map_mul, hΓ _ (hP ht), one_mul]
  · rw [one_mul, one_mul]

omit [IsAffine G.X.left] in
include hi hν hb in
/-- On the radical quotient the value can be computed at any representative. -/
theorem rationalKernel_out (o : Classes θ) (hΓ : ∀ g ∈ rationalSubgroup F G, ω g = 1)
    (x y : A) (n : U) :
    let t := (LeftCosetSpace.mk Λ n).out
    rationalKernel hG i ν J θ ω f o.val (t.val * x) (t.val * y) =
      rationalKernel hG i ν J θ ω f o.val (n.val * x) (n.val * y) := by
  let t := (LeftCosetSpace.mk Λ n).out
  have he : LeftCosetSpace.mk Λ n = LeftCosetSpace.mk Λ t :=
    (Quotient.out_eq (LeftCosetSpace.mk Λ n)).symm
  let r : Λ := ⟨t * n⁻¹, (LeftCosetSpace.mk_eq_mk_iff Λ n t).mp he⟩
  have h := rationalKernel_mul hG hi hν b hb I (f := f) o hΓ
    (lattice_mem_parabolic i ν J r) (n.val * x) (n.val * y)
  have hr : r.val.val = t.val * n.val⁻¹ := rfl
  rw [hr, mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel_left] at h
  exact h

include hG hi hν in
/-- Any Levi row in a regular coarse class has trivial radical centralizer
of its quasi-semisimple part. -/
theorem exists_part_regularClass (s : Regular θ) (m : M)
    (hm : principal F G m.val ∈ (regularClass s).val) :
    ∃ a, IsSemisimplePart θ m.val a ∧ radicalCentralizer b I a = ⊥ := by
  obtain ⟨g,hg⟩ := (principal_mem_coarseClass_iff θ s.val m.val).mp hm
  refine ⟨_,hg,le_antisymm ?_ bot_le⟩
  intro n hn
  have hn' := (isSemisimplePart_mul_iff b I hG hi hν m.property hg n).mpr hn
  have h₁ := hg.conj g⁻¹
  have h₂ := hn'.conj g⁻¹
  rw [inv_inv, map_inv, ← mul_assoc g (g⁻¹ * s.val), mul_inv_cancel_left,
    mul_inv_cancel_right] at h₁ h₂
  have he := (eq_of_regular_semisimplePart hG s.property.some h₂).trans
    (eq_of_regular_semisimplePart hG s.property.some h₁).symm
  have he' := mul_left_cancel (mul_right_cancel he)
  exact Subgroup.mem_bot.mpr (Subtype.ext (mul_right_cancel (he'.trans (one_mul m.val).symm)))

omit [IsAffine G.X.left] [Mono i.hom.hom.left] in
include hi hν hω in
private theorem rationalKernel_translate (s : Set A) (x y : A) (n : U) :
    rationalKernel hG i ν J θ ω f s (n.val * x) (n.val * y) =
      rationalSum P (τ).toMulEquiv ω (average hG f) s (n.val * x) y n.val := by
  unfold rationalKernel rationalSum
  rw [one_mul, map_mul ω, character_unipotent hG hi hν b I hω n, one_mul]

include hi hν hb hf hc hω in
set_option maxHeartbeats 900000 in
/-- For a regular class the parabolic kernel is the average of the
rational kernel with the radical translating both arguments. -/
theorem kernel_regularClass (hθ : FixesPair i ν θ) (s : Regular θ) (x y : A) :
    let j := fun q : LeftCosetSpace Λ => rationalKernel hG i ν J θ ω f (regularClass s).val
      (q.out.val * x) (q.out.val * y)
    Integrable j dq ∧ (∫ q, j q ∂dq) = kernel i ν hG J θ ω f (regularClass s).val x y := by
  let o := regularClass s
  let φ := kernelTestAt hG θ ω f x y
  obtain ⟨S,hS,hint,hrows⟩ := exists_finite_kernelRows hG hi hν b hb I hf hc ω x y hθ o
  let L (m : M) := rationalRadicalRow b I m.val φ
  let R (m : M) := translationRow b I m.val φ
  have hrow (m : M) (hm : m ∈ S) : Integrable (L m) dq ∧ Integrable (R m) dq ∧
      (∫ q, L m q ∂dq) = ∫ q, R m q ∂dq := by
    obtain ⟨a,ha,hC⟩ := exists_part_regularClass hG hi hν b I s m (hS m hm)
    exact radical_average b I hG hi hν hb m.property ha hC φ (hint m)
  let k := quotientSum P U Λ (τ).toMulEquiv ω (average hG f) o.val x y
  have hk : k = fun q => ∑ m ∈ S, R m q := by
    funext q
    have h := hrows 1 q.out
    simp only [Subgroup.coe_one, one_mul, inv_one] at h
    exact h
  intro j
  have hj : j = fun q => ∑ m ∈ S, L m q := by
    funext q
    exact (rationalKernel_translate hG hi hν b I (f := f) hω o.val x y q.out).trans
      (hrows q.out q.out)
  change Integrable j dq ∧ (∫ q, j q ∂dq) = ∫ q, k q ∂dq
  rw [hj,hk]
  refine ⟨integrable_finsetSum S (fun m hm => (hrow m hm).1), ?_⟩
  rw [integral_finsetSum S (fun m hm => (hrow m hm).1),
    integral_finsetSum S (fun m hm => (hrow m hm).2.1)]
  exact Finset.sum_congr rfl fun m hm => (hrow m hm).2.2

end Langlands.TraceFormula.GeometricKernel.Adelic
