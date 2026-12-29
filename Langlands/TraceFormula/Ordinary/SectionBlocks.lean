import Langlands.TraceFormula.Ordinary.SectionGrowth

/-! # Scalar and finite matrix parts of a section weight -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

open MeasureTheory InnerProductSpace
open scoped Classical InnerProductSpace lp ComplexConjugate

namespace Langlands.TraceFormula.Ordinary

universe v w

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]

/-- A scalar family consisting of measurable values of polynomial growth. -/
def ControlledScalar (p : X → Y) (f : X → ℂ) : Prop := Measurable f ∧ PolynomialBound p f

namespace ControlledScalar

variable {p : X → Y} {f g : X → ℂ}

theorem add (hf : ControlledScalar p f) (hg : ControlledScalar p g) :
    ControlledScalar p (fun x => f x + g x) := by
  obtain ⟨h, d, c, hc⟩ := hf
  obtain ⟨k, e, r, hr⟩ := hg
  refine ⟨h.add k, max d e, |c| + |r|, fun x => ?_⟩
  have hx : 1 ≤ 1 + ‖p x‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hc x).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hx (le_max_left _ _))
      (by positivity) (abs_nonneg _)))
    ((hr x).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hx (le_max_right _ _))
      (by positivity) (abs_nonneg _))))

theorem mul_const (hf : ControlledScalar p f) (z : ℂ) :
    ControlledScalar p (fun x => f x * z) := by
  obtain ⟨h, d, c, hc⟩ := hf
  refine ⟨h.mul measurable_const, d, c * ‖z‖, fun x => ?_⟩
  rw [norm_mul, mul_right_comm c]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

theorem sum {ι : Type*} (s : Finset ι) (a : ι → X → ℂ)
    (ha : ∀ i ∈ s, ControlledScalar p (a i)) :
    ControlledScalar p (fun x => ∑ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨measurable_const, 0, 0, fun _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self _ _)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

end ControlledScalar

/-- A scalar operator plus a matrix supported on a fixed finite part of
a common basis. Only entries on that block require estimates. -/
structure BlockWeight (p : X → Y) (ι : Type*) where
  scalar : X → ℂ
  controlled : ControlledScalar p scalar
  block : Finset ι
  entry : ι → ι → X → ℂ
  entries : ∀ i ∈ block, ∀ j ∈ block, ControlledScalar p (entry i j)

namespace BlockWeight

variable {ι : Type*} {p : X → Y} (T : BlockWeight p ι)
  {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- Realize the correction as a sum of rank-one operators in the given fibre. -/
def op (x : X) (b : HilbertBasis ι ℂ J) : J →L[ℂ] J :=
  T.scalar x • ContinuousLinearMap.id ℂ J +
    ∑ i ∈ T.block, ∑ j ∈ T.block, T.entry i j x • rankOne ℂ (b i) (b j)

theorem matrix (x : X) (b : HilbertBasis ι ℂ J) (v w : ℓ²(ι, ℂ)) :
    ⟪b.repr.symm v, T.op x b (b.repr.symm w)⟫_ℂ = T.scalar x * ⟪v, w⟫_ℂ +
      ∑ i ∈ T.block, ∑ j ∈ T.block, T.entry i j x * (w j * conj (v i)) := by
  have he (y : ℓ²(ι, ℂ)) (i) : ⟪b i, b.repr.symm y⟫_ℂ = y i := by
    rw [← b.repr_apply_apply, b.repr.apply_symm_apply]
  have hv (i) : ⟪b.repr.symm v, b i⟫_ℂ = conj (v i) := by
    rw [← inner_conj_symm, he]
  simp only [op, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, _root_.sum_apply, rankOne_apply,
    inner_add_right, inner_smul_right, inner_sum, b.repr.symm.inner_map_map, he, hv]

/-- Scalar control on the block implies weak polynomial bounds and
measurability on every pair of fixed coordinate vectors. -/
theorem coefficient {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℂ (E x)] [∀ x, CompleteSpace (E x)]
    (b : ∀ x, HilbertBasis ι ℂ (E x)) (v w : ℓ²(ι, ℂ)) :
    ControlledScalar p (fun x =>
      ⟪(b x).repr.symm v, T.op x (b x) ((b x).repr.symm w)⟫_ℂ) := by
  simp_rw [T.matrix]
  exact (T.controlled.mul_const _).add (ControlledScalar.sum T.block _ fun i hi =>
    ControlledScalar.sum T.block _ fun j hj => (T.entries i hi j hj).mul_const _)

end BlockWeight

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M K : S.Levi} {A : SectionFamily.{v,w} C N}
  (W : A.LocalWeights) (D : OutsideData C) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)

/-- A choice of basis in which the local weight consists of a scalar and
a finite correction controlled entry by entry. -/
structure BlockBasis where
  Index : Type
  [countable : Countable Index]
  basis : ∀ η, HilbertBasis Index ℂ (A.selected M (i.trans k) σ.val η).E
  action : ∀ g a b, Measurable (fun η =>
    ⟪basis η a, (A.selected M (i.trans k) σ.val η).ρ g (basis η b)⟫_ℂ)
  data : BlockWeight (D.parameter (i.trans k)) Index
  weight : ∀ η, W M (i.trans k) i k σ η = data.op η (basis η)

namespace BlockBasis

variable {W D i k σ} (T : BlockBasis W D i k σ)

def measurableBasis : MeasurableBasis W i k σ where
  Index := T.Index
  countable := T.countable
  basis := T.basis
  action := T.action
  weight a b := by
    simp_rw [T.weight]
    simpa only [HilbertBasis.repr_symm_single] using
      (T.data.coefficient T.basis (lp.single 2 a 1) (lp.single 2 b 1)).1

include T in
theorem growth : ∃ (d : ℕ) (c : ℝ), ∀ η, ‖W M (i.trans k) i k σ η‖ ≤
    c * (1 + ‖D.parameter (i.trans k) η‖) ^ d := by
  apply T.measurableBasis.growth D
  intro a b
  simp_rw [T.weight]
  exact (T.data.coefficient T.basis a b).2

include T in
theorem localTrace (f : L.Tests N) :
    StronglyMeasurable ((A.intertwining W M (i.trans k)).localTrace f i k σ) :=
  T.measurableBasis.localTrace f

end BlockBasis
end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
