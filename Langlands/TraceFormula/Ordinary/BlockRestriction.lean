import Langlands.TraceFormula.Ordinary.SectionBlocks
import Langlands.TraceFormula.Ordinary.SectionDerivatives

/-! # Restriction of local weights to the compact types of a test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

open MeasureTheory InnerProductSpace Langlands.Analysis.OperatorIdeals
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary

universe v w

namespace BlockWeight

variable {X Y ι J : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- Projection onto a finite set of basis vectors. -/
def project (s : Finset ι) (b : HilbertBasis ι ℂ J) : J →L[ℂ] J :=
  ∑ i ∈ s, rankOne ℂ (b i) (b i)

variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)]
  (p : X → Y) (s : Finset ι) (b : ∀ x, HilbertBasis ι ℂ (E x))
  (R : ∀ x, E x →L[ℂ] E x)
  (h : ∀ i ∈ s, ∀ j ∈ s, ControlledScalar p (fun x => ⟪b x i, R x (b x j)⟫_ℂ))

/-- Use precisely the matrix entries of the original weight on the block. -/
def restrict : BlockWeight p ι where
  scalar _ := 0
  controlled := ⟨measurable_const, 0, 0, fun _ => by simp⟩
  block := s
  entry i j x := ⟪b x i, R x (b x j)⟫_ℂ
  entries := h

theorem op_restrict (x : X) :
    (restrict p s b R h).op x (b x) =
      project s (b x) ∘L R x ∘L project s (b x) := by
  apply ContinuousLinearMap.ext
  intro y
  simp only [restrict, op, project, _root_.sum_apply, _root_.smul_apply,
    zero_smul, zero_add, ContinuousLinearMap.comp_apply, rankOne_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, mul_comm]
  rw [Finset.sum_comm]

end BlockWeight

/-- A test supported on both sides by `P` sees only the corresponding
compression of its weight. No invariance under the weight is required. -/
theorem WeightedOperators.pairing_compression {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : WeightedOperators V) (f : V) (P R : T.space →L[ℂ] T.space)
    (hl : P ∘L T.action f = T.action f) (hr : T.action f ∘L P = T.action f) :
    T.pairing f (P ∘L R ∘L P) = T.pairing f R := by
  have he := (operatorTraceCyclicity T.space T.space (R ∘L T.action f) P
    (ContinuousLinearMap.id ℂ _) (isTraceClass_postcomp _ _ (T.traceClass f))).2.2
  rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_assoc R, hr] at he
  change operatorTrace (P ∘L R ∘L (P ∘L T.action f)) = operatorTrace (R ∘L T.action f)
  rw [hl]
  exact he

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M K : S.Levi} {A : SectionFamily.{v,w} C N}
  (W : A.LocalWeights) (D : OutsideData C) (f : L.Tests N)
  (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)

/-- A common basis with a finite set supporting the action on both sides.
Only matrix entries of the weight between these basis vectors need estimates. -/
structure TestBlock where
  Index : Type
  [countable : Countable Index]
  basis : ∀ η, HilbertBasis Index ℂ (A.selected M (i.trans k) σ.val η).E
  action : ∀ g a b, Measurable (fun η =>
    ⟪basis η a, (A.selected M (i.trans k) σ.val η).ρ g (basis η b)⟫_ℂ)
  block : Finset Index
  left : ∀ η, BlockWeight.project block (basis η) ∘L
    (A.system.atLevel M (i.trans k) σ.val η).action f =
      (A.system.atLevel M (i.trans k) σ.val η).action f
  right : ∀ η, (A.system.atLevel M (i.trans k) σ.val η).action f ∘L
    BlockWeight.project block (basis η) = (A.system.atLevel M (i.trans k) σ.val η).action f
  entries : ∀ a ∈ block, ∀ b ∈ block, ControlledScalar (D.parameter (i.trans k)) (fun η =>
    ⟪basis η a, W M (i.trans k) i k σ η (basis η b)⟫_ℂ)

abbrev TestBlocks := ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M), TestBlock W D f i k σ

namespace TestBlocks

variable {W D f} (T : TestBlocks W D f)

def weights : A.LocalWeights := fun M h {K} i k σ η =>
  let b := T M K i k σ
  BlockWeight.project b.block (b.basis η) ∘L W M h i k σ η ∘L
    BlockWeight.project b.block (b.basis η)

def presentation : BlockBasis T.weights D i k σ where
  Index := (T M K i k σ).Index
  countable := (T M K i k σ).countable
  basis := (T M K i k σ).basis
  action := (T M K i k σ).action
  data := BlockWeight.restrict (D.parameter (i.trans k)) (T M K i k σ).block
    (T M K i k σ).basis (W M (i.trans k) i k σ) (T M K i k σ).entries
  weight η := (BlockWeight.op_restrict (D.parameter (i.trans k)) (T M K i k σ).block
    (T M K i k σ).basis (W M (i.trans k) i k σ) (T M K i k σ).entries η).symm

theorem localTrace :
    (A.intertwining T.weights M (i.trans k)).localTrace f i k σ =
      (A.intertwining W M (i.trans k)).localTrace f i k σ := by
  funext η
  exact (A.system.atLevel M (i.trans k) σ.val η).pairing_compression f _
    (W M (i.trans k) i k σ η) ((T M K i k σ).left η) ((T M K i k σ).right η)

/-- Differentiate the test with the same compressed weight at every order. -/
def bounds (Z : A.CasimirAction D (i.trans k) σ) (U : A.CompactModel M (i.trans k))
    (hp : (C.component M).FiniteProfiles t) :
    (A.intertwining T.weights M (i.trans k)).DerivativeBounds D f i k σ :=
  let B := T.presentation i k σ
  let g := B.growth
  Z.bounds U hp T.weights i k f g.choose g.choose_spec.choose g.choose_spec.choose_spec
    (B.localTrace f)

include T in
theorem integrable (Z : A.CasimirAction D (i.trans k) σ) (U : A.CompactModel M (i.trans k))
    (hp : (C.component M).FiniteProfiles t) (H : D.HeightPairing) :
    Integrable (D.fullTerm i k σ ((A.intertwining W M (i.trans k)).localTrace f i k σ))
      (P.axis (i.trans k)) := by
  rw [← T.localTrace i k σ]
  exact (T.bounds i k σ Z U hp).integrable H

end TestBlocks
end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
