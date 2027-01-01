import Langlands.TraceFormula.Ordinary.OutsideSplitChamberBlock
import Langlands.TraceFormula.Ordinary.IntertwiningBlock

/-! # Forward intertwining blocks on the split compact picture -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

open MeasureTheory Filter Langlands.GMFamily InnerProductSpace
open scoped Classical InnerProductSpace Topology
open Langlands.Global Langlands.CompactIwasawa Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary
open ChamberSplitting OutsideSplitting BlockWeight

namespace ChamberSplitting

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace X] [NormedAddCommGroup Y]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Submodule ℂ H}
  {J : X → Type} [∀ x, NormedAddCommGroup (J x)] [∀ x, InnerProductSpace ℂ (J x)]
  {a : Submodule ℝ E}

/-- Near zero in the ray variable, compare each input basis vector with a
finite block of a forward intertwining map in the common compact picture. -/
structure ForwardRays (p : X → Y) (R : Finset E) (U : Submodule ℝ E)
    (b : AdaptedBasis V) (e : ∀ x, J x ≃ₗᵢ[ℂ] H) (T : ∀ x, Operators a (J x)) where
  keep : Set X
  measurable : MeasurableSet keep
  family : ∀ x ∈ keep, ∀ i ∈ b.block, ∀ j ∈ b.block,
    IsFamily R a ((T x).matrix (b.pull (e x) i) (b.pull (e x) j))
  ray : ChamberRay R U
  factors : RayFactors p a ray
  blocks : ∀ j ∈ b.block, ∀ Q ∈ parabolics R a,
    IntertwiningBlock p keep
      (fun x t => (factors.shifts x).fixed a Q (extendParam U a (t • ray.dir)))
      (b.basis j) (fun x t => e x (T x Q (extendParam U a (t • ray.dir)) (b.pull (e x) j)))

namespace ForwardRays
variable {p : X → Y} {R : Finset E} {U : Submodule ℝ E} {b : AdaptedBasis V}
  {e : ∀ x, J x ≃ₗᵢ[ℂ] H} {T : ∀ x, Operators a (J x)}
  (B : ForwardRays p R U b e T)

/-- Extend by zero outside the domain used for the forward comparisons. -/
def cut (x : X) : Operators a (J x) := if x ∈ B.keep then T x else 0

theorem cut_eq {x : X} (hx : x ∈ B.keep) : B.cut x = T x := ite_eq_left hx

theorem family_cut (x : X) (i : b.Index) (hi : i ∈ b.block) (j : b.Index) (hj : j ∈ b.block) :
    IsFamily R a ((B.cut x).matrix (b.pull (e x) i) (b.pull (e x) j)) := by
  by_cases hx : x ∈ B.keep
  · rw [B.cut_eq hx]
    exact B.family x hx i hi j hj
  · have hz : (B.cut x).matrix (b.pull (e x) i) (b.pull (e x) j) = 0 := by
      funext Q Λ
      simp [Operators.matrix, cut, hx]
    rw [hz]
    exact ⟨fun _ _ => contDiff_const, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem zero_of_notMem (hR : IsRootSet R) (ha : IsLeviSpace R a) (hU : U ∈ leviSpaces R a)
    {x : X} (hx : x ∉ B.keep) : (B.cut x).blockInduced R U b.block (b.pull (e x)) = 0 := by
  have h (i : b.Index) (hi : i ∈ b.block) (j : b.Index) (hj : j ∈ b.block) :
      inducedValue R a ((B.cut x).matrix (b.pull (e x) i) (b.pull (e x) j)) U = 0 := by
    apply tendsto_nhds_unique (induced_limit hR ha (B.family_cut x i hi j hj) hU)
    have hz : (B.cut x).matrix (b.pull (e x) i) (b.pull (e x) j) = 0 := by
      funext Q Λ
      simp [Operators.matrix, cut, hx]
    rw [hz]
    simp [cM, GMFamily.inducedFamily]
  unfold Operators.blockInduced
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  rw [h i hi j hj, zero_smul]

theorem controlled (hR : IsRootSet R) (ha : IsLeviSpace R a) (hU : U ∈ leviSpaces R a)
    (i : b.Index) (hi : i ∈ b.block) (j : b.Index) (hj : j ∈ b.block) :
    ControlledScalar p (fun x => ⟪b.pull (e x) i,
      (B.cut x).blockInduced R U b.block (b.pull (e x)) (b.pull (e x) j)⟫_ℂ) := by
  simp_rw [Operators.inner_blockInduced _ _ _ _ _ hi hj]
  refine B.factors.controlled hR ha hU B.measurable (fun x => B.family_cut x i hi j hj) ?_ ?_
  · intro x hx
    funext Q Λ
    simp [cut, hx, Operators.matrix]
  · intro Q hQ
    let A := B.blocks j hj Q hQ
    refine ⟨A.coefficient (b.basis i), fun x hx => ?_⟩
    refine Filter.EventuallyEq.trans ?_ (A.inner (b.basis i) x hx)
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [B.cut_eq hx, Operators.matrix, AdaptedBasis.pull_apply]
    exact (e x).symm.inner_map_eq_flip _ _

end ForwardRays
end ChamberSplitting

namespace OutsideRatios.SplitDual.Upper
open scoped CategoryTheory.MonObj

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)
  (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
  (f : C.normOne) (L U : Submodule ℝ ℝ)
  (T : ∀ x : L, Operators axis (discreteSections F C hC π hπ x.val).E)

/-- Forward comparisons on the finite block using the canonical twist isometries. -/
abbrev SectionRays := ForwardRays (fun x : L => x.val) roots U (sectionBasis F C hC π hπ dg f)
  (fun x => changeTwist F C hC (discreteCharacter π hπ) x.val 0) T

variable (B : SectionRays F C hC π hπ dg f L U T)

/-- The chamber limit on the test block over the retained twists, zero elsewhere. -/
def rayWeight (x : L) := chamberWeight F C hC π hπ dg f U x.val (B.cut x)

theorem rayWeight_controlled (hU : U ∈ leviSpaces roots axis) :
    ControlledWeight F C hC π hπ dg f L (rayWeight F C hC π hπ dg f L U T B) :=
  B.controlled root_set axis_levi hU

theorem rayWeight_zero (hU : U ∈ leviSpaces roots axis) (x : L) (hx : x ∉ B.keep) :
    rayWeight F C hC π hπ dg f L U T B x = 0 :=
  B.zero_of_notMem root_set axis_levi hU hx

theorem rayWeight_limit (hU : U ∈ leviSpaces roots axis) (x : L) (hx : x ∈ B.keep) :
    Tendsto (fun y : U => operatorTrace ((T x).sum roots U (innerSL ℝ y) ∘L
      (discreteSections F C hC π hπ x.val).action dg f.val)) (approach roots U)
      (𝓝 (weightedTrace F C hC π hπ dg f L (rayWeight F C hC π hπ dg f L U T B) x)) := by
  have h := chamberWeight_trace_limit F C hC π hπ dg f U x.val (B.cut x) hU (B.family_cut x)
  unfold weightedTrace rayWeight
  rw [B.cut_eq hx] at h ⊢
  exact h

end OutsideRatios.SplitDual.Upper
end Langlands.TraceFormula.Ordinary
