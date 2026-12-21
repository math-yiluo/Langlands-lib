import Langlands.TraceFormula.Ordinary.FinitePlace
import Langlands.Representation.RealReductive.SphericalFunction
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-! # Archimedean tests with a prescribed central character -/

noncomputable section

open TopologicalSpace Function Langlands.RealReductive Langlands.HarishChandraSchwartz
open scoped ContDiff Manifold NNReal ENNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v w t

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

namespace Arch

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞

/-- Smooth functions on the group, using exponential charts. -/
def smooth : Submodule ℂ (G → ℂ) where
  carrier := {f | ContMDiff I 𝓘(ℝ, ℂ) ∞ f}
  zero_mem' := contMDiff_const
  add_mem' hf hg := ContMDiff.add hf hg
  smul_mem' c _ hf := ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf

theorem mem_smooth {f : G → ℂ} : f ∈ smooth R ↔ ContMDiff I 𝓘(ℝ, ℂ) ∞ f := Iff.rfl

theorem smooth_exp : ContMDiff I I ∞ R.exp := by
  let := R.rangeChartedSpace
  exact (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG

private theorem smooth_curveDeriv {q : G × ℝ → G}
    (hq : ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞ q) (f : smooth R) :
    (fun g => deriv (fun t => f.val (q (g, t))) 0) ∈ smooth R := by
  intro g
  rw [R.contMDiffAt_iff_contDiffAt_mul_exp]
  let F (Y : R.lieAlgebra) (t : ℝ) := f.val (q (g * R.exp Y, t))
  have hfirst : ContMDiff 𝓘(ℝ, R.lieAlgebra × ℝ) I ∞
      (fun p : R.lieAlgebra × ℝ => g * R.exp p.1) :=
    contMDiff_const.mul ((smooth_exp R).comp contDiff_fst.contMDiff)
  have hsecond : ContMDiff 𝓘(ℝ, R.lieAlgebra × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd :=
    contDiff_snd.contMDiff
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    (((mem_smooth R).mp f.2).comp (hq.comp (hfirst.prodMk hsecond))).contDiff
  have hderiv := hF.fderiv_apply (contDiff_const (c := (0 : ℝ)))
    (contDiff_const (c := (1 : ℝ))) (m := ∞) (n := ∞) (by simp)
  simpa only [F, fderiv_apply_one_eq_deriv] using
    hderiv.contDiffAt (x := (0 : R.lieAlgebra))

private theorem curve_diff {q : G × ℝ → G}
    (hq : ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞ q) (f : smooth R) (g : G) :
    DifferentiableAt ℝ (fun t => f.val (q (g, t))) 0 := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) ((I).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => (g, t)) :=
    contMDiff_const.prodMk (contDiff_id (𝕜 := ℝ) (E := ℝ)).contMDiff
  exact (((mem_smooth R).mp f.2).comp (hq.comp hc)).contDiff.contDiffAt.differentiableAt (by simp)

/-- Derivative in the second variable at zero. -/
def curveDeriv (q : G × ℝ → G) (hq : ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞ q) :
    Module.End ℂ (smooth R) where
  toFun f := ⟨_, smooth_curveDeriv R hq f⟩
  map_add' f k := Subtype.ext (funext fun g => deriv_add (curve_diff R hq f g) (curve_diff R hq k g))
  map_smul' c f := Subtype.ext (funext fun g => deriv_const_smul c (curve_diff R hq f g))

private theorem smooth_line (X : R.lieAlgebra) :
    ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : G × ℝ => R.exp (p.2 • X)) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => t • X) := contDiff_id.smul contDiff_const
  exact ((smooth_exp R).comp h.contMDiff).comp contMDiff_snd

/-- Left invariant vector field. -/
def left (X : R.lieAlgebra) : Module.End ℂ (smooth R) :=
  curveDeriv R (fun p => p.1 * R.exp (p.2 • X)) (contMDiff_fst.mul (smooth_line R X))

/-- Right invariant vector field. -/
def right (X : R.lieAlgebra) : Module.End ℂ (smooth R) :=
  curveDeriv R (fun p => R.exp (p.2 • X) * p.1) ((smooth_line R X).mul contMDiff_fst)

abbrev Words := List R.lieAlgebra × List R.lieAlgebra

/-- Mixed invariant derivative, including the identity at the pair of empty words. -/
def mixed (p : Words R) : Module.End ℂ (smooth R) :=
  p.1.foldr (fun X D => (left R X).comp D)
    (p.2.foldr (fun X D => (right R X).comp D) LinearMap.id)

def derivative (p : Words R) : smooth R →ₗ[ℂ] C(G, ℂ) where
  toFun f := ⟨(mixed R p f).val, ((mem_smooth R).mp (mixed R p f).2).continuous⟩
  map_add' f g := ContinuousMap.ext fun x => congrArg (fun h : smooth R => h.val x)
    ((mixed R p).map_add f g)
  map_smul' c f := ContinuousMap.ext fun x => congrArg (fun h : smooth R => h.val x)
    ((mixed R p).map_smul c f)

/-- Compact-open convergence of every mixed derivative. -/
@[instance_reducible] def smoothTopology : TopologicalSpace (smooth R) :=
  ⨅ p : Words R, induced (derivative R p) inferInstance

end Arch

open Arch

variable (Z : Subgroup G) (ζ : Z →* Circle)

/-- Support in the preimage of a prescribed compact set of cosets. -/
def supportedOver (C : Compacts (G ⧸ Z)) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ x, QuotientGroup.mk x ∉ C → f x = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg x hx := by simp only [Pi.add_apply, hf x hx, hg x hx, add_zero]
  smul_mem' c f hf x hx := by simp only [Pi.smul_apply, hf x hx, smul_zero]

def archCompactFunctions : Submodule ℂ (G → ℂ) where
  carrier := {f | f ∈ smooth R ∧ f ∈ equivariantSpace Z ζ ∧ CompactModulo Z f}
  zero_mem' := ⟨zero_mem _, zero_mem _, ∅, isCompact_empty, fun _ h => (h rfl).elim⟩
  add_mem' {f g} hf hg := by
    obtain ⟨hf, ef, C, hC, sf⟩ := hf
    obtain ⟨hg, eg, D, hD, sg⟩ := hg
    refine ⟨add_mem hf hg, add_mem ef eg, C ∪ D, hC.union hD, fun x hx => ?_⟩
    by_cases h : f x = 0
    · exact Or.inr (sg x (by simpa [h] using hx))
    · exact Or.inl (sf x h)
  smul_mem' c f hf := by
    obtain ⟨hf, ef, C, hC, sf⟩ := hf
    exact ⟨Submodule.smul_mem _ c hf, Submodule.smul_mem _ c ef, C, hC,
      fun x hx => sf x fun h => hx (by simp [h])⟩

/-- The topology on fixed support and, optionally, fixed compact types. -/
@[instance_reducible] def Arch.pieceTopology (M : Submodule ℂ (G → ℂ)) (hM : M ≤ smooth R) :
    TopologicalSpace M :=
  induced (Submodule.inclusion hM) (smoothTopology R)

/-- Smooth equivariant tests compactly supported modulo the center. -/
def archCompact : TestModel G where
  carrier := archCompactFunctions R Z ζ
  finalTopology := ⨆ C : Compacts (G ⧸ Z),
    coinduced (Submodule.inclusion (inf_le_left (a := archCompactFunctions R Z ζ)
      (b := supportedOver Z C))) (pieceTopology R _ fun _ hf => hf.1.1)

/-- A finite-dimensional bound on the space of functions of the two compact variables. -/
abbrev Arch.Types := {E : Submodule ℂ (R.maximalCompact × R.maximalCompact → ℂ) // E.FG}

def archTypes (E : Types R) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ x : G, (fun p : R.maximalCompact × R.maximalCompact =>
    f ((p.1 : G) * x * (p.2 : G))) ∈ E.val}
  zero_mem' _ := zero_mem _
  add_mem' hf hg x := E.val.add_mem (hf x) (hg x)
  smul_mem' c _ hf x := E.val.smul_mem c (hf x)

def archHeckeFunctions : Submodule ℂ (G → ℂ) where
  carrier := {f | f ∈ archCompactFunctions R Z ζ ∧ ∃ E, f ∈ archTypes R E}
  zero_mem' := ⟨zero_mem _, ⟨⊥, Submodule.fg_bot⟩, zero_mem _⟩
  add_mem' hf hg := by
    obtain ⟨hf, E, hE⟩ := hf
    obtain ⟨hg, D, hD⟩ := hg
    exact ⟨add_mem hf hg, ⟨E.val ⊔ D.val, E.property.sup D.property⟩,
      fun x => Submodule.add_mem_sup (hE x) (hD x)⟩
  smul_mem' c f hf := by
    obtain ⟨hf, E, hE⟩ := hf
    exact ⟨Submodule.smul_mem _ c hf, E, Submodule.smul_mem _ c hE⟩

/-- The Hecke space, with support and the compact types fixed at each step. -/
def archHecke : TestModel G where
  carrier := archHeckeFunctions R Z ζ
  finalTopology := ⨆ (C : Compacts (G ⧸ Z)) (E : Types R),
    coinduced (Submodule.inclusion (inf_le_left (a := archHeckeFunctions R Z ζ)
      (b := supportedOver Z C ⊓ archTypes R E))) (pieceTopology R _ fun _ hf => hf.1.1.1)

namespace Arch

variable (Ξ σ : G → ℝ)

/-- Weighted seminorms, allowed to be infinite before restricting the domain. -/
def bound (i : Words R × ℝ≥0) (f : smooth R) : ℝ≥0∞ :=
  nu Ξ σ i.2 (mixed R i.1 f).val

theorem bound_add (i : Words R × ℝ≥0) (f g : smooth R) :
    bound R Ξ σ i (f + g) ≤ bound R Ξ σ i f + bound R Ξ σ i g := by
  simp only [bound, map_add, Submodule.coe_add]
  exact nu_add_le _ _

theorem bound_smul (i : Words R × ℝ≥0) (c : ℂ) (f : smooth R) :
    bound R Ξ σ i (c • f) = ‖c‖ₑ * bound R Ξ σ i f := by
  simp only [bound, map_smul, Submodule.coe_smul_of_tower, nu_smul]

/-- The central law is imposed on the original function. All derivatives enter the bounds. -/
def weightedFunctions : Submodule ℂ (G → ℂ) where
  carrier := {f | f ∈ equivariantSpace Z ζ ∧ ∃ hf : f ∈ smooth R,
    ∀ i, bound R Ξ σ i ⟨f, hf⟩ < ⊤}
  zero_mem' := by
    refine ⟨zero_mem _, zero_mem _, fun i => ?_⟩
    change bound R Ξ σ i 0 < ⊤
    simp [bound]
  add_mem' {f g} hf hg := by
    obtain ⟨ef, hf, pf⟩ := hf
    obtain ⟨eg, hg, pg⟩ := hg
    exact ⟨add_mem ef eg, add_mem hf hg, fun i =>
      (bound_add R Ξ σ i ⟨f, hf⟩ ⟨g, hg⟩).trans_lt (ENNReal.add_lt_top.mpr ⟨pf i, pg i⟩)⟩
  smul_mem' c f hf := by
    obtain ⟨ef, hf, pf⟩ := hf
    refine ⟨Submodule.smul_mem _ c ef, Submodule.smul_mem _ c hf, fun i => ?_⟩
    change bound R Ξ σ i (c • (⟨f, hf⟩ : smooth R)) < ⊤
    rw [bound_smul]
    exact ENNReal.mul_lt_top enorm_lt_top (pf i)

def asSmooth : weightedFunctions R Z ζ Ξ σ →ₗ[ℂ] smooth R :=
  Submodule.inclusion fun _ h => h.2.choose

theorem bound_ne_top (i : Words R × ℝ≥0) (f : weightedFunctions R Z ζ Ξ σ) :
    bound R Ξ σ i (asSmooth R Z ζ Ξ σ f) ≠ ⊤ := (f.property.2.choose_spec i).ne

/-- Mixed derivative supremum seminorms on the equivariant subspace. -/
def seminorms : SeminormFamily ℂ (weightedFunctions R Z ζ Ξ σ) (Words R × ℝ≥0) := fun i =>
  Seminorm.of (fun f => (bound R Ξ σ i (asSmooth R Z ζ Ξ σ f)).toReal)
    (fun f g => by
      rw [map_add, ← ENNReal.toReal_add (bound_ne_top R Z ζ Ξ σ i f) (bound_ne_top R Z ζ Ξ σ i g)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨bound_ne_top R Z ζ Ξ σ i f, bound_ne_top R Z ζ Ξ σ i g⟩) (bound_add R Ξ σ i _ _))
    (fun c f => by rw [map_smul, bound_smul, ENNReal.toReal_mul, toReal_enorm])

end Arch

variable {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B]
  {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (π : G →* Q) {S : RealReductiveGroup B Q} (d : S.IwasawaCoordinates)

/-- Harish-Chandra Schwartz space for the quotient realization `π` with Iwasawa data `d`. -/
def archSchwartz : TestModel G where
  carrier := weightedFunctions R Z ζ (RealReductiveGroup.sphericalXi d ∘ π) (S.cartanLength ∘ π)
  finalTopology := (seminorms R Z ζ (RealReductiveGroup.sphericalXi d ∘ π)
    (S.cartanLength ∘ π)).moduleFilterBasis.topology

def archSchwartzSeminorms : SeminormFamily ℂ (archSchwartz R Z ζ π d).Tests (Words R × ℝ≥0) :=
  seminorms R Z ζ (RealReductiveGroup.sphericalXi d ∘ π) (S.cartanLength ∘ π)

/-- Passing to the locally convex topology preserves this seminorm topology. -/
theorem archSchwartz_withSeminorms : WithSeminorms (archSchwartzSeminorms R Z ζ π d) := by
  let D := archSchwartz R Z ζ π d
  change WithSeminorms _ (topology := D.topology)
  have e : D.topology = D.finalTopology := by
    let : TopologicalSpace (archSchwartz R Z ζ π d).Tests := D.finalTopology
    have h : WithSeminorms (archSchwartzSeminorms R Z ζ π d) := ⟨rfl⟩
    exact le_antisymm (sInf_le ⟨le_rfl, h.isTopologicalAddGroup, h.continuousSMul,
      h.toLocallyConvexSpace⟩) D.final_le
  exact ⟨e⟩

/-- Smooth compact approximation for the central quotient, including continuity of the inclusion. -/
def ArchCompactDensityStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) (Z : Subgroup G) (ζ : Z →* Circle),
    Z ≤ Subgroup.center G → Continuous ζ →
    ∀ {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
      [TopologicalSpace B] [IsModuleTopology ℝ B]
      {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      (π : G →* Q) {S : RealReductiveGroup B Q} (d : S.IwasawaCoordinates),
      Continuous π → IsOpenMap π → Surjective π → π.ker = Z →
      (archCompact R Z ζ).DenseInclusion (archSchwartz R Z ζ π d)

end Langlands.TraceFormula.Ordinary
