import Langlands.TraceFormula.Ordinary.ArchHecke
import Langlands.Representation.RealReductive.ZeroGroupTestFunction
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.SliceSchwartzTest

/-! # Archimedean restriction along the real split component -/

noncomputable section

open Langlands.RealReductive Function
open scoped NNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.Arch

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (hR : R.IsInnerType) (ζ : R.splitComponent →* Circle)

local notation "S" => R.zeroReductive hR

/-- The quotient realization on the norm-one subgroup. -/
theorem zeroProjection_ker : (R.zeroProjection hR).ker = R.splitComponent := by
  ext g
  constructor
  · intro hg
    change R.zeroProjection hR g = 1 at hg
    have e := R.zeroProjection_mul_splitProjection hR g
    rw [hg, OneMemClass.coe_one, one_mul] at e
    exact e ▸ (R.splitProjection hR g).property
  · intro hg
    exact R.zeroProjection_splitComponent hR ⟨g, hg⟩

theorem zeroProjection_open : IsOpenMap (R.zeroProjection hR) :=
  isOpenMap_fst.comp (R.zeroSplitEquiv hR).symm.toHomeomorph.isOpenMap

/-- Convert Arthur's character convention to the split-component test convention. -/
def splitCharacter : R.splitComponent →* ℂˣ := Circle.toUnits.comp ζ⁻¹

@[simp] theorem splitCharacter_apply (a : R.splitComponent) :
    (splitCharacter R ζ a : ℂ) = (ζ a : ℂ)⁻¹ := rfl

theorem continuous_splitCharacter (hζ : Continuous ζ) :
    Continuous fun a : R.splitComponent => (splitCharacter R ζ a : ℂ) :=
  continuous_subtype_val.comp hζ.inv

include hR in
theorem split_compactModulo_iff {f : G → ℂ} (hf : f ∈ equivariantSpace R.splitComponent ζ) :
    CompactModulo R.splitComponent f ↔ HasCompactSupport (fun m : R.zeroGroup => f m) := by
  let : T2Space G := R.t2Space
  let : R.splitComponent.Normal := Subgroup.normal_of_le_center (R.splitComponent_le_center hR)
  constructor
  · rintro ⟨C, hC, h⟩
    let p := QuotientGroup.lift R.splitComponent (R.zeroProjection hR) (zeroProjection_ker R hR).ge
    have hp : Continuous p := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (R.continuous_zeroProjection hR)
    apply (hC.image hp).of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => ⟨QuotientGroup.mk (x : G), h _ hx,
      R.zeroProjection_zeroGroup hR x⟩) (hC.image hp).isClosed
  · intro h
    let q : R.zeroGroup → G ⧸ R.splitComponent := fun m => QuotientGroup.mk (m : G)
    refine ⟨q '' tsupport (fun m : R.zeroGroup => f m),
      h.image (QuotientGroup.continuous_mk.comp continuous_subtype_val), fun g hg => ?_⟩
    let m := R.zeroProjection hR g
    let a := R.splitProjection hR g
    have hm : f m ≠ 0 := by
      intro he
      apply hg
      rw [← R.splitProjection_mul_zeroProjection hR g, hf a m, he, mul_zero]
    refine ⟨m, subset_tsupport _ hm, ?_⟩
    change QuotientGroup.mk' R.splitComponent (m : G) = QuotientGroup.mk' R.splitComponent g
    have ha : QuotientGroup.mk' R.splitComponent (R.splitProjection hR g : G) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr a.property
    conv_rhs => rw [← R.zeroProjection_mul_splitProjection hR g, map_mul, ha, mul_one]

include hR in
/-- The compact tests agree, with inverse character, on the whole group. -/
theorem compact_split_eq : (archCompact R R.splitComponent ζ).carrier =
    TestFunction R (splitCharacter R ζ) := by
  ext f
  constructor
  · intro hf
    exact ⟨hf.1, (split_compactModulo_iff R hR ζ hf.2.1).mp hf.2.2, hf.2.1⟩
  · intro hf
    exact ⟨hf.1, hf.2.2, (split_compactModulo_iff R hR ζ hf.2.2).mpr hf.2.1⟩

private theorem restrict_compact {f : G → ℂ} (hf : f ∈ (archCompact R R.splitComponent ζ).carrier) :
    (fun m : R.zeroGroup => f m) ∈ (S).smoothTestFunctions :=
  ⟨R.contMDiff_restrict hR hf.1, (split_compactModulo_iff R hR ζ hf.2.1).mp hf.2.2⟩

private theorem extend_compact (hζ : Continuous ζ) {φ : R.zeroGroup → ℂ}
    (hφ : φ ∈ (S).smoothTestFunctions) :
    R.extendTestFunction hR (splitCharacter R ζ) φ ∈ (archCompact R R.splitComponent ζ).carrier := by
  rw [compact_split_eq R hR ζ]
  apply R.extendTestFunction_mem_testFunction hR _ (continuous_splitCharacter R ζ hζ)
  refine ⟨hφ.1, hφ.2.comp_homeomorph (R.zeroGroupHomeomorph hR), ?_⟩
  intro a g
  have ha : a = 1 := by
    apply Subtype.ext
    exact Subgroup.mem_bot.mp (show a.val ∈ (⊥ : Subgroup R.zeroGroup) by
      rw [← R.zeroReductive_splitComponent hR]
      exact a.property)
  subst a
  simp

/-- Restriction of smooth compact tests to the norm-one subgroup. -/
def restrictCompact (hζ : Continuous ζ) :
    (archCompact R R.splitComponent ζ).Tests ≃ₗ[ℂ] (S).smoothTestFunctions where
  toFun f := ⟨fun m => f m, restrict_compact R hR ζ (TestModel.mem f)⟩
  invFun φ := (archCompact R R.splitComponent ζ).test _ (extend_compact R hR ζ hζ φ.property)
  left_inv f := by
    apply TestModel.ext
    intro g
    change R.extendTestFunction hR (splitCharacter R ζ) (fun m : R.zeroGroup => f m) g = f g
    exact ((TestModel.mem f).2.1 (R.splitProjection hR g) (R.zeroProjection hR g)).symm.trans
      (congrArg f (R.splitProjection_mul_zeroProjection hR g))
  right_inv φ := Subtype.ext (R.extendTestFunction_restrict hR (splitCharacter R ζ) φ.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictCompact_apply (hζ : Continuous ζ)
    (f : (archCompact R R.splitComponent ζ).Tests) (m : R.zeroGroup) :
    (restrictCompact R hR ζ hζ f).val m = f m := rfl

@[simp] theorem restrictCompact_symm_apply (hζ : Continuous ζ)
    (φ : (S).smoothTestFunctions) (g : G) :
    (restrictCompact R hR ζ hζ).symm φ g =
      (ζ (R.splitProjection hR g) : ℂ)⁻¹ * φ.val (R.zeroProjection hR g) := rfl

private def fromCompact (k : (S).maximalCompact) : R.maximalCompact :=
  ⟨k.val.val, show k.val ∈ R.maximalCompact.subgroupOf R.zeroGroup from
    R.zeroReductive_maximalCompact hR ▸ k.property⟩

private def toCompact (k : R.maximalCompact) : (S).maximalCompact :=
  ⟨⟨k.val, R.maximalCompact_le_zeroGroup k.property⟩, by
    rw [R.zeroReductive_maximalCompact]
    exact k.property⟩

/-- Restricting to the norm-one group sends Hecke tests to bi-finite manifold tests. -/
theorem restrict_hecke {f : G → ℂ} (hf : f ∈ (archHecke R R.splitComponent ζ).carrier) :
    (fun m : R.zeroGroup => f m) ∈ (S).biKFiniteTestFunctions := by
  obtain ⟨hc, W, hW, h⟩ := (mem_archHecke_iff R R.splitComponent ζ f).mp hf
  let L : (G → ℂ) →ₗ[ℂ] (R.zeroGroup → ℂ) :=
    { toFun := fun F m => F m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨restrict_compact R hR ζ hc, W.map L, hW.map L, fun p => ?_⟩
  exact ⟨_, h (fromCompact R hR p.1, fromCompact R hR p.2), rfl⟩

theorem extend_hecke (hζ : Continuous ζ) {φ : R.zeroGroup → ℂ}
    (hφ : φ ∈ (S).biKFiniteTestFunctions) :
    R.extendTestFunction hR (splitCharacter R ζ) φ ∈ (archHecke R R.splitComponent ζ).carrier := by
  let L : (R.zeroGroup → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := R.extendTestFunction hR (splitCharacter R ζ)
      map_add' := fun f g => funext fun x => mul_add _ _ _
      map_smul' := fun c f => funext fun x => mul_left_comm _ _ _ }
  obtain ⟨hc, W, hW, h⟩ := hφ
  refine (mem_archHecke_iff R R.splitComponent ζ _).mpr
    ⟨extend_compact R hR ζ hζ hc, W.map L, hW.map L, fun p => ?_⟩
  refine ⟨_, h (toCompact R hR p.1, toCompact R hR p.2), ?_⟩
  funext g
  let k : R.zeroGroup := (toCompact R hR p.1).val
  let l : R.zeroGroup := (toCompact R hR p.2).val
  change (splitCharacter R ζ (R.splitProjection hR g) : ℂ) *
    φ (k * R.zeroProjection hR g * l) = R.extendTestFunction hR (splitCharacter R ζ) φ
      ((k : G) * g * (l : G))
  simp only [RealReductiveGroup.extendTestFunction, map_mul, R.zeroProjection_zeroGroup,
    R.splitProjection_zeroGroup, one_mul, mul_one]

/-- Restriction and the inverse character extension on the two-sided Hecke spaces. -/
def restrictHecke (hζ : Continuous ζ) :
    (archHecke R R.splitComponent ζ).Tests ≃ₗ[ℂ] (S).biKFiniteTestFunctions where
  toFun f := ⟨fun m => f m, restrict_hecke R hR ζ (TestModel.mem f)⟩
  invFun φ := (archHecke R R.splitComponent ζ).test _ (extend_hecke R hR ζ hζ φ.property)
  left_inv f := TestModel.ext fun g => congrArg (fun u : (archCompact R R.splitComponent ζ).Tests =>
    u g) ((restrictCompact R hR ζ hζ).symm_apply_apply
      (archHeckeInclusion R R.splitComponent ζ f))
  right_inv φ := Subtype.ext (R.extendTestFunction_restrict hR (splitCharacter R ζ) φ.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictHecke_apply (hζ : Continuous ζ)
    (f : (archHecke R R.splitComponent ζ).Tests) (m : R.zeroGroup) :
    (restrictHecke R hR ζ hζ f).val m = f m := rfl

@[simp] theorem restrictHecke_symm_apply (hζ : Continuous ζ)
    (φ : (S).biKFiniteTestFunctions) (g : G) :
    (restrictHecke R hR ζ hζ).symm φ g =
      (ζ (R.splitProjection hR g) : ℂ)⁻¹ * φ.val (R.zeroProjection hR g) := rfl

/-- Specialize the two density assertions using the actual split quotient. -/
theorem split_dense_of (hc : ArchCompactDensityStatement.{u,v,u,v})
    (hk : ArchHeckeDensityStatement.{u,v}) (hζ : Continuous ζ) (d : (S).IwasawaCoordinates) :
    (archHecke R R.splitComponent ζ).DenseInclusion
      (archSchwartz R R.splitComponent ζ (R.zeroProjection hR) d) :=
  archHecke_dense_of R R.splitComponent ζ hc hk (R.splitComponent_le_center hR) hζ _ d
    (R.continuous_zeroProjection hR) (zeroProjection_open R hR)
    (fun m => ⟨m, R.zeroProjection_zeroGroup hR m⟩) (zeroProjection_ker R hR)

open RealReductiveGroup

section Ambient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- The derivative conventions agree on the norm-one subgroup. -/
theorem mixed_zero (l r : List R.zeroGroupLieAlgebra) (f : smooth (S)) :
    (mixed (S) (l, r) f).val = R.mixedInvariantDerivative l r f.val := by
  induction l with
  | nil =>
    induction r with
    | nil => rfl
    | cons X r ih => exact congrArg (R.rightInvariantDerivative X) ih
  | cons X l ih => exact congrArg (R.leftInvariantDerivative X) ih

variable (d : R.IwasawaCoordinates)

local notation "Ξ₀" => (fun m : R.zeroGroup => sphericalXi d (m : G))
local notation "σ₀" => (fun m : R.zeroGroup => R.cartanLength (m : G))

theorem bound_zero (l r : List R.zeroGroupLieAlgebra) (s : ℝ≥0) (f : smooth (S)) :
    bound (S) Ξ₀ σ₀ ((l, r), s) f = schwartzDerivativeSeminorm d l r s f.val :=
  congrArg (HarishChandraSchwartz.nu Ξ₀ σ₀ s) (mixed_zero R hR l r f)

/-- Use the ambient spherical function and length restricted to the norm-one group. -/
theorem weighted_zero_eq : weightedFunctions (S) ⊥ 1 Ξ₀ σ₀ = schwartzSubmodule d := by
  ext f
  constructor
  · rintro ⟨_, hf, hb⟩
    refine ⟨R.isSmoothOnZeroGroup_of_contMDiff hR hf, fun l r s hs => ?_⟩
    exact (bound_zero R hR d l r ⟨s, hs⟩ ⟨f, hf⟩) ▸ hb ((l, r), ⟨s, hs⟩)
  · intro hf
    have hm : f ∈ smooth (S) := fun m =>
      (S).contMDiffAt_iff_contDiffAt_mul_exp.mpr (hf.1 m)
    refine ⟨?_, hm, ?_⟩
    · intro z x
      simp [show z.val = 1 from z.property]
    · rintro ⟨⟨l, r⟩, s⟩
      exact (bound_zero R hR d l r s ⟨f, hm⟩).trans_lt (hf.2 l r s s.2)

/-- The comparison on actual functions, with the index change for the seminorms below. -/
def weightedZeroEquiv : weightedFunctions (S) ⊥ 1 Ξ₀ σ₀ ≃ₗ[ℂ] schwartzSubmodule d :=
  LinearEquiv.ofEq _ _ (weighted_zero_eq R hR d)

theorem seminorms_zero (l r : List R.zeroGroupLieAlgebra) (s : ℝ≥0)
    (f : weightedFunctions (S) ⊥ 1 Ξ₀ σ₀) :
    seminorms (S) ⊥ 1 Ξ₀ σ₀ ((l, r), s) f =
      schwartzSeminormFamily d (l, r, ⟨s, s.2⟩) (weightedZeroEquiv R hR d f) :=
  congrArg ENNReal.toReal (bound_zero R hR d l r s (asSmooth (S) ⊥ 1 Ξ₀ σ₀ f))

end Ambient

/-- The split quotient comparison for Schwartz topologies using the same quotient weights. -/
def SplitSchwartzStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) (hR : R.IsInnerType) (ζ : R.splitComponent →* Circle),
    Continuous ζ → ∀ d : (R.zeroReductive hR).IwasawaCoordinates,
      ∃ e : (archSchwartz R R.splitComponent ζ (R.zeroProjection hR) d).Tests ≃L[ℂ]
          (archSchwartz (R.zeroReductive hR) ⊥ 1 (MonoidHom.id R.zeroGroup) d).Tests,
        (∀ f m, e f m = f (m : G)) ∧
        ∀ φ g, e.symm φ g = (ζ (R.splitProjection hR g) : ℂ)⁻¹ * φ (R.zeroProjection hR g)

end Langlands.TraceFormula.Ordinary.Arch
