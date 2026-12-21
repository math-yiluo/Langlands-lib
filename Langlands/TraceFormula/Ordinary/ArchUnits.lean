import Langlands.TraceFormula.Ordinary.ArchTorus
import Langlands.Representation.RealReductive.ReductiveProductUnits

/-! # Real and complex units in the central test spaces -/

noncomputable section

open Langlands.RealReductive Langlands.Shimura Filter Topology
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.ArchTorus

universe u v w

section Units

variable (K : Type u) [RCLike K]

scoped instance (priority := low) unitsModuleTopology : IsModuleTopology ℝ K :=
  isModuleTopologyOfFiniteDimensional

theorem star_positive : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ K).IsPositive := by
  intro x hx
  change 0 < Algebra.trace ℝ K (conj x * x)
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow]
  change 0 < Algebra.trace ℝ K (algebraMap ℝ K (‖x‖ ^ 2))
  rw [Algebra.trace_algebraMap, nsmul_eq_mul]
  exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (pow_pos (norm_pos_iff.mpr hx) 2)

/-- The full group of units, with the standard real or complex adjoint. -/
def unitsGroup : RealReductiveGroup K Kˣ where
  dagger := AlgebraInvolution.ofStar
  dagger_isPositive := star_positive K
  toUnits := MonoidHom.id _
  isEmbedding := Topology.IsEmbedding.id
  equations := ∅
  equations_le := Set.empty_subset _
  hull := ⊤
  mem_hull u := ⟨fun _ _ hp => absurd hp (Set.notMem_empty _), fun _ => Subgroup.mem_top u⟩
  dagger_mem_hull _ _ := Subgroup.mem_top _
  range_le := le_top
  isOpen_range := by
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun u => Subgroup.mem_subgroupOf.mpr ⟨u.1, rfl⟩
  dagger_mem_range g := ⟨AlgebraInvolution.ofStar.units g, rfl⟩

theorem units_dense (χ : (⊤ : Subgroup Kˣ) →* Circle) :
    (archHecke (unitsGroup K) ⊤ χ).DenseInclusion (schwartz (unitsGroup K) χ) :=
  dense (unitsGroup K) χ

end Units

section LocallyConstant

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

theorem smooth_of_locallyConstant {A : Type v} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) {f : G → ℂ} (h : IsLocallyConstant f) :
    f ∈ Arch.smooth R := by
  let := R.expChartedSpace
  intro x
  exact (contMDiffAt_const (c := f x)).congr_of_eventuallyEq
    ((IsLocallyConstant.iff_eventually_eq _).mp h x)

end LocallyConstant

section Sign

def realSign : ℝˣ →* Circle where
  toFun x := if 0 < (x : ℝ) then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul]
    rcases lt_or_gt_of_ne x.ne_zero with hx | hx <;>
      rcases lt_or_gt_of_ne y.ne_zero with hy | hy
    · simp [hx.not_gt, hy.not_gt, mul_pos_of_neg_of_neg hx hy]
    · simp [hx.not_gt, hy, (mul_neg_of_neg_of_pos hx hy).not_gt]
    · simp [hx, hy.not_gt, (mul_neg_of_pos_of_neg hx hy).not_gt]
    · simp [hx, hy, mul_pos hx hy]

theorem realSign_locallyConstant : IsLocallyConstant realSign := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hc : Continuous (fun y : ℝˣ => (y : ℝ)) := Units.continuous_val
  rcases lt_or_gt_of_ne x.ne_zero with hx | hx
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    simp [realSign, hx.not_gt, (show (y : ℝ) < 0 from hy).not_gt]
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    simp [realSign, hx, show 0 < (y : ℝ) from hy]

def signCharacter : (⊤ : Subgroup ℝˣ) →* Circle := realSign.comp (⊤ : Subgroup ℝˣ).subtype

theorem signCharacter_continuous : Continuous signCharacter :=
  realSign_locallyConstant.continuous.comp continuous_subtype_val

theorem signCharacter_ne_one : signCharacter ≠ 1 := by
  intro h
  have e := congrArg (fun χ : (⊤ : Subgroup ℝˣ) →* Circle =>
    (χ ⟨-1, trivial⟩ : ℂ)) h
  norm_num [signCharacter, realSign] at e

def signTest : (archHecke (unitsGroup ℝ) ⊤ signCharacter).Tests := by
  refine TestModel.test _ (fun x => (realSign x : ℂ)⁻¹) ?_
  apply (mem_hecke _ _ _).mpr
  constructor
  · intro z x
    change (realSign (z.val * x) : ℂ)⁻¹ = (realSign z.val : ℂ)⁻¹ * (realSign x : ℂ)⁻¹
    rw [map_mul, Circle.coe_mul, mul_inv]
  · exact smooth_of_locallyConstant _ (realSign_locallyConstant.comp (fun z => (z : ℂ)⁻¹))

@[simp] theorem signTest_one : signTest 1 = 1 := by
  change (realSign 1 : ℂ)⁻¹ = 1
  simp

@[simp] theorem signTest_neg_one : signTest (-1) = -1 := by
  change (realSign (-1) : ℂ)⁻¹ = -1
  norm_num [realSign]

def signSchwartz : (schwartz (unitsGroup ℝ) signCharacter).Tests :=
  heckeEquiv _ _ signTest

theorem signSchwartz_ne_zero : signSchwartz ≠ 0 := by
  intro h
  have e : signTest 1 = 0 := DFunLike.congr_fun h 1
  simp at e

theorem signSchwartz_span (f : (schwartz (unitsGroup ℝ) signCharacter).Tests) :
    f = f 1 • signSchwartz := by
  apply TestModel.ext
  intro x
  have hf := ((mem_schwartz _ _ _).mp (TestModel.mem f)).1
  rw [value_at_one signCharacter hf x, mul_comm]
  rfl

end Sign

section CentralFactor

variable (G : Type w) [Group G] {K : Type u} [RCLike K] (χ : Kˣ →* Circle)

/-- The character of the central factor in the product with the units. -/
def factorCharacter : (MonoidHom.fst G Kˣ).ker →* Circle :=
  χ.comp ((MonoidHom.snd G Kˣ).comp (MonoidHom.fst G Kˣ).ker.subtype)

theorem factor_central (K : Type u) [RCLike K] :
    (MonoidHom.fst G Kˣ).ker ≤ Subgroup.center (G × Kˣ) := by
  rintro ⟨g, a⟩ hg
  have h : g = 1 := hg
  subst g
  exact Subgroup.mem_center_iff.mpr fun y => Prod.ext
    ((mul_one y.1).trans (one_mul y.1).symm) (mul_comm y.2 a)

theorem factor_ne_bot (K : Type u) [RCLike K] : (MonoidHom.fst G Kˣ).ker ≠ ⊥ := by
  intro h
  have hm : ((1 : G), (-1 : Kˣ)) ∈ (MonoidHom.fst G Kˣ).ker := rfl
  rw [h, Subgroup.mem_bot] at hm
  have he : (-1 : K) = 1 := congrArg (fun x : G × Kˣ => (x.2 : K)) hm
  norm_num at he

variable {G} [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type v} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] (R : RealReductiveGroup A G)

def factorHecke : TestModel (G × Kˣ) :=
  archHecke (R.productUnits _ (star_positive K)) _ (factorCharacter G χ)

def factorSchwartz : TestModel (G × Kˣ) :=
  archSchwartzOf (R.productUnits _ (star_positive K)) _ (factorCharacter G χ)
    (MonoidHom.fst G Kˣ) R

theorem factorHecke_law (f : (factorHecke χ R).Tests) (z : Kˣ) (g : G) (x : Kˣ) :
    f (g, z * x) = (χ z : ℂ)⁻¹ * f (g, x) := by
  have h := (TestModel.mem f).1.2.1 ⟨(1, z), rfl⟩ (g, x)
  change f (1 * g, z * x) = _ at h
  rw [one_mul] at h
  exact h

theorem factorSchwartz_law (f : (factorSchwartz χ R).Tests) (z : Kˣ) (g : G) (x : Kˣ) :
    f (g, z * x) = (χ z : ℂ)⁻¹ * f (g, x) := by
  have h := (TestModel.mem f).1 ⟨(1, z), rfl⟩ (g, x)
  change f (1 * g, z * x) = _ at h
  rw [one_mul] at h
  exact h

theorem factor_dense_of (hχ : Continuous χ)
    (hc : ArchCompactDensityStatement.{max v u, max w u, v, w})
    (hk : ArchHeckeDensityStatement.{max v u, max w u}) :
    (factorHecke χ R).DenseInclusion (factorSchwartz χ R) := by
  have h : Continuous (factorCharacter G χ) := hχ.comp continuous_subtype_val.snd
  exact archHecke_dense_of (R.productUnits _ (star_positive K)) _ _ hc hk
    (factor_central G K) h (MonoidHom.fst G Kˣ)
    (Classical.choice R.nonempty_iwasawaCoordinates) continuous_fst isOpenMap_fst
    (fun g => ⟨(g, 1), rfl⟩) rfl

end CentralFactor

end Langlands.TraceFormula.Ordinary.ArchTorus
