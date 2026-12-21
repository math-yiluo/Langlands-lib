import Langlands.TraceFormula.Ordinary.ComponentLocal
import Langlands.TraceFormula.Ordinary.ArchQuotient

/-! # Archimedean components and comparison with continuous tests -/

noncomputable section

open Langlands.Stabilization.Geometric Langlands.GroupScheme Langlands.RealReductive
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v w

section Comparison

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] {Y : Subgroup H} [Y.Normal] [IsClosed (Y : Set H)]

/-- Compact support on the quotient agrees with a compact set of representatives
bounding the topological support modulo the subgroup. -/
theorem compactModulo_iff_hasCompactSupportModulo (f : H → ℂ) :
    CompactModulo Y f ↔ HasCompactSupportModulo Y f := by
  constructor
  · rintro ⟨S, hS, hf⟩
    obtain ⟨C, hC, hSC⟩ := CentralCharacterTestSupport.exists_isCompact_image_superset hS
    refine ⟨C, hC, closure_minimal (fun x hx => ?_)
      ((show IsClosed (Y : Set H) from inferInstance).mul_right_of_isCompact hC)⟩
    exact CentralCharacterTestSupport.mem_mul_of_mk_mem_image (hSC (hf x hx))
  · rintro ⟨C, hC, hf⟩
    refine ⟨_, hC.image (QuotientGroup.continuous_mk (N := Y)), fun x hx => ?_⟩
    obtain ⟨z, hz, y, hy, rfl⟩ := hf (subset_closure hx)
    refine ⟨y, hy, ?_⟩
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr hz, one_mul]

theorem archHecke_le_continuous {A : Type v} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] (R : RealReductiveGroup A H)
    (χ : Y →* Circle) : (archHecke R Y χ).carrier ≤ continuousTestSubmodule Y χ := by
  let := R.expChartedSpace
  intro f hf
  exact ⟨(Arch.mem_smooth R |>.mp hf.1.1).continuous, hf.1.2.1,
    (compactModulo_iff_hasCompactSupportModulo f).mp hf.1.2.2⟩

theorem finiteHecke_le_continuous (χ : Hecke.SmoothUnitaryCharacter Y) :
    (finiteHecke Y χ).carrier ≤ continuousTestSubmodule Y χ.toMonoidHom := by
  intro f hf
  exact ⟨hf.1.continuous, hf.2.2, (compactModulo_iff_hasCompactSupportModulo f).mp
    ⟨_, hf.2.1, fun x hx => ⟨x, hx, rfl⟩⟩⟩

end Comparison

namespace RationalTest

attribute [local instance] componentTopology torusTopology component_group component_hausdorff
  component_locallyCompact center_closed

variable {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
    {G : MultipleGroup F} (Z : CentralTorus G) (ζ : rationalPoints Z.Z.toGrp →* Circle)

/-- The continuous test submodule on the same tagged union. -/
def continuousFamily : Submodule ℂ (G.points → ℂ) :=
  componentSubmodule fun i => continuousTestSubmodule (center Z i) (character Z ζ i)

theorem continuousFamily_regular {f : G.points → ℂ} (hf : f ∈ continuousFamily Z ζ) :
    Continuous f ∧ ∃ C : Set G.points, IsCompact C ∧ ∀ i,
      tsupport (fun x => f ⟨i, x⟩) ⊆ (center Z i : Set (G.component i).points) *
        (Sigma.mk i ⁻¹' C) := by
  have := G.finite
  have h := mem_componentSubmodule_continuousTestSubmodule.mp hf
  exact ⟨h.1, exists_isCompact_componentSupport h.2.2⟩

theorem heckeFinite_le_continuousFamily [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (hζ : Continuous ζ) : (heckeFinite Z ζ hζ).carrier ≤ continuousFamily Z ζ := by
  let : T2Space F := Langlands.BruhatTits.localField_t2Space F
  intro f hf
  exact mem_componentSubmodule.mpr fun i =>
    finiteHecke_le_continuous (smoothCharacter Z ζ hζ i) (mem_componentSubmodule.mp hf i)

variable [IsTopologicalRing F]
  {A : G.Index → Type v} [∀ i, Ring (A i)] [∀ i, Algebra ℝ (A i)]
  [∀ i, FiniteDimensional ℝ (A i)] [∀ i, TopologicalSpace (A i)]
  [∀ i, IsModuleTopology ℝ (A i)]
  (R : ∀ i, RealReductiveGroup (A i) (G.component i).points)

def heckeArch : TestModel G.points :=
  tests G fun i => archHecke (R i) (center Z i) (character Z ζ i)

theorem heckeArch_regular (f : (heckeArch Z ζ R).Tests) (i : G.Index) :
    (fun x => f ⟨i, x⟩) ∈ Arch.smooth (R i) ∧
    CompactModulo (center Z i) (fun x => f ⟨i, x⟩) ∧
    ∃ W : Submodule ℂ ((G.component i).points → ℂ), W.FG ∧
      ∀ p : (R i).maximalCompact × (R i).maximalCompact,
        (fun x => f ⟨i, p.1.val * x * p.2.val⟩) ∈ W := by
  have h := (mem_archHecke_iff (R i) (center Z i) (character Z ζ i) _).mp
    (mem_componentSubmodule.mp (TestModel.mem f) i)
  exact ⟨h.1.1, h.1.2.2, h.2⟩

theorem heckeArch_law (f : (heckeArch Z ζ R).Tests) (i : G.Index)
    (z : rationalPoints Z.Z.toGrp) (g : (G.component i).points) :
    f ⟨i, rationalPoints.map (Z.embed i) z * g⟩ = (ζ z : ℂ)⁻¹ * f ⟨i, g⟩ :=
  central_law Z ζ (fun j => archHecke (R j) (center Z j) (character Z ζ j))
    (fun _ _ hf => hf.1.2.1) f i z g

theorem heckeArch_le_continuousFamily [T2Space F] [LocallyCompactSpace F] :
    (heckeArch Z ζ R).carrier ≤ continuousFamily Z ζ := by
  intro f hf
  exact mem_componentSubmodule.mpr fun i =>
    archHecke_le_continuous (R i) (character Z ζ i) (mem_componentSubmodule.mp hf i)

variable {B : G.Index → Type w} [∀ i, Ring (B i)] [∀ i, Algebra ℝ (B i)]
  [∀ i, FiniteDimensional ℝ (B i)] [∀ i, TopologicalSpace (B i)]
  [∀ i, IsModuleTopology ℝ (B i)]
  (T : ∀ i, RealReductiveGroup (B i) ((G.component i).points ⧸ center Z i))

def schwartzArch : TestModel G.points :=
  tests G fun i => archQuotientSchwartz (R i) (center Z i) (character Z ζ i) (T i)

theorem schwartzArch_law (f : (schwartzArch Z ζ R T).Tests) (i : G.Index)
    (z : rationalPoints Z.Z.toGrp) (g : (G.component i).points) :
    f ⟨i, rationalPoints.map (Z.embed i) z * g⟩ = (ζ z : ℂ)⁻¹ * f ⟨i, g⟩ :=
  central_law Z ζ (fun j => archQuotientSchwartz (R j) (center Z j) (character Z ζ j) (T j))
    (fun _ _ hf => hf.1) f i z g

theorem heckeArch_dense_of [T2Space F] (hζ : Continuous ζ)
    (hc : ArchCompactDensityStatement.{v,u,w,u}) (hk : ArchHeckeDensityStatement.{v,u}) :
    (heckeArch Z ζ R).DenseInclusion (schwartzArch Z ζ R T) :=
  TestModel.components_dense _ _ fun i =>
    archQuotient_dense_of (R i) (center Z i) (character Z ζ i) (T i)
      hc hk (center_le Z i) (continuous_character Z ζ hζ i)

end RationalTest

end Langlands.TraceFormula.Ordinary
