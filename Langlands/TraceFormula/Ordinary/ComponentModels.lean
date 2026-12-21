import Langlands.TraceFormula.Ordinary.Products
import Langlands.TraceFormula.Ordinary.FinitePlace
import Langlands.Stabilization.Geometric.MultipleHom
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Test models on a disjoint union of rational point groups -/

noncomputable section

open Function TopologicalSpace

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v

namespace TestModel

variable {ι : Type v} {X : ι → Type u} (D : ∀ i, TestModel (X i))

/-- Restrict to each summand, retaining its test type. -/
def restrictComponents : componentSubmodule (fun i => (D i).carrier) ≃ₗ[ℂ] (∀ i, (D i).Tests) :=
  componentEquiv _

/-- On a finite disjoint union take the product of the component topologies. -/
def components : TestModel (Σ i, X i) where
  carrier := componentSubmodule fun i => (D i).carrier
  finalTopology := induced (restrictComponents D) inferInstance

theorem components_topology :
    (components D).topology = (components D).finalTopology := by
  refine le_antisymm (sInf_le ⟨le_rfl, ?_, ?_, ?_⟩) (components D).final_le
  · exact isTopologicalAddGroup_induced (restrictComponents D)
  · exact continuousSMul_induced (restrictComponents D)
  · exact LocallyConvexSpace.induced ((restrictComponents D).toLinearMap.restrictScalars ℝ)

/-- The topological linear equivalence realizes the component restrictions. -/
def componentsEquiv : (components D).Tests ≃L[ℂ] (∀ i, (D i).Tests) where
  toLinearEquiv := restrictComponents D
  continuous_toFun := by
    rw [continuous_iff_le_induced, components_topology]
    exact le_rfl
  continuous_invFun := by
    rw [continuous_iff_le_induced, components_topology]
    change _ ≤ induced (restrictComponents D).symm (induced (restrictComponents D) _)
    have h : ⇑(restrictComponents D) ∘ ⇑(restrictComponents D).symm = id :=
      funext fun x => (restrictComponents D).apply_symm_apply x
    rw [induced_compose, h, induced_id]

@[simp] theorem componentsEquiv_apply (f : (components D).Tests) (i : ι) (x : X i) :
    componentsEquiv D f i x = f ⟨i, x⟩ := rfl

@[simp] theorem componentsEquiv_symm_apply (f : ∀ i, (D i).Tests) (i : ι) (x : X i) :
    (componentsEquiv D).symm f ⟨i, x⟩ = f i x := rfl

theorem components_dense (C : ∀ i, TestModel (X i))
    (h : ∀ i, (D i).DenseInclusion (C i)) :
    (components D).DenseInclusion (components C) := by
  unfold DenseInclusion at h
  choose L e hinj hd using h
  let j : (∀ i, (D i).Tests) →L[ℂ] (∀ i, (C i).Tests) :=
    ContinuousLinearMap.pi fun i => (L i).comp (ContinuousLinearMap.proj i)
  have hj : Injective j := fun _ _ h => funext fun i => hinj i (congrFun h i)
  have hD : DenseRange j := DenseRange.piMap (f := fun i => ⇑(L i)) hd
  refine ⟨(componentsEquiv C).symm.toContinuousLinearMap.comp
    (j.comp (componentsEquiv D).toContinuousLinearMap), ?_,
    (componentsEquiv C).symm.injective.comp (hj.comp (componentsEquiv D).injective), ?_⟩
  · rintro f ⟨i, x⟩
    exact e i (componentsEquiv D f i) x
  · exact (componentsEquiv C).symm.surjective.denseRange.comp
      (hD.comp (componentsEquiv D).surjective.denseRange j.continuous)
      (componentsEquiv C).symm.continuous

end TestModel

open Langlands.Stabilization.Geometric Langlands.GroupScheme CategoryTheory
open scoped CategoryTheory.MonObj

namespace RationalTest

variable {F : Type u} [Field F] [CharZero F] {G : MultipleGroup F} (Z : CentralTorus G)

/-- Use the actual images of the common torus on the tagged rational components. -/
def center (i : G.Index) : Subgroup (G.component i).points :=
  (rationalPoints.map (Z.embed i)).range

theorem center_le (i : G.Index) : center Z i ≤ Subgroup.center (G.component i).points :=
  (Z.central i).range_le_center

instance (i : G.Index) : (center Z i).Normal := Subgroup.normal_of_le_center (center_le Z i)

def centerEquiv (i : G.Index) : rationalPoints Z.Z.toGrp ≃* center Z i :=
  MonoidHom.ofInjective (f := rationalPoints.map (Z.embed i)) (by
    have := (Z.closed i).mono_overHom
    exact fun _ _ h => (cancel_mono (Z.embed i).hom.hom).mp h)

variable (ζ : rationalPoints Z.Z.toGrp →* Circle)

def character (i : G.Index) : center Z i →* Circle := ζ.comp (centerEquiv Z i).symm.toMonoidHom

@[simp] theorem character_apply (i : G.Index) (z : rationalPoints Z.Z.toGrp) :
    character Z ζ i (centerEquiv Z i z) = ζ z :=
  congrArg ζ ((centerEquiv Z i).symm_apply_apply z)

def tests (G : MultipleGroup F) (D : ∀ i, TestModel (G.component i).points) :
    TestModel G.points := TestModel.components D

/-- On the tagged union the equivariance law uses a single character of the common torus. -/
theorem central_law (D : ∀ i, TestModel (G.component i).points)
    (he : ∀ i, (D i).carrier ≤ equivariantSpace (center Z i) (character Z ζ i))
    (f : (tests G D).Tests) (i : G.Index) (z : rationalPoints Z.Z.toGrp)
    (g : (G.component i).points) :
    f ⟨i, rationalPoints.map (Z.embed i) z * g⟩ = (ζ z : ℂ)⁻¹ * f ⟨i, g⟩ := by
  have h := he i (TestModel.mem (TestModel.componentsEquiv D f i)) (centerEquiv Z i z) g
  rw [character_apply] at h
  exact h

theorem kFamily_dense (K : KFamily F)
    (D C : ∀ i, TestModel (K.component i).points)
    (h : ∀ i, (D i).DenseInclusion (C i)) :
    (tests K.toMultipleGroup D).DenseInclusion (tests K.toMultipleGroup C) :=
  TestModel.components_dense _ _ h

end RationalTest

end Langlands.TraceFormula.Ordinary
