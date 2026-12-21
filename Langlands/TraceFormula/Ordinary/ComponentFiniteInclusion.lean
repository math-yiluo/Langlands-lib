import Langlands.TraceFormula.Ordinary.ComponentLocal
import Langlands.TraceFormula.Ordinary.FinitePlaceInclusion

/-! # Continuous dense inclusion on rational components at finite places -/

noncomputable section

open Function
open Langlands.Stabilization.Geometric Langlands.GroupScheme

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v

namespace TestModel

variable {ι : Type v} {X : ι → Type u} (D C : ∀ i, TestModel (X i))
    (L : ∀ i, (D i).Tests →L[ℂ] (C i).Tests)

/-- Apply a specified continuous linear map on each component. -/
def componentsMap : (components D).Tests →L[ℂ] (components C).Tests :=
  (componentsEquiv C).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i => (L i).comp (ContinuousLinearMap.proj i)).comp
      (componentsEquiv D).toContinuousLinearMap)

@[simp] theorem componentsMap_apply (f : (components D).Tests) (i : ι) (x : X i) :
    componentsMap D C L f ⟨i, x⟩ = L i (componentsEquiv D f i) x := rfl

theorem componentsMap_denseRange (h : ∀ i, DenseRange (L i)) :
    DenseRange (componentsMap D C L) := by
  let j : (∀ i, (D i).Tests) →L[ℂ] (∀ i, (C i).Tests) :=
    ContinuousLinearMap.pi fun i => (L i).comp (ContinuousLinearMap.proj i)
  have hj : DenseRange j := DenseRange.piMap (f := fun i => ⇑(L i)) h
  exact (componentsEquiv C).symm.surjective.denseRange.comp
    (hj.comp (componentsEquiv D).surjective.denseRange j.continuous)
    (componentsEquiv C).symm.continuous

end TestModel

namespace RationalTest

open CategoryTheory
open scoped CategoryTheory.MonObj
open FinitePlaceInclusion

attribute [local instance] Langlands.BruhatTits.localField_t2Space
  componentTopology torusTopology component_group component_hausdorff
  component_locallyCompact component_disconnected center_closed

variable {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {G : MultipleGroup F} (Z : CentralTorus G)
    (ζ : rationalPoints Z.Z.toGrp →* Circle) (hζ : Continuous ζ)
    (W : ∀ i, FiniteWeights ((G.component i).points ⧸ center Z i))

/-- Regard a Hecke test on the tagged union as a Schwartz test on that same union. -/
def toSchwartzFinite :
    (heckeFinite Z ζ hζ).Tests →L[ℂ] (schwartzFinite Z ζ hζ W).Tests :=
  TestModel.componentsMap (fun i => finiteHecke (center Z i) (smoothCharacter Z ζ hζ i))
    (fun i => finiteSchwartz (center Z i) (smoothCharacter Z ζ hζ i) (W i))
    (fun i => toFiniteSchwartz (W i) (center_le Z i))

@[simp] theorem toSchwartzFinite_apply (f : (heckeFinite Z ζ hζ).Tests) (x : G.points) :
    toSchwartzFinite Z ζ hζ W f x = f x := by
  cases x
  rfl

theorem injective_toSchwartzFinite : Injective (toSchwartzFinite Z ζ hζ W) := by
  intro f g h
  exact TestModel.ext fun x => by simpa using DFunLike.congr_fun h x

theorem denseRange_toSchwartzFinite : DenseRange (toSchwartzFinite Z ζ hζ W) :=
  TestModel.componentsMap_denseRange _ _ _ fun i =>
    denseRange_toFiniteSchwartz (W i) (center_le Z i)

theorem heckeFinite_dense :
    (heckeFinite Z ζ hζ).DenseInclusion (schwartzFinite Z ζ hζ W) :=
  ⟨toSchwartzFinite Z ζ hζ W, toSchwartzFinite_apply Z ζ hζ W,
    injective_toSchwartzFinite Z ζ hζ W, denseRange_toSchwartzFinite Z ζ hζ W⟩

theorem heckeFinite_level (f : (heckeFinite Z ζ hζ).Tests) (i : G.Index)
    (U : OpenSubgroup (G.component i).points) :
    ∃ K : HarishChandraSchwartz.CompactOpenSubgroup (G.component i).points, K.1 ≤ U ∧
      HarishChandraSchwartz.IsBiInvariant K.toSubgroup (fun x => f ⟨i, x⟩) :=
  exists_isBiInvariant_le (center_le Z i) (heckeFiniteRestrict Z ζ hζ f i) U

end RationalTest

end Langlands.TraceFormula.Ordinary
