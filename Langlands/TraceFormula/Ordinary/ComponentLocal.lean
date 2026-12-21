import Langlands.TraceFormula.Ordinary.ComponentModels
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Local test spaces on the rational points of reductive components -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.RationalTest

universe u

variable {F : Type u} [Field F] [CharZero F]
    {G : MultipleGroup F} (Z : CentralTorus G)

theorem component_affine (C : Component F) : IsAffine C.G.X.left := by
  have := C.reductive.isAffineHom
  exact isAffine_of_isAffineHom C.G.X.hom

theorem component_finiteType (C : Component F) : LocallyOfFiniteType C.G.X.hom := by
  have := C.reductive.smooth
  infer_instance

theorem torus_affine : IsAffine Z.Z.toGrp.X.left := by
  let i := Classical.choice G.nonempty
  have := component_affine (G.component i)
  have : IsClosedImmersion (Z.embed i).hom.hom.left := Z.closed i
  exact isAffine_of_isAffineHom (Z.embed i).hom.hom.left

attribute [local instance] component_affine component_finiteType torus_affine

variable [TopologicalSpace F]

@[instance_reducible] def componentTopology (C : Component F) : TopologicalSpace C.points :=
  rationalPointTopology F C.G.X

@[instance_reducible] def torusTopology : TopologicalSpace (rationalPoints Z.Z.toGrp) :=
  rationalPointTopology F Z.Z.toGrp.X

attribute [local instance] componentTopology torusTopology

theorem component_group [IsTopologicalRing F] (C : Component F) :
    IsTopologicalGroup C.points :=
  rationalPoint_isTopologicalGroup F C.G

theorem component_hausdorff [T2Space F] (C : Component F) : T2Space C.points :=
  rationalPoint_t2Space F C.G

theorem component_locallyCompact [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
    (C : Component F) : LocallyCompactSpace C.points :=
  rationalPoint_locallyCompactSpace F C.G

theorem component_disconnected [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (C : Component F) : TotallyDisconnectedSpace C.points :=
  rationalPoint_totallyDisconnectedSpace_of_localField F C.G.X

theorem torus_closedEmbedding [T2Space F] (i : G.Index) :
    IsClosedEmbedding (rationalPoints.map (Z.embed i)) := by
  have : IsClosedImmersion (Z.embed i).hom.hom.left := Z.closed i
  exact isClosedEmbedding_rationalPointMap F (Z.embed i).hom.hom

theorem center_closed [T2Space F] (i : G.Index) :
    IsClosed (center Z i : Set (G.component i).points) :=
  (torus_closedEmbedding Z i).isClosed_range

theorem continuous_centerEquiv_symm [T2Space F] (i : G.Index) :
    Continuous (centerEquiv Z i).symm := by
  apply (torus_closedEmbedding Z i).isEmbedding.continuous_iff.mpr
  have e : ⇑(rationalPoints.map (Z.embed i)) ∘ ⇑(centerEquiv Z i).symm = Subtype.val :=
    funext fun x => congrArg Subtype.val ((centerEquiv Z i).apply_symm_apply x)
  rw [e]
  exact continuous_subtype_val

variable (ζ : rationalPoints Z.Z.toGrp →* Circle) (hζ : Continuous ζ)

include hζ in
theorem continuous_character [T2Space F] (i : G.Index) : Continuous (character Z ζ i) :=
  hζ.comp (continuous_centerEquiv_symm Z i)

theorem smooth_circle {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    (ω : H →* Circle) (hω : Continuous ω) : IsLocallyConstant ω := by
  let : NonarchimedeanGroup H := {
    is_nonarchimedean := by
      intro U hU
      obtain ⟨K, _, hK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig H).mp
        Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
      exact ⟨K, hK⟩ }
  have hc : Continuous Circle.toUnits :=
    Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
  have h := Langlands.RankinSelberg.isLocallyConstant_of_continuous_complex_character
    (Circle.toUnits.comp ω) (hc.comp hω)
  rw [IsLocallyConstant.iff_exists_open] at h ⊢
  intro x
  obtain ⟨U, ho, hx, he⟩ := h x
  exact ⟨U, ho, hx, fun y hy => Subtype.ext (he y hy)⟩

section Finite

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

attribute [local instance] Langlands.BruhatTits.localField_t2Space
  component_group component_hausdorff component_locallyCompact component_disconnected center_closed

def smoothCharacter (i : G.Index) : Hecke.SmoothUnitaryCharacter (center Z i) where
  toMonoidHom := character Z ζ i
  locallyConstant := by
    let : LocallyCompactSpace (center Z i) := (center_closed Z i).locallyCompactSpace
    exact smooth_circle _ (continuous_character Z ζ hζ i)

def heckeFinite : TestModel G.points :=
  tests G fun i => finiteHecke (center Z i) (smoothCharacter Z ζ hζ i)

def heckeFiniteRestrict (f : (heckeFinite Z ζ hζ).Tests) (i : G.Index) :
    Hecke.CentralCharacterTest (center Z i) (smoothCharacter Z ζ hζ i) :=
  TestModel.componentsEquiv (fun j => finiteHecke (center Z j) (smoothCharacter Z ζ hζ j)) f i

theorem heckeFinite_regular (f : (heckeFinite Z ζ hζ).Tests) (i : G.Index) :
    IsLocallyConstant (fun x => f ⟨i, x⟩) ∧ CompactModulo (center Z i) (fun x => f ⟨i, x⟩) := by
  let g := heckeFiniteRestrict Z ζ hζ f i
  exact ⟨g.locallyConstant, _, g.isCompact_quotientSupport, fun x hx => ⟨x, hx, rfl⟩⟩

variable (W : ∀ i, FiniteWeights ((G.component i).points ⧸ center Z i))

def schwartzFinite : TestModel G.points :=
  tests G fun i => finiteSchwartz (center Z i) (smoothCharacter Z ζ hζ i) (W i)

theorem heckeFinite_law (f : (heckeFinite Z ζ hζ).Tests) (i : G.Index)
    (z : rationalPoints Z.Z.toGrp) (g : (G.component i).points) :
    f ⟨i, rationalPoints.map (Z.embed i) z * g⟩ = (ζ z : ℂ)⁻¹ * f ⟨i, g⟩ :=
  central_law Z ζ (fun j => finiteHecke (center Z j) (smoothCharacter Z ζ hζ j))
    (fun _ _ hf => hf.2.2) f i z g

theorem schwartzFinite_law (f : (schwartzFinite Z ζ hζ W).Tests) (i : G.Index)
    (z : rationalPoints Z.Z.toGrp) (g : (G.component i).points) :
    f ⟨i, rationalPoints.map (Z.embed i) z * g⟩ = (ζ z : ℂ)⁻¹ * f ⟨i, g⟩ :=
  central_law Z ζ (fun j => finiteSchwartz (center Z j) (smoothCharacter Z ζ hζ j) (W j))
    (fun _ _ hf => hf.1) f i z g

theorem heckeFinite_dense_of (h : FinitePlaceDensityStatement.{u}) :
    (heckeFinite Z ζ hζ).DenseInclusion (schwartzFinite Z ζ hζ W) :=
  TestModel.components_dense _ _ fun i =>
    (h (G.component i).points (center Z i) (center_le Z i) (smoothCharacter Z ζ hζ i) (W i)).2

include W in
theorem heckeFinite_level_of (h : FinitePlaceDensityStatement.{u})
    (f : (heckeFinite Z ζ hζ).Tests) (i : G.Index) (U : OpenSubgroup (G.component i).points) :
    ∃ K : HarishChandraSchwartz.CompactOpenSubgroup (G.component i).points, K.1 ≤ U ∧
      HarishChandraSchwartz.IsBiInvariant K.toSubgroup (fun x => f ⟨i, x⟩) :=
  (h (G.component i).points (center Z i) (center_le Z i) (smoothCharacter Z ζ hζ i)
    (W i)).1 (heckeFiniteRestrict Z ζ hζ f i) U

end Finite

end Langlands.TraceFormula.Ordinary.RationalTest
