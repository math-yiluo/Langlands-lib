import Langlands.TraceFormula.Ordinary.ComponentFiniteInclusion
import Langlands.TraceFormula.Ordinary.ComponentArchProduct
import Langlands.TraceFormula.Ordinary.FiniteProduct

/-! # Finite-place tests on pairs of rational components -/

noncomputable section

open Langlands.Stabilization.Geometric Langlands.GroupScheme Langlands.HarishChandraSchwartz
open scoped CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.RationalTest

universe u

attribute [local instance] Langlands.BruhatTits.localField_t2Space
  componentTopology torusTopology component_group component_hausdorff
  component_locallyCompact component_disconnected center_closed

variable {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {G : MultipleGroup F} (Z : CentralTorus G)
    (ζ : rationalPoints Z.Z.toGrp →* Circle) (hζ : Continuous ζ)
    (W : ∀ i, FiniteWeights ((G.component i).points ⧸ center Z i))

open private pair_law from Langlands.TraceFormula.Ordinary.ComponentArchProduct

private abbrev pairCharacter (i j : G.Index) :=
  smoothProdCharacter (smoothCharacter Z ζ hζ i) (smoothInvCharacter (smoothCharacter Z ζ hζ j))

private abbrev heckePairAt (p : G.Index × G.Index) :=
  finiteHecke ((center Z p.1).prod (center Z p.2)) (pairCharacter Z ζ hζ p.1 p.2)

private abbrev schwartzPairAt (p : G.Index × G.Index) :=
  finiteSchwartz ((center Z p.1).prod (center Z p.2)) (pairCharacter Z ζ hζ p.1 p.2)
    ((W p.1).prod (W p.2))

def heckeFinitePair : TestModel (G.points × G.points) :=
  TestModel.pairs (X := fun i => (G.component i).points) (heckePairAt Z ζ hζ)

def schwartzFinitePair : TestModel (G.points × G.points) :=
  TestModel.pairs (X := fun i => (G.component i).points) (schwartzPairAt Z ζ hζ W)

theorem heckeFinitePair_law (f : (heckeFinitePair Z ζ hζ).Tests)
    (i j : G.Index) (z w : rationalPoints Z.Z.toGrp)
    (x : (G.component i).points) (y : (G.component j).points) :
    f (⟨i, rationalPoints.map (Z.embed i) z * x⟩, ⟨j, rationalPoints.map (Z.embed j) w * y⟩) =
      ((ζ z : ℂ) * (ζ w : ℂ)⁻¹)⁻¹ * f (⟨i, x⟩, ⟨j, y⟩) :=
  pair_law Z ζ (heckePairAt Z ζ hζ) (fun _ _ hf => hf.2.2) f i j z w x y

theorem schwartzFinitePair_law (f : (schwartzFinitePair Z ζ hζ W).Tests)
    (i j : G.Index) (z w : rationalPoints Z.Z.toGrp)
    (x : (G.component i).points) (y : (G.component j).points) :
    f (⟨i, rationalPoints.map (Z.embed i) z * x⟩, ⟨j, rationalPoints.map (Z.embed j) w * y⟩) =
      ((ζ z : ℂ) * (ζ w : ℂ)⁻¹)⁻¹ * f (⟨i, x⟩, ⟨j, y⟩) :=
  pair_law Z ζ (schwartzPairAt Z ζ hζ W) (fun _ _ hf => hf.1) f i j z w x y

def heckeFinitePairRestrict (f : (heckeFinitePair Z ζ hζ).Tests) (i j : G.Index) :
    Hecke.CentralCharacterTest ((center Z i).prod (center Z j)) (pairCharacter Z ζ hζ i j) :=
  TestModel.pairsEquiv (X := fun k => (G.component k).points) (heckePairAt Z ζ hζ) f (i, j)

theorem heckeFinitePair_regular (f : (heckeFinitePair Z ζ hζ).Tests) (i j : G.Index) :
    let φ := fun p : (G.component i).points × (G.component j).points => f (⟨i, p.1⟩, ⟨j, p.2⟩)
    IsLocallyConstant φ ∧ CompactModulo ((center Z i).prod (center Z j)) φ := by
  let g := heckeFinitePairRestrict Z ζ hζ f i j
  exact ⟨g.locallyConstant, _, g.isCompact_quotientSupport, fun x hx => ⟨x, hx, rfl⟩⟩

theorem heckeFinitePair_level (f : (heckeFinitePair Z ζ hζ).Tests) (i j : G.Index)
    (U : OpenSubgroup ((G.component i).points × (G.component j).points)) :
    ∃ K : CompactOpenSubgroup ((G.component i).points × (G.component j).points), K.1 ≤ U ∧
      IsBiInvariant K.toSubgroup (fun p => f (⟨i, p.1⟩, ⟨j, p.2⟩)) :=
  FinitePlaceInclusion.exists_isBiInvariant_le (prod_le_center (center_le Z i) (center_le Z j))
    (heckeFinitePairRestrict Z ζ hζ f i j) U

theorem heckeFinitePair_dense :
    (heckeFinitePair Z ζ hζ).DenseInclusion (schwartzFinitePair Z ζ hζ W) :=
  TestModel.pairs_dense (X := fun i => (G.component i).points)
    (heckePairAt Z ζ hζ) (schwartzPairAt Z ζ hζ W) fun p =>
      finiteProduct_dense (W p.1) (W p.2) (center_le Z p.1) (center_le Z p.2)

def heckeFiniteTensorConj (f g : (heckeFinite Z ζ hζ).Tests) : (heckeFinitePair Z ζ hζ).Tests :=
  (TestModel.pairsEquiv (X := fun k => (G.component k).points) (heckePairAt Z ζ hζ)).symm fun p =>
    heckeTensor (heckeFiniteRestrict Z ζ hζ f p.1) (heckeConj (heckeFiniteRestrict Z ζ hζ g p.2))

@[simp] theorem heckeFiniteTensorConj_apply (f g : (heckeFinite Z ζ hζ).Tests) (x y : G.points) :
    heckeFiniteTensorConj Z ζ hζ f g (x, y) = f x * conj (g y) := rfl

private abbrev splitFinite := TestModel.componentsEquiv
  (fun i => finiteSchwartz (center Z i) (smoothCharacter Z ζ hζ i) (W i))

def schwartzFiniteTensorConj (f g : (schwartzFinite Z ζ hζ W).Tests) :
    (schwartzFinitePair Z ζ hζ W).Tests :=
  (TestModel.pairsEquiv (X := fun k => (G.component k).points)
    (schwartzPairAt Z ζ hζ W)).symm fun p =>
      finiteTensorConj (W p.1) (W p.2) (splitFinite Z ζ hζ W f p.1) (splitFinite Z ζ hζ W g p.2)

@[simp] theorem schwartzFiniteTensorConj_apply (f g : (schwartzFinite Z ζ hζ W).Tests)
    (x y : G.points) :
    schwartzFiniteTensorConj Z ζ hζ W f g (x, y) = f x * conj (g y) := rfl

theorem toSchwartzFinite_tensorConj (f g : (heckeFinite Z ζ hζ).Tests)
    (j : (heckeFinitePair Z ζ hζ).Tests →L[ℂ] (schwartzFinitePair Z ζ hζ W).Tests)
    (hj : ∀ a x, j a x = a x) :
    schwartzFiniteTensorConj Z ζ hζ W (toSchwartzFinite Z ζ hζ W f) (toSchwartzFinite Z ζ hζ W g) =
      j (heckeFiniteTensorConj Z ζ hζ f g) := by
  refine TestModel.ext fun ⟨x, y⟩ => ?_
  rw [schwartzFiniteTensorConj_apply, toSchwartzFinite_apply, toSchwartzFinite_apply, hj,
    heckeFiniteTensorConj_apply]

end Langlands.TraceFormula.Ordinary.RationalTest
