import Langlands.TraceFormula.Ordinary.ComponentArch
import Langlands.TraceFormula.Ordinary.ArchProductHecke

/-! # Two archimedean copies of a multiple group -/

noncomputable section

open Function TopologicalSpace Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.RealReductive
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v w

namespace TestModel

variable {ι : Type v} {X : ι → Type u} (D : ∀ p : ι × ι, TestModel (X p.1 × X p.2))

/-- Test functions on a pair of tagged points, with independent tags. -/
def pairFunctions : Submodule ℂ (((Σ i, X i) × (Σ i, X i)) → ℂ) where
  carrier := {f | ∀ p : ι × ι, (fun x : X p.1 × X p.2 => f (⟨p.1, x.1⟩, ⟨p.2, x.2⟩)) ∈ (D p).carrier}
  zero_mem' _ := zero_mem _
  add_mem' hf hg p := add_mem (hf p) (hg p)
  smul_mem' a _ hf p := Submodule.smul_mem _ a (hf p)

def restrictPairs : pairFunctions D ≃ₗ[ℂ] (∀ p, (D p).Tests) where
  toFun f p := (D p).test _ (f.property p)
  invFun f := ⟨fun x => f (x.1.1, x.2.1) (x.1.2, x.2.2), fun p => mem (f p)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Use the product topology over all pairs of components. -/
def pairs : TestModel ((Σ i, X i) × (Σ i, X i)) where
  carrier := pairFunctions D
  finalTopology := induced (restrictPairs D) inferInstance

theorem pairs_topology : (pairs D).topology = (pairs D).finalTopology := by
  refine le_antisymm (sInf_le ⟨le_rfl, ?_, ?_, ?_⟩) (pairs D).final_le
  · exact isTopologicalAddGroup_induced (restrictPairs D)
  · exact continuousSMul_induced (restrictPairs D)
  · exact LocallyConvexSpace.induced ((restrictPairs D).toLinearMap.restrictScalars ℝ)

def pairsEquiv : (pairs D).Tests ≃L[ℂ] (∀ p, (D p).Tests) where
  toLinearEquiv := restrictPairs D
  continuous_toFun := by
    rw [continuous_iff_le_induced, pairs_topology]
    exact le_rfl
  continuous_invFun := by
    rw [continuous_iff_le_induced, pairs_topology]
    change _ ≤ induced (restrictPairs D).symm (induced (restrictPairs D) _)
    have h : ⇑(restrictPairs D) ∘ ⇑(restrictPairs D).symm = id :=
      funext fun x => (restrictPairs D).apply_symm_apply x
    rw [induced_compose, h, induced_id]

@[simp] theorem pairsEquiv_apply (f : (pairs D).Tests) (p : ι × ι) (x : X p.1 × X p.2) :
    pairsEquiv D f p x = f (⟨p.1, x.1⟩, ⟨p.2, x.2⟩) := rfl

@[simp] theorem pairsEquiv_symm_apply (f : ∀ p, (D p).Tests) (x : (Σ i, X i) × (Σ i, X i)) :
    (pairsEquiv D).symm f x = f (x.1.1, x.2.1) (x.1.2, x.2.2) := rfl

theorem pairs_dense (C : ∀ p : ι × ι, TestModel (X p.1 × X p.2))
    (h : ∀ p, (D p).DenseInclusion (C p)) : (pairs D).DenseInclusion (pairs C) := by
  unfold DenseInclusion at h
  choose L e hinj hd using h
  let j : (∀ p, (D p).Tests) →L[ℂ] (∀ p, (C p).Tests) :=
    ContinuousLinearMap.pi fun p => (L p).comp (ContinuousLinearMap.proj p)
  have hj : Injective j := fun _ _ h => funext fun p => hinj p (congrFun h p)
  have hD : DenseRange j := DenseRange.piMap (f := fun p => ⇑(L p)) hd
  refine ⟨(pairsEquiv C).symm.toContinuousLinearMap.comp
    (j.comp (pairsEquiv D).toContinuousLinearMap), ?_,
    (pairsEquiv C).symm.injective.comp (hj.comp (pairsEquiv D).injective), ?_⟩
  · rintro f ⟨⟨i, x⟩, ⟨k, y⟩⟩
    exact e (i, k) (pairsEquiv D f (i, k)) (x, y)
  · exact (pairsEquiv C).symm.surjective.denseRange.comp
      (hD.comp (pairsEquiv D).surjective.denseRange j.continuous)
      (pairsEquiv C).symm.continuous

end TestModel

namespace RationalTest

open scoped CategoryTheory.MonObj

attribute [local instance] componentTopology torusTopology component_group component_hausdorff
  component_locallyCompact center_closed

variable {F : Type u} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
    {G : MultipleGroup F} (Z : CentralTorus G) (ζ : rationalPoints Z.Z.toGrp →* Circle)
    {A : G.Index → Type v} [∀ i, Ring (A i)] [∀ i, Algebra ℝ (A i)]
    [∀ i, FiniteDimensional ℝ (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsModuleTopology ℝ (A i)]
    (R : ∀ i, RealReductiveGroup (A i) (G.component i).points)

private abbrev Family (G : MultipleGroup F) := ∀ p : G.Index × G.Index,
  TestModel ((G.component p.1).points × (G.component p.2).points)

omit [TopologicalSpace F] [IsTopologicalRing F] in
private theorem pair_law (D : Family G) (he : ∀ p, (D p).carrier ≤
    equivariantSpace ((center Z p.1).prod (center Z p.2))
      (prodCharacter (character Z ζ p.1) (character Z ζ p.2)⁻¹))
    (f : (TestModel.pairs (X := fun i => (G.component i).points) D).Tests)
    (i j : G.Index) (z w : rationalPoints Z.Z.toGrp)
    (x : (G.component i).points) (y : (G.component j).points) :
    f (⟨i, rationalPoints.map (Z.embed i) z * x⟩, ⟨j, rationalPoints.map (Z.embed j) w * y⟩) =
      ((ζ z : ℂ) * (ζ w : ℂ)⁻¹)⁻¹ * f (⟨i, x⟩, ⟨j, y⟩) := by
  let a := centerEquiv Z i z
  let b := centerEquiv Z j w
  have h := he (i, j) (TestModel.mem (TestModel.pairsEquiv
    (X := fun k => (G.component k).points) D f (i, j))) ⟨(a.val, b.val), a.property, b.property⟩ (x, y)
  change _ = ((character Z ζ i (centerEquiv Z i z) : ℂ) *
    (character Z ζ j (centerEquiv Z j w) : ℂ)⁻¹)⁻¹ * _ at h
  rw [character_apply, character_apply] at h
  exact h

private abbrev heckePair : Family G := fun p => archHeckeProduct (R p.1) (R p.2)
  (center Z p.1) (character Z ζ p.1) (center Z p.2) (character Z ζ p.2)⁻¹

/-- Product Hecke tests with central character `ζ × ζ⁻¹`. -/
def heckeArchPair : TestModel (G.points × G.points) :=
  TestModel.pairs (X := fun i => (G.component i).points) (heckePair Z ζ R)

theorem heckeArchPair_law (f : (heckeArchPair Z ζ R).Tests)
    (i j : G.Index) (z w : rationalPoints Z.Z.toGrp)
    (x : (G.component i).points) (y : (G.component j).points) :
    f (⟨i, rationalPoints.map (Z.embed i) z * x⟩, ⟨j, rationalPoints.map (Z.embed j) w * y⟩) =
      ((ζ z : ℂ) * (ζ w : ℂ)⁻¹)⁻¹ * f (⟨i, x⟩, ⟨j, y⟩) :=
  pair_law Z ζ (heckePair Z ζ R) (fun _ _ hf => hf.2.1) f i j z w x y

def heckeArchTensorConj (f g : (heckeArch Z ζ R).Tests) : (heckeArchPair Z ζ R).Tests :=
  (TestModel.pairsEquiv (X := fun i => (G.component i).points) (heckePair Z ζ R)).symm fun p =>
    archHeckeTensor (R p.1) (R p.2) (center Z p.1) (character Z ζ p.1)
      (center Z p.2) (character Z ζ p.2)⁻¹
      (TestModel.test _ _ (mem_componentSubmodule.mp (TestModel.mem f) p.1))
      (TestModel.test _ _ (conjugate_mem_archHecke (R p.2) (center Z p.2) (character Z ζ p.2)
        (mem_componentSubmodule.mp (TestModel.mem g) p.2)))

@[simp] theorem heckeArchTensorConj_apply (f g : (heckeArch Z ζ R).Tests) (x y : G.points) :
    heckeArchTensorConj Z ζ R f g (x, y) = f x * conj (g y) := rfl

variable {B : G.Index → Type w} [∀ i, Ring (B i)] [∀ i, Algebra ℝ (B i)]
  [∀ i, FiniteDimensional ℝ (B i)] [∀ i, TopologicalSpace (B i)]
  [∀ i, IsModuleTopology ℝ (B i)]
  (T : ∀ i, RealReductiveGroup (B i) ((G.component i).points ⧸ center Z i))

local notation "π₀" => fun i => QuotientGroup.mk' (center Z i)
local notation "d₀" => fun i => Classical.choice (RealReductiveGroup.nonempty_iwasawaCoordinates (T i))

private abbrev schwartzPair : Family G := fun p => archSchwartzProduct (R p.1) (R p.2)
  (center Z p.1) (character Z ζ p.1) (center Z p.2) (character Z ζ p.2)⁻¹
  (π₀ p.1) (d₀ p.1) (π₀ p.2) (d₀ p.2)

/-- Full product Schwartz tests with central character `ζ × ζ⁻¹` on all pairs of components. -/
def schwartzArchPair : TestModel (G.points × G.points) :=
  TestModel.pairs (X := fun i => (G.component i).points) (schwartzPair Z ζ R T)

theorem schwartzArchPair_law (f : (schwartzArchPair Z ζ R T).Tests)
    (i j : G.Index) (z w : rationalPoints Z.Z.toGrp)
    (x : (G.component i).points) (y : (G.component j).points) :
    f (⟨i, rationalPoints.map (Z.embed i) z * x⟩, ⟨j, rationalPoints.map (Z.embed j) w * y⟩) =
      ((ζ z : ℂ) * (ζ w : ℂ)⁻¹)⁻¹ * f (⟨i, x⟩, ⟨j, y⟩) :=
  pair_law Z ζ (schwartzPair Z ζ R T) (fun _ _ hf => hf.1) f i j z w x y

private abbrev splitTests := TestModel.componentsEquiv
  (fun i => archQuotientSchwartz (R i) (center Z i) (character Z ζ i) (T i))

def schwartzArchTensorConj (f g : (schwartzArch Z ζ R T).Tests) : (schwartzArchPair Z ζ R T).Tests :=
  (TestModel.pairsEquiv (X := fun i => (G.component i).points) (schwartzPair Z ζ R T)).symm fun p =>
    archSchwartzTensor (R p.1) (R p.2) (center Z p.1) (character Z ζ p.1)
      (center Z p.2) (character Z ζ p.2)⁻¹ (π₀ p.1) (d₀ p.1) (π₀ p.2) (d₀ p.2)
      (splitTests Z ζ R T f p.1)
      (archSchwartzConj (R p.2) (center Z p.2) (character Z ζ p.2) (π₀ p.2) (d₀ p.2)
        (splitTests Z ζ R T g p.2))

@[simp] theorem schwartzArchTensorConj_apply (f g : (schwartzArch Z ζ R T).Tests) (x y : G.points) :
    schwartzArchTensorConj Z ζ R T f g (x, y) = f x * conj (g y) := rfl

theorem continuous_schwartzArchTensorConj :
    Continuous fun x : (schwartzArch Z ζ R T).Tests × (schwartzArch Z ζ R T).Tests =>
      schwartzArchTensorConj Z ζ R T x.1 x.2 := by
  refine (TestModel.pairsEquiv (X := fun i => (G.component i).points)
    (schwartzPair Z ζ R T)).symm.continuous.comp (continuous_pi fun p => ?_)
  have h := (splitTests Z ζ R T).continuous
  exact (continuous_archSchwartzTensor (R p.1) (R p.2) (center Z p.1) (character Z ζ p.1)
    (center Z p.2) (character Z ζ p.2)⁻¹ (π₀ p.1) (d₀ p.1) (π₀ p.2) (d₀ p.2)).comp
    (((continuous_apply p.1).comp (h.comp continuous_fst)).prodMk
      ((continuous_archSchwartzConj (R p.2) (center Z p.2) (character Z ζ p.2)
        (π₀ p.2) (d₀ p.2)).comp ((continuous_apply p.2).comp (h.comp continuous_snd))))

theorem heckeArchPair_dense_of [T2Space F] (hζ : Continuous ζ)
    (hd : ArchProductDensityStatement.{v,u,w,u}) :
    (heckeArchPair Z ζ R).DenseInclusion (schwartzArchPair Z ζ R T) :=
  TestModel.pairs_dense (X := fun i => (G.component i).points) (heckePair Z ζ R)
    (schwartzPair Z ζ R T) fun p =>
      hd (R p.1) (center Z p.1) (character Z ζ p.1) (center_le Z p.1)
        (continuous_character Z ζ hζ p.1) (π₀ p.1) (d₀ p.1)
        QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe
        (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)
        (R p.2) (center Z p.2) (character Z ζ p.2)⁻¹ (center_le Z p.2)
        (continuous_character Z ζ hζ p.2).inv (π₀ p.2) (d₀ p.2)
        QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe
        (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)

end RationalTest

end Langlands.TraceFormula.Ordinary
