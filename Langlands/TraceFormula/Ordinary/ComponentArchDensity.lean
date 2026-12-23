import Langlands.TraceFormula.Ordinary.ArchDensity
import Langlands.TraceFormula.Ordinary.ArchProductDensityProof
import Langlands.TraceFormula.Ordinary.ComponentArchProduct
import Langlands.TraceFormula.Ordinary.ComponentFiniteInclusion

/-! # Dense inclusions on archimedean components and their pairs -/

noncomputable section

open Function Langlands.Stabilization.Geometric Langlands.GroupScheme Langlands.RealReductive
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.RationalTest

universe u v w

attribute [local instance] componentTopology torusTopology component_group component_hausdorff
  component_locallyCompact center_closed

variable {F : Type u} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
    {G : MultipleGroup F} (Z : CentralTorus G) (ζ : rationalPoints Z.Z.toGrp →* Circle)
    {A : G.Index → Type v} [∀ i, Ring (A i)] [∀ i, Algebra ℝ (A i)]
    [∀ i, FiniteDimensional ℝ (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsModuleTopology ℝ (A i)]
    (R : ∀ i, RealReductiveGroup (A i) (G.component i).points)
    {B : G.Index → Type w} [∀ i, Ring (B i)] [∀ i, Algebra ℝ (B i)]
    [∀ i, FiniteDimensional ℝ (B i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, IsModuleTopology ℝ (B i)]
    (T : ∀ i, RealReductiveGroup (B i) ((G.component i).points ⧸ center Z i))

/-- Apply the explicit local inclusion to each component of a rational test. -/
def toSchwartzArch : (heckeArch Z ζ R).Tests →L[ℂ] (schwartzArch Z ζ R T).Tests :=
  TestModel.componentsMap (fun i => archHecke (R i) (center Z i) (character Z ζ i))
    (fun i => archQuotientSchwartz (R i) (center Z i) (character Z ζ i) (T i))
    (fun i => archHeckeToSchwartz (R i) (character Z ζ i)
      (Classical.choice (T i).nonempty_iwasawaCoordinates) (center_le Z i)
      QuotientGroup.continuous_mk (QuotientGroup.ker_mk' (center Z i)))

@[simp] theorem toSchwartzArch_apply (f : (heckeArch Z ζ R).Tests) (x : G.points) :
    toSchwartzArch Z ζ R T f x = f x := by
  cases x
  rfl

theorem injective_toSchwartzArch : Injective (toSchwartzArch Z ζ R T) := by
  intro f g h
  exact TestModel.ext fun x => by simpa using DFunLike.congr_fun h x

variable [T2Space F] (hζ : Continuous ζ)

include hζ in
theorem denseRange_toSchwartzArch : DenseRange (toSchwartzArch Z ζ R T) :=
  TestModel.componentsMap_denseRange _ _ _ fun i =>
    denseRange_archHeckeToSchwartz (R i) (center Z i) (character Z ζ i)
      (QuotientGroup.mk' (center Z i)) (Classical.choice (T i).nonempty_iwasawaCoordinates)
      (center_le Z i) (continuous_character Z ζ hζ i) QuotientGroup.continuous_mk
      QuotientGroup.isOpenMap_coe (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)

include hζ in
theorem heckeArch_dense :
    (heckeArch Z ζ R).DenseInclusion (schwartzArch Z ζ R T) :=
  ⟨toSchwartzArch Z ζ R T, toSchwartzArch_apply Z ζ R T, injective_toSchwartzArch Z ζ R T,
    denseRange_toSchwartzArch Z ζ R T hζ⟩

include hζ in
theorem heckeArchPair_dense :
    (heckeArchPair Z ζ R).DenseInclusion (schwartzArchPair Z ζ R T) :=
  heckeArchPair_dense_of Z ζ R T hζ archProductDensity

theorem toSchwartzArch_tensorConj (f g : (heckeArch Z ζ R).Tests) :
    schwartzArchTensorConj Z ζ R T (toSchwartzArch Z ζ R T f) (toSchwartzArch Z ζ R T g) =
      (heckeArchPair_dense Z ζ R T hζ).inclusion (heckeArchTensorConj Z ζ R f g) := by
  refine TestModel.ext fun ⟨x, y⟩ => ?_
  rw [schwartzArchTensorConj_apply, toSchwartzArch_apply, toSchwartzArch_apply,
    TestModel.DenseInclusion.inclusion_apply, heckeArchTensorConj_apply]

/-- Approximate a conjugate tensor by conjugate tensors in the full product topology. -/
theorem schwartzArchTensorConj_mem_closure (f g : (schwartzArch Z ζ R T).Tests) :
    schwartzArchTensorConj Z ζ R T f g ∈ closure
      (Set.range fun p : (heckeArch Z ζ R).Tests × (heckeArch Z ζ R).Tests =>
        (heckeArchPair_dense Z ζ R T hζ).inclusion (heckeArchTensorConj Z ζ R p.1 p.2)) := by
  have hd := denseRange_toSchwartzArch Z ζ R T hζ
  have e := mem_closure_image (continuous_schwartzArchTensorConj Z ζ R T).continuousAt
    ((hd.prodMap hd) (f, g))
  refine closure_mono ?_ e
  rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
  exact ⟨(a, b), (toSchwartzArch_tensorConj Z ζ R T hζ a b).symm⟩

/-- An identity of continuous distributions on Hecke conjugate tensors extends to all
Schwartz conjugate tensors. -/
theorem eq_on_schwartzArchTensorConj (S U : (schwartzArchPair Z ζ R T).Tests →L[ℂ] ℂ)
    (he : ∀ a b, (heckeArchPair_dense Z ζ R T hζ).restrictDistribution S
      (heckeArchTensorConj Z ζ R a b) =
      (heckeArchPair_dense Z ζ R T hζ).restrictDistribution U (heckeArchTensorConj Z ζ R a b))
    (f g : (schwartzArch Z ζ R T).Tests) :
    S (schwartzArchTensorConj Z ζ R T f g) = U (schwartzArchTensorConj Z ζ R T f g) := by
  refine closure_minimal ?_ (isClosed_eq S.continuous U.continuous)
    (schwartzArchTensorConj_mem_closure Z ζ R T hζ f g)
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact he a b

end Langlands.TraceFormula.Ordinary.RationalTest
