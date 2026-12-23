import Langlands.TraceFormula.Ordinary.ArchCompactDensityProof
import Langlands.TraceFormula.Ordinary.ArchHeckeDensityProof
import Langlands.TraceFormula.Ordinary.ArchUnits
import Langlands.TraceFormula.Ordinary.ArchSplitTopology
import Langlands.TraceFormula.Ordinary.ArchSplitSchwartz

/-! # Dense archimedean Hecke inclusions and restriction of distributions -/

noncomputable section

open Function Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v w t

namespace TestModel.DenseInclusion

variable {X : Type u} {D C : TestModel X} (h : D.DenseInclusion C)

/-- The unique continuous inclusion acting identically on functions. -/
def inclusion : D.Tests →L[ℂ] C.Tests := h.choose

@[simp] theorem inclusion_apply (f : D.Tests) (x : X) : h.inclusion f x = f x :=
  h.choose_spec.1 f x

theorem injective : Injective h.inclusion := h.choose_spec.2.1

theorem denseRange : DenseRange h.inclusion := h.choose_spec.2.2

theorem inclusion_eq (j : D.Tests →L[ℂ] C.Tests) (hj : ∀ f x, j f x = f x) :
    h.inclusion = j :=
  ContinuousLinearMap.ext fun f => TestModel.ext fun x => (h.inclusion_apply f x).trans (hj f x).symm

/-- Restriction of continuous distributions along the inclusion of test functions. -/
def restrictDistribution : (C.Tests →L[ℂ] ℂ) →ₗ[ℂ] (D.Tests →L[ℂ] ℂ) where
  toFun T := T.comp h.inclusion
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictDistribution_injective : Injective h.restrictDistribution := by
  intro S T e
  exact DFunLike.coe_injective (h.denseRange.equalizer S.continuous T.continuous
    (funext fun f => DFunLike.congr_fun e f))

end TestModel.DenseInclusion

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

section Quotient

variable (Z : Subgroup G) (ζ : Z →* Circle)
  {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B]
  {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (π : G →* Q) {S : RealReductiveGroup B Q} (d : S.IwasawaCoordinates)

theorem archHecke_dense (hz : Z ≤ Subgroup.center G) (hζ : Continuous ζ)
    (hp : Continuous π) (ho : IsOpenMap π) (hs : Surjective π) (he : π.ker = Z) :
    (archHecke R Z ζ).DenseInclusion (archSchwartz R Z ζ π d) :=
  archHecke_dense_of R Z ζ archCompactDensity archHeckeDensity hz hζ π d hp ho hs he

theorem denseRange_archHeckeToSchwartz (hz : Z ≤ Subgroup.center G) (hζ : Continuous ζ)
    (hp : Continuous π) (ho : IsOpenMap π) (hs : Surjective π) (he : π.ker = Z) :
    DenseRange (archHeckeToSchwartz R ζ d hz hp he) := by
  have h := archHecke_dense R Z ζ π d hz hζ hp ho hs he
  rw [← h.inclusion_eq _ (archHeckeToSchwartz_apply R ζ d hz hp he)]
  exact h.denseRange

theorem archQuotient_dense [Z.Normal] (T : RealReductiveGroup B (G ⧸ Z))
    (hz : Z ≤ Subgroup.center G) (hζ : Continuous ζ) :
    (archHecke R Z ζ).DenseInclusion (archQuotientSchwartz R Z ζ T) :=
  archQuotient_dense_of R Z ζ T archCompactDensity archHeckeDensity hz hζ

end Quotient

theorem archOrdinary_dense :
    (archHecke R ⊥ 1).DenseInclusion (archOrdinarySchwartz R) :=
  archOrdinary_dense_of R archCompactDensity archHeckeDensity

theorem ArchTorus.factor_dense {K : Type w} [RCLike K] (χ : Kˣ →* Circle) (hχ : Continuous χ) :
    (ArchTorus.factorHecke χ R).DenseInclusion (ArchTorus.factorSchwartz χ R) :=
  ArchTorus.factor_dense_of χ R hχ archCompactDensity archHeckeDensity

variable (hR : R.IsInnerType) (χ : R.splitComponent →* Circle) (hχ : Continuous χ)

include hχ in
theorem archSplit_dense :
    (archHecke R R.splitComponent χ).DenseInclusion (archSplitSchwartz R hR χ) :=
  archSplit_dense_of R hR χ archCompactDensity archHeckeDensity hχ

/-- The restriction equivalences identify the two dense inclusions. -/
theorem archSplit_inclusion_commutes (f : (archHecke R R.splitComponent χ).Tests) :
    Arch.Split.restrictSchwartz R hR χ
      (Classical.choice (R.zeroReductive hR).nonempty_iwasawaCoordinates) hχ
      ((archSplit_dense R hR χ hχ).inclusion f) =
    (archOrdinary_dense (R.zeroReductive hR)).inclusion (Arch.Split.heckeEquiv R hR χ hχ f) := by
  refine TestModel.ext fun m => ?_
  exact ((archSplit_dense R hR χ hχ).inclusion_apply f (m : G)).trans
    ((archOrdinary_dense (R.zeroReductive hR)).inclusion_apply
      (Arch.Split.heckeEquiv R hR χ hχ f) m).symm

end Langlands.TraceFormula.Ordinary
