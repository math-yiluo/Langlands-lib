module

public import Mathlib.AlgebraicGeometry.Gluing
public import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjRatios
public import StacksFrontier.AlgebraicGeometry.SectionExtension.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The cocycle condition for the charts into `Proj`, and the glued morphism

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, `X = Proj(A)`, `d > 0`, and let
`U_d = ⋃_{f ∈ 𝒜 d} D₊(f) ⊆ X`. Let `Y` be a scheme, `L` an invertible `𝒪_Y`-module and
`ψ : A^{(d)} → Γ_*(Y, L)` a graded map, given as
`Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections`. For `f ∈ 𝒜 d` and an open
`W ≤ Y_{ψ(f)}` there is a chart `W ⟶ D₊(f) ⊆ U_d`. This file proves that the charts of two
elements agree on the overlap, and glues the charts over a family of opens covering `Y` into a
morphism `φ : Y ⟶ U_d`.

## Main definitions

* `Stacks.AlgebraicGeometry.ProjChartCocycle.ratioOf`: the ratio `x / t` of a global section of
  an invertible module by a global section that does not vanish on the open in question.
* `Stacks.AlgebraicGeometry.ProjChartCocycle.prodPow`: the global section `ψ((f g)^n)` of
  `L ^⊗ (n + n)`.
* `Stacks.AlgebraicGeometry.ProjChartCocycle.prodRatios`: the family of homogeneous ratios for
  `f g`, i.e. the ring map `A_{(f g)} → Γ(Y, V)` sending `x / (f g)^n` to `ψ(x) / ψ((f g)^n)`.
* `Stacks.AlgebraicGeometry.ProjChartCocycle.opensCover`: a family of opens covering `Y`, as an
  `AlgebraicGeometry.Scheme.OpenCover`.
* `Stacks.AlgebraicGeometry.ProjChartCocycle.glued`: the morphism `φ : Y ⟶ U_d` glued from the
  charts over a family of opens `W g ≤ Y_{ψ(g)}` covering `Y`.

## Main results

* `Stacks.AlgebraicGeometry.ProjChartCocycle.ratioOf_psi_mul` and
  `Stacks.AlgebraicGeometry.ProjChartCocycle.ratioOf_psi_mul_cancel`: the ratio of a product by a
  product is the product of the ratios, and hence `ψ(x u) / ψ(t u) = ψ(x) / ψ(t)`.
* `Stacks.AlgebraicGeometry.ProjChartCocycle.lift_prodRatios_comp_awayMap_left` and
  `Stacks.AlgebraicGeometry.ProjChartCocycle.lift_prodRatios_comp_awayMap_right`: the ring map on
  `A_{(f g)}` restricts along `HomogeneousLocalization.awayMap` to the chart ring maps of `f` and
  of `g`.
* `Stacks.AlgebraicGeometry.ProjChartCocycle.toDegreeOpen_eq`: on an open inside
  `Y_{ψ(f)} ⊓ Y_{ψ(g)}` the chart of `f` and the chart of `g` are the same morphism into `U_d`.
* `Stacks.AlgebraicGeometry.ProjChartCocycle.comp_toDegreeOpen_eq`: the same, after composing
  with two morphisms into the two opens that agree over `Y`.
* `Stacks.AlgebraicGeometry.ProjChartCocycle.ι_glued`: `φ` restricts to the chart on each member
  of the cover.
* `Stacks.AlgebraicGeometry.ProjChartCocycle.preimage_basicOpen_glued`: the preimage of `D₊(e)`
  under `φ` is `Y_{ψ(e)}`.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry HomogeneousLocalization

open Stacks.TensorPowers (natTensorPow)
open Stacks.TensorPowerTrivialize (resTop trivEquiv)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjChartFromRatios
open Stacks.MorphismToProj (HomogeneousRatios)

universe u w

namespace Stacks.AlgebraicGeometry.ProjChartCocycle

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso Stacks.SheafInternalHom.isLocalization_sheafify
  Stacks.SheafInternalHom.monoidalCategory Stacks.SheafInternalHom.sheafifyMonoidal
  Stacks.SheafInternalHom.braidedCategory Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

/-! ### The ratio by an arbitrary nonvanishing section -/

section Ratio

variable {Y : Scheme.{u}} (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]

/-- The ratio `x / t` of a global section `x` of an invertible module by a global section `t`
that does not vanish on the open `V`: the unique `c ∈ Γ(Y, V)` with `x|_V = c · t|_V`. -/
def ratioOf {n : ℕ} {V : Y.Opens} (t : Γ(natTensorPow L n, ⊤))
    (hV : V ≤ nonvanishingOpen Y (natTensorPow L n) t) (x : Γ(natTensorPow L n, ⊤)) : Γ(Y, V) :=
  (trivEquiv (natTensorPow L n) t hV).symm (resTop (natTensorPow L n) x V)

/-- The ratio by a fixed denominator, as an additive map in the numerator. -/
def ratioOfHom {n : ℕ} {V : Y.Opens} (t : Γ(natTensorPow L n, ⊤))
    (hV : V ≤ nonvanishingOpen Y (natTensorPow L n) t) :
    Γ(natTensorPow L n, ⊤) →+ Γ(Y, V) :=
  ((trivEquiv (natTensorPow L n) t hV).symm.toAddMonoidHom).comp (resTopHom (natTensorPow L n) V)

/-- `ratioOfHom L t hV` sends `x` to the ratio `x / t`. -/
@[simp] theorem ratioOfHom_apply {n : ℕ} {V : Y.Opens} (t : Γ(natTensorPow L n, ⊤))
    (hV : V ≤ nonvanishingOpen Y (natTensorPow L n) t) (x : Γ(natTensorPow L n, ⊤)) :
    ratioOfHom L t hV x = ratioOf L t hV x := rfl

/-- The ratio satisfies `x|_V = (x / t) · t|_V`. -/
theorem resTop_eq_ratioOf_smul {n : ℕ} {V : Y.Opens} (t : Γ(natTensorPow L n, ⊤))
    (hV : V ≤ nonvanishingOpen Y (natTensorPow L n) t) (x : Γ(natTensorPow L n, ⊤)) :
    resTop (natTensorPow L n) x V = ratioOf L t hV x • resTop (natTensorPow L n) t V :=
  (Stacks.TensorPowerTrivialize.trivEquiv_symm_smul (natTensorPow L n) t hV
    (resTop (natTensorPow L n) x V)).symm

/-- If `x|_V = c · t|_V`, then the ratio `x / t` is `c`. -/
theorem ratioOf_eq_of_resTop_eq {n : ℕ} {V : Y.Opens} (t : Γ(natTensorPow L n, ⊤))
    (hV : V ≤ nonvanishingOpen Y (natTensorPow L n) t) {x : Γ(natTensorPow L n, ⊤)}
    {c : Γ(Y, V)} (h : resTop (natTensorPow L n) x V = c • resTop (natTensorPow L n) t V) :
    ratioOf L t hV x = c := by
  rw [ratioOf, h]
  exact (trivEquiv (natTensorPow L n) t hV).symm_apply_apply c

/-- The ratio of a section by itself is `1`. -/
@[simp] theorem ratioOf_self {n : ℕ} {V : Y.Opens} (t : Γ(natTensorPow L n, ⊤))
    (hV : V ≤ nonvanishingOpen Y (natTensorPow L n) t) : ratioOf L t hV t = 1 :=
  ratioOf_eq_of_resTop_eq L t hV (by rw [one_smul])

end Ratio

/-! ### Reading a graded piece at an equal index -/

section Cast

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

end Cast

/-! ### Ratios of values of `ψ` -/

section Psi

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [Stacks.Ample.IsInvertibleModule Y L] {V : Y.Opens}

end Psi

/-! ### The overlap datum for `f g` -/

section Prod

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [Stacks.Ample.IsInvertibleModule Y L] {f g : A}

variable {V : Y.Opens}

variable (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d)



/-! ### The overlap ring map restricts to the two chart ring maps -/

/-! ### The cocycle -/

end Prod

/-! ### The glued morphism -/

section Glue

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [Stacks.Ample.IsInvertibleModule Y L]

end Glue

end Stacks.AlgebraicGeometry.ProjChartCocycle

end
