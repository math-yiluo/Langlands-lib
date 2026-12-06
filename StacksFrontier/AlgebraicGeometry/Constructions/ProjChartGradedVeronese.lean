module

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartGradedPullback
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleVeroneseRestrict

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Veronese restriction of a graded map `ψ : A → Γ_*(T, L)`, and the two morphisms it defines

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, `T` a scheme, `L` an invertible `𝒪_T`-module and
`ψ : A → Γ_*(T, L)` a graded map in the degreewise spelling
`Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections`. Two constructions attach a morphism
into `Proj 𝒜` to such a `ψ`:

* `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.glued`, the morphism
  `r_{L, ψ} : U(ψ) ⟶ Proj 𝒜`, built from the charts of *all* homogeneous elements of positive
  degree; and
* `Stacks.AlgebraicGeometry.ProjChartCocycle.glued`, built from the charts of the homogeneous
  elements of one fixed degree `d > 0` and requiring that the sections `ψ(A_d)` generate `L ^⊗ d`.

The second takes as input a graded map `A^{(d)} → Γ_*(T, L ^⊗ d)`, which is `ψ` restricted to the
Veronese subring. The two families of charts agree, and so do the two morphisms where both are
defined.

## Main definitions

* `Stacks.AlgebraicGeometry.ProjChartGradedVeronese.veroneseAt` — the Veronese restriction
  `ψ|_{A^{(d)}} : A^{(d)} → Γ_*(T, L ^⊗ d)` of a graded map, in the degreewise spelling
  `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections`. Its degree-`n` component is the
  degree-`nd` component of `ψ` read backwards through the comparison `(L ^⊗ d) ^⊗ n ≅ L ^⊗ (dn)`.
* `Stacks.AlgebraicGeometry.ProjChartGradedVeronese.gluedVeronese` — the morphism
  `Stacks.AlgebraicGeometry.ProjChartCocycle.glued` attached to that restriction, for a `ψ` whose
  degree-`d` values generate.

## Main results

* `Stacks.AlgebraicGeometry.ProjChartGradedVeronese.ratioOf_iso` — a ratio of two sections is
  unchanged by an isomorphism of the module they live on.
* `Stacks.AlgebraicGeometry.ProjChartGradedVeronese.nonvanishingOpen_veroneseAt_pow_one` — the
  nonvanishing open of the trivialising section of the restriction is `T_{ψ(f)}` itself.
* `Stacks.AlgebraicGeometry.ProjChartGradedVeronese.lift_veroneseAt_eq` — the two
  dehomogenisation ring maps `A_{(f)} ⟶ Γ(T_{ψ(f)}, 𝒪_T)` agree.
* `Stacks.AlgebraicGeometry.ProjChartGradedVeronese.chartToProj_veroneseAt` — the two charts
  `T_{ψ(f)} ⟶ Proj 𝒜` agree.
* `Stacks.AlgebraicGeometry.ProjChartGradedVeronese.homOfLE_glued_eq_gluedVeronese` — the
  morphism `r_{L, ψ}` and the morphism attached to `ψ|_{A^{(d)}}` agree, as morphisms out of the
  union of the degree-`d` nonvanishing opens.

## References

* [Stacks Project, Tag 01NK](https://stacks.math.columbia.edu/tag/01NK)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01NB](https://stacks.math.columbia.edu/tag/01NB)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry HomogeneousLocalization
open Stacks.TensorPowers (natTensorPow)
open Stacks.TensorPowerTrivialize (resTop resTop_app)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjChartCocycle (ratioOf)
open Stacks.AlgebraicGeometry.ProjChartFullGraded (GradedSections)
open Stacks.AlgebraicGeometry.ProjChartFromRatios
open Stacks.AlgebraicGeometry.ProjChartGradedPullback (ratioOf_den_congr)
open Stacks.AlgebraicGeometry.ProjVeroneseRestrict
open Stacks.GradedSections (powCongr)
open Stacks.MorphismToProj (HomogeneousRatios)

universe u w

namespace Stacks.AlgebraicGeometry.ProjChartGradedVeronese

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

/-! ### Ratios and isomorphisms of modules -/

/-- A ratio of two sections is unchanged by an isomorphism of the module they live on: if `t`
and `x` are global sections of `M ^⊗ n` and `t` does not vanish on `V`, then the regular function
`x / t` on `V` is also the ratio of the images of `x` and `t` under any isomorphism
`M ^⊗ n ≅ N ^⊗ m`. -/
theorem ratioOf_iso {Y : Scheme.{u}} (M N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M]
    [Stacks.Ample.IsInvertibleModule Y N] {n m : ℕ}
    (e : (natTensorPow M n : Y.Modules) ≅ natTensorPow N m) {V : Y.Opens}
    (t x : Γ(natTensorPow M n, ⊤)) (hV : V ≤ nonvanishingOpen Y (natTensorPow M n) t)
    (hV' : V ≤ nonvanishingOpen Y (natTensorPow N m) (e.hom.app ⊤ t)) :
    ratioOf N (e.hom.app ⊤ t) hV' (e.hom.app ⊤ x) = ratioOf M t hV x := by
  refine Stacks.AlgebraicGeometry.ProjChartCocycle.ratioOf_eq_of_resTop_eq N _ hV' ?_
  have h0 := congrArg (fun z : Γ(natTensorPow M n, V) => e.hom.app V z)
    (Stacks.AlgebraicGeometry.ProjChartCocycle.resTop_eq_ratioOf_smul M t hV x)
  simp only at h0
  rwa [← resTop_app, Scheme.Modules.Hom.app_smul, ← resTop_app] at h0

/-! ### The Veronese restriction of a graded map -/

section Veronese

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {T : Scheme.{u}} {L : T.Modules}
  [Stacks.Ample.IsInvertibleModule T L]

/-! ### The trivialising sections of the restriction, and their nonvanishing opens -/

variable (ψ : GradedSections 𝒜 L) {d : ℕ} {f : A} (hf : f ∈ 𝒜 d)

/-! ### The two chart ring maps agree -/

end Veronese

/-! ### The two morphisms agree -/

section Compare

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {T : Scheme.{u}} {L : T.Modules}
  [Stacks.Ample.IsInvertibleModule T L] (ψ : GradedSections 𝒜 L) {d : ℕ} (hd : 0 < d)
  (hgen : ⨆ g : 𝒜 d, nonvanishingOpen T (natTensorPow L d) (ψ.toFun d g) = ⊤)

end Compare

end Stacks.AlgebraicGeometry.ProjChartGradedVeronese

end
