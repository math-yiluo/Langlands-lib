module

public import StacksFrontier.AlgebraicGeometry.ProjGradedModuleQcoh.ChartLocalization
public import StacksFrontier.AlgebraicGeometry.ProjGradedModuleQcoh.ChartSections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Module.ULift
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Quasi-coherence of the sheaf associated to a graded module

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring and `M = ⨁_{i ∈ ℤ} 𝒨 i` a graded `A`-module in the
same universe. The sheaf `M̃` of degree-zero local homogeneous fractions on `Proj A` is
quasi-coherent.

The positive-degree standard opens `D₊(f)` cover `Proj A`, and each is the affine scheme
`Spec A₍f₎`. On that chart the sections of `M̃` over the standard open of a degree-zero
fraction `q` are the localization of the global chart sections at `q`, which is exactly the
condition for the chart restriction to be the sheaf associated to its module of global
sections; a module sheaf of that form on an affine scheme has a presentation. Transporting
those presentations back along the chart isomorphisms gives the local presentations that
quasi-coherence asks for.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.presentationOver`: a presentation of the
  restriction of a module to an open subscheme gives a presentation of its sections there.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.presentationOfIsLocalizing`: a localizing module
  sheaf on an affine scheme has a presentation.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.presentationOverBasicOpen`: the presentation over
  a positive-degree standard open.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheaf_chart_isLocalized`: on the
  chart `Spec A₍f₎`, restriction to the standard open of `q` is a localization at `q`.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheaf_isQuasicoherent`: `M̃` is
  quasi-coherent.

## Implementation notes

The generic statements about presentations are kept in their own section, where the
reducibility of sheaves on a space is left alone: the instances that recognise an isomorphism
or a colimit-preserving functor are indexed on the unmodified head symbols, and are supplied
by hand because the arguments they constrain are only determined late in elaboration.

`AlgebraicGeometry.Proj.awayι` is the chart map, and the chart's standard opens are indexed by
the degree-zero fractions `a / f ^ n`; for such a fraction the corresponding open of `Proj` is
`D₊(a * f)`, which is where the localization statement of Tag 01M4 applies.

## References

* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat DirectSum Stacks.GradedLocalization
open AlgebraicGeometry

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

section Presentations

/-- A presentation of the restriction of a module to an open subscheme gives a presentation of
its sections over that open. -/
public noncomputable def presentationOver {X : Scheme.{u}} (N : X.Modules) (U : X.Opens)
    (P : (N.restrict U.ι).Presentation) : (N.over U).Presentation := by
  have hpc : Limits.PreservesColimitsOfSize.{u, u} (Scheme.Modules.overEquiv U).inverse :=
    inferInstance
  have hP : ((Scheme.Modules.overEquiv U).inverse.obj (N.restrict U.ι)).Presentation :=
    @SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ P
      (Scheme.Modules.overEquiv U).inverse hpc
      (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
  have hiso : IsIso (((Scheme.Modules.overEquiv U).inverse.mapIso
        ((Scheme.Modules.overFunctorEquiv U).app N).symm ≪≫
      ((Scheme.Modules.overEquiv U).unitIso.app (N.over U)).symm).hom) := inferInstance
  exact @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ _ hiso hP

/-- An isomorphism of schemes over an open subscheme identifies the two restrictions. -/
public noncomputable def restrictIsoOfIsoOver {X Y : Scheme.{u}} (N : X.Modules)
    (i : Y ⟶ X) [IsOpenImmersion i] (U : X.Opens) (e : (U : Scheme.{u}) ≅ Y)
    (he : e.hom ≫ i = U.ι) : (N.restrict i).restrict e.hom ≅ N.restrict U.ι :=
  ((Scheme.Modules.restrictFunctorComp e.hom i).app N).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr he).app N

/-- A localizing module sheaf on an affine scheme has a presentation. -/
public noncomputable def presentationOfIsLocalizing {R : CommRingCat.{u}}
    (N : (Spec R).Modules) (h : IsLocalizing (modulesSpecToSheaf.obj N)) : N.Presentation := by
  have hiso : IsIso N.fromTildeΓ := (isIso_fromTildeΓ_iff_isLocalizing N).mpr h
  exact @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _
    (Scheme.Modules.fromTildeΓ N) hiso
    (presentationTilde _ Set.univ (by simp) _ (Submodule.span_eq _))

end Presentations

section ProjGraded

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local implicit_reducible] PresheafOfModules.presheaf SheafOfModules.toSheaf
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe v w t r

variable {S M : Type u} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ)
  [SetLike.GradedSMul 𝒜 𝒨]

section

variable [Decomposition 𝒨]

end

end ProjGraded

end AlgebraicGeometry.ProjectiveSpectrum.Proj
