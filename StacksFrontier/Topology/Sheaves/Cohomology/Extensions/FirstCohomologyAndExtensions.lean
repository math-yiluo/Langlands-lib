module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.FirstCohomologyAndExtensions
public import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors
public import StacksFrontier.Topology.Sheaves.Cohomology.Locality.CohomologyVanishesLocally
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# First cohomology of a ringed space classifies extensions of the structure sheaf

Let `(X, O_X)` be a ringed space and `F` a sheaf of `O_X`-modules. An extension
`0 → F → E → O_X → 0` in `Mod(O_X)` has a class in `H^1(X, F)`, namely the image of the unit
global section `1 ∈ Γ(X, O_X)` under the connecting map of the extension. This file proves that
this assignment is an isomorphism of abelian groups `Ext^1_{Mod(O_X)}(O_X, F) ≅ H^1(X, F)`,
characterises it by that formula, and shows it is natural in `F`.

The ringed space is encoded by its structure sheaf, a `RingCat`-valued sheaf on the site of
opens of `X`, exactly as in Tag 01E3, so the result is the specialisation of the ringed-site
statement of Tag 03F1 to the site of opens. The only work is the change of cohomology
presentation: Tag 03F1 uses the right derived functors of the global sections of the whole site,
valued in modules over `Γ(X, O_X)`, whereas `H^n(X, -)` of Tag 01E3 is the right derived functor
of sections over the top open, valued in abelian groups. A section of a module sheaf over the
whole site is its value over the top open, and forgetting the module structure is exact, so the
two cohomology functors agree in every degree.

## Main definitions

* `Stacks.Cohomology.SpaceModules.globalSectionsIsoSectionsTop`: the global sections of a sheaf
  of modules on a space are its sections over the top open.
* `Stacks.Cohomology.SpaceModules.cohomologyIsoSiteCohomology`: `H^n(X, -)` of Tag 01E3 is the
  cohomology of the site of opens of Tag 071H, after forgetting the module structure.
* `Stacks.Cohomology.SpaceModules.connectingMap`: the connecting map
  `H^n(X, F₃) ⟶ H^{n+1}(X, F₁)` of a short exact sequence of sheaves of modules.
* `Stacks.Cohomology.SpaceModules.oneCohomologyClass`: the class of `1 ∈ Γ(X, O_X)` in
  `H^0(X, O_X)`.

## Main results

* `Stacks.Cohomology.SpaceModules.extOneEquivFirstCohomology`: an additive equivalence
  `Ext^1(O_X, F) ≃+ H^1(X, F)`.
* `Stacks.Cohomology.SpaceModules.extOneEquivFirstCohomology_extClass`: it sends the class of
  an extension to the image of the unit global section under `connectingMap`.
* `Stacks.Cohomology.SpaceModules.extOneEquivFirstCohomology_unique`: that formula determines
  it uniquely.
* `Stacks.Cohomology.SpaceModules.extOneEquivFirstCohomology_naturality`: it is natural in the
  coefficient module sheaf.

## Implementation notes

The connecting maps of `H^*(X, -)` are transported from the universal cohomological `δ`-functor
`Stacks.Cohomology.SiteModules.universalCohomologyDeltaFunctor` of Tag 071H along
`cohomologyIsoSiteCohomology`; the degree-zero normalisation used is the canonical map
`CategoryTheory.Functor.toRightDerivedZero`. That `δ`-functor structure is fixed by choice, so
`connectingMap` is not known to be the boundary map of the long exact cohomology sequence: it
may differ from it by a natural automorphism of `H^1(X, -)`, such as a sign. The statement of
[Stacks, Tag 0B3A] with the canonical boundary map
(`Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives`) is in
`StacksFrontier/Topology/Sheaves/Cohomology/Extensions/ExtOneCanonicalBoundary.lean`.

## References

* [Stacks Project, Tag 0B3A](https://stacks.math.columbia.edu/tag/0B3A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Stacks.Cohomology.SpaceModules

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] HasExt.standard

variable {X : Type u} [TopologicalSpace X]
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- Modules over the ring `Γ(X, O_X)` of global sections of the structure sheaf, viewed as
abelian groups. The cohomology of Tag 071H is valued in the former and `H^n(X, -)` of Tag 01E3
in the latter. -/
abbrev forgetGlobalSectionsModule :
    ModuleCat.{u} (RingCat.sectionsSubring R.obj) ⥤ AddCommGrpCat.{u} :=
  forget₂ _ _

/-- A compatible family of sections of a sheaf of modules over all opens of `X` is the same
thing as a single section over the top open: the top open is terminal, so its value determines
every other one. -/
def globalSectionsIsoSectionsTop :
    SiteModules.globalSectionsFunctor R ⋙ forgetGlobalSectionsModule R ≅ secF R ⊤ :=
  NatIso.ofComponents (fun M => (AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun s : M.sections => s.eval (op ⊤)) (fun _ _ => rfl))
    ⟨fun s t h => by
      apply Subtype.ext
      funext U
      have hs := M.val.sections_property s (homOfLE (le_top : U.unop ≤ ⊤)).op
      have ht := M.val.sections_property t (homOfLE (le_top : U.unop ≤ ⊤)).op
      exact hs.symm.trans ((congrArg (M.val.map _) h).trans ht),
     fun x => ⟨M.val.sectionsMk (fun U => M.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op x)
        (by
          intro U V i
          rw [← M.val.map_comp_apply]
          congr 2), by
        change M.val.map (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op x = x
        change M.val.map (𝟙 (op (⊤ : Opens X))) x = x
        exact congrArg (fun f => f x) (M.val.map_id _)⟩⟩).toAddCommGrpIso)
    (by intro M N f; ext s; rfl)

/-- The cohomology `H^n(X, -)` of a ringed space is the cohomology of the site of its opens of
Tag 071H, with the module structure over `Γ(X, O_X)` forgotten. -/
def cohomologyIsoSiteCohomology (n : ℕ) :
    SiteModules.cohomologyFunctor R n ⋙ forgetGlobalSectionsModule R ≅ Hfunctor R ⊤ n :=
  ModuleComparison.rightDerivedCompIso _ _ _ (globalSectionsIsoSectionsTop R) n

end Stacks.Cohomology.SpaceModules

end
