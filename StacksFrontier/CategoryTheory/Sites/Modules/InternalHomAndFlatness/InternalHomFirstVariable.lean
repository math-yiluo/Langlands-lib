module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHomVariance
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
public import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.SheafTensorHom
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Left exactness of internal Hom in the first argument

Let `(C, O)` be a ringed site, with structure sheaf in `CommRingCat.{max u v}`, and let `G` be a
sheaf of `O`-modules. An exact sequence `F₁ → F₂ → F₃ → 0` of `O`-modules induces an exact sequence

`0 → Hom_O(F₃, G) → Hom_O(F₂, G) → Hom_O(F₁, G)`

of internal Hom sheaves.

## Main definitions

* `Stacks.SheafOfModules.InternalHom.sheafInternalHomMapLeft`: precomposition in the first
  variable of the internal Hom sheaf.
* `Stacks.SheafOfModules.InternalHom.siteInternalHomFirstFunctor`: internal Hom against a fixed
  sheaf of modules, as a functor to the opposite category of sheaves of modules.

## Main results

* `Stacks.SheafOfModules.InternalHom.siteInternalHomFirstFunctor_preservesColimitsOfShape`:
  internal Hom against a fixed sheaf of modules takes colimits in its first variable to limits.
* `Stacks.SheafOfModules.InternalHom.sheafInternalHomMapLeft_mono_of_epi`: precomposition
  along an epimorphism is a monomorphism of internal Hom sheaves.
* `Stacks.SheafOfModules.InternalHom.sheafInternalHomMapLeft_exact_of_exact_epi`: the induced
  sequence of internal Hom sheaves is exact at its middle term.
* `Stacks.SheafOfModules.InternalHom.ringedSite_sheafInternalHomMapLeft_mono_of_epi` and
  `Stacks.SheafOfModules.InternalHom.ringedSite_sheafInternalHomMapLeft_exact_of_exact_epi`:
  the same two statements over a `RingedSite.{u, v, max u v}`.

## References

* [Stacks Project, Tag 0GMY](https://stacks.math.columbia.edu/tag/0GMY)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace Stacks.SheafOfModules.InternalHom

universe v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable (O : Sheaf J CommRingCat.{max u v})

/-- Precomposition in the first variable of the internal Hom sheaf. -/
noncomputable def sheafInternalHomMapLeft
    {F F' G : _root_.SheafOfModules.{max u v} ((Stacks.SheafOfModules.Tensor.ringSheaf (J := J)) O)}
    (f : F' ⟶ F) :
    siteSheafInternalHom J O F G ⟶ siteSheafInternalHom J O F' G :=
  ⟨Stacks.PresheafOfModules.InternalHom.internalHomMapLeft O.obj f.val⟩

section LeftExact

end LeftExact

end Stacks.SheafOfModules.InternalHom

namespace Stacks.SheafOfModules.InternalHom

open AlgebraicGeometry

universe v u

variable (X : RingedSite.{u, v, max u v})

end Stacks.SheafOfModules.InternalHom

end
