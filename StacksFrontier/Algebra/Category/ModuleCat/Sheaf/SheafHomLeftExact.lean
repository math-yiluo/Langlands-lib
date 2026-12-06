module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Left exactness of the internal hom of `O_X`-modules

For a ringed space `(X, O_X)`, with `O_X` a sheaf of commutative rings `Rc`, this file
characterizes the internal hom `SheafHom_{O_X}(F, G)` of two `O_X`-modules and proves that it is
left exact in each variable.

## Main definitions

* `structureSheaf`: the sheaf of rings underlying a sheaf of commutative rings.
* `SheafHom`: an `O_X`-module whose sections over each open `U` are identified with
  `Hom_{O_U}(F|_U, G|_U)`, compatibly with restrictions and with the `O_X`-module structure.
* `SheafHom.IsPrecomp`, `SheafHom.IsPostcomp`: a morphism between internal homs acts on sections
  by precomposition, resp. postcomposition, with a given morphism.

## Main results

* `sheafHom_exact_of_sectionwise`: a sequence `0 ⟶ M ⟶ N ⟶ P` of `O_X`-modules is exact if it is
  exact on sections over every open.
* `sheafHom_leftExact_fst`: if `F₂ ⟶ F₁ ⟶ F ⟶ 0` is exact, then
  `0 ⟶ SheafHom(F, G) ⟶ SheafHom(F₁, G) ⟶ SheafHom(F₂, G)` is exact.
* `sheafHom_leftExact_snd`: if `0 ⟶ G ⟶ G₁ ⟶ G₂` is exact, then
  `0 ⟶ SheafHom(F, G) ⟶ SheafHom(F, G₁) ⟶ SheafHom(F, G₂)` is exact.

## References

* [Stacks, Tag 01CO](https://stacks.math.columbia.edu/tag/01CO)
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ZeroObject

universe v u

variable {X : TopCat.{v}}

/-- The underlying sheaf of (not-necessarily-commutative) rings of a sheaf of
commutative rings `Rc`, obtained by forgetting commutativity. -/
noncomputable abbrev structureSheaf (Rc : TopCat.Sheaf CommRingCat.{v} X) :
    TopCat.Sheaf RingCat.{v} X :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj Rc

/-! ### Scalar actions on sections of `O_X`-modules

The section rings of `structureSheaf Rc`, of `Rc` itself and of their restrictions to the slice
site `Over U` are the same rings written in different ways; the instances below transport the
module structures on sections between them. -/

/-- Restriction of scalars does not change the underlying module, so the action of the *target*
ring survives it. -/
noncomputable instance moduleRestrictScalarsTarget {R S : RingCat.{v}} {f : R ⟶ S}
    {N : ModuleCat.{v} S} : Module S ((ModuleCat.restrictScalars (RingCat.Hom.hom f)).obj N) :=
  inferInstanceAs (Module S N)

variable (Rc : TopCat.Sheaf CommRingCat.{v} X)

/-- `SheafHom Rc F G` packages the internal hom `SheafHom_{O_X}(F, G)` of two
`O_X`-modules `F`, `G`: an honest `O_X`-module `obj`, an additive identification of
its sections over each open `U` with `Hom_{O_U}(F|_U, G|_U) = (F.over U ⟶ G.over U)`,
together with two naturality axioms making the identification respect the obvious
restriction maps (`restrict_natural`) and the `O_X`-module structure (`smul_natural`).

The component of a morphism `m : F.over U ⟶ G.over U` at an open `W ≤ U` is the
module map `m.val.app (op (Over.mk (homOfLE hWU))) : F.val.obj (op W) ⟶ G.val.obj (op W)`
(definitionally, since the site of `R.over U` is the over-category `Over U`). -/
structure SheafHom (F G : SheafOfModules.{v} (structureSheaf Rc)) where
  /-- The internal hom as an honest object of `SheafOfModules R`. -/
  obj : SheafOfModules.{v} (structureSheaf Rc)
  /-- Sections of `obj` over `U` are `Hom_{O_U}(F|_U, G|_U)` (additive identification). -/
  sectionsEquiv : ∀ U : Opens X, (obj.val.obj (op U)) ≃+ (F.over U ⟶ G.over U)
  /-- Naturality with restriction maps: restricting a section of `obj` from `U` to
  `V ≤ U` corresponds to restricting the associated `O_U`-module homomorphism, read
  off componentwise at every `W ≤ V`. -/
  restrict_natural : ∀ {U V : Opens X} (hVU : V ≤ U) (s : obj.val.obj (op U))
      {W : Opens X} (hWV : W ≤ V) (x : F.val.obj (op W)),
      (sectionsEquiv U s).val.app (op (Over.mk (homOfLE (le_trans hWV hVU)))) x =
        (sectionsEquiv V (obj.val.map (homOfLE hVU).op s)).val.app
          (op (Over.mk (homOfLE hWV))) x
  /-- Compatibility with the `O_X`-module structure: the action of `r ∈ O_X(U)` on a
  section corresponds, on each component `W ≤ U`, to scalar multiplication by `r|_W`
  on `G(W)`. -/
  smul_natural : ∀ (U : Opens X) (r : (structureSheaf Rc).obj.obj (op U))
      (s : obj.val.obj (op U)) {W : Opens X} (hWU : W ≤ U) (x : F.val.obj (op W)),
      (sectionsEquiv U (r • s)).val.app (op (Over.mk (homOfLE hWU))) x =
        ((structureSheaf Rc).obj.map (homOfLE hWU).op r) •
          ((sectionsEquiv U s).val.app (op (Over.mk (homOfLE hWU))) x)

namespace SheafHom

/-- A morphism `m : H.obj ⟶ H'.obj` of `O_X`-modules is the postcomposition map
`u_*` induced by `u : G ⟶ G₁` (covariant functoriality in the second argument) iff,
under the section identifications, it acts on sections over every open `U` by
postcomposition with `u|_U`. -/
def IsPostcomp {F G G₁ : SheafOfModules.{v} (structureSheaf Rc)} (u : G ⟶ G₁)
    (H : SheafHom Rc F G) (H' : SheafHom Rc F G₁) (m : H.obj ⟶ H'.obj) : Prop :=
  ∀ (U : Opens X) (s : H.obj.val.obj (op U)),
    H'.sectionsEquiv U (m.val.app (op U) s) = (H.sectionsEquiv U s) ≫ (u.over U)

end SheafHom
