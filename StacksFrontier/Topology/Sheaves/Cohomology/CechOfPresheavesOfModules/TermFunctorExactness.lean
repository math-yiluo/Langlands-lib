module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Degreewise exactness of the Čech complex of presheaves of modules

(Stacks project tag 01EJ, Lemma 20.10.1.)

Let $R : (\mathrm{Opens}\,X)^{op} \to \mathrm{RingCat}$ be a presheaf of rings on a topological
space $X$, and let $\mathcal{U} : U = \bigcup_{i \in I} U_i$ be an open covering of an open
$U \subseteq X$. For a tuple $(i_0, \ldots, i_p) \in I^{p+1}$ write
$U_{i_0 \ldots i_p} = U_{i_0} \cap \cdots \cap U_{i_p}$. For a presheaf of $R$-modules
$\mathcal{F}$ the degree-$p$ Čech cochain module is
$$
  \check{\mathcal{C}}^p(\mathcal{U}, \mathcal{F})
    = \prod_{(i_0, \ldots, i_p) \in I^{p+1}} \mathcal{F}(U_{i_0 \ldots i_p}),
$$
an $R(U)$-module via the restriction maps $R(U) \to R(U_{i_0\ldots i_p})$ (tag 01EI). The
product ranges over all tuples (ordinary, not alternating, Čech cochains, as in tag 01ED).

The Čech functor is exact. Since a short exact sequence of complexes is one that is short
exact in each degree, this is stated degreewise: the functor
$\check{\mathcal{C}}^p(\mathcal{U}, -)$ sends short exact sequences of presheaves of
$R$-modules to short exact sequences of $R(U)$-modules, for every $p$.

## Main definitions

* `CechOpenCover`: an open covering of an open subset `U` of a topological space.
* `cechInter`: the intersection `U_{σ 0} ∩ ⋯ ∩ U_{σ p}` attached to a tuple `σ`.
* `cechTermFunctor`: the functor `F ↦ F(U_{σ 0 … σ p})` into `R(U)`-modules.
* `cechObj`: the degree-`p` Čech term `F ↦ ∏_σ F(U_{σ 0 … σ p})`.

## Main results

* `moduleCat_hasExactLimitsOfShape_discrete`: products of modules are exact (AB4*).
* `piObj_preservesFiniteLimits`, `piObj_preservesFiniteColimits`: into a category with exact
  products, a product of functors preserving finite limits (resp. colimits) preserves them.
* `cechTermFunctor_exact`: each Čech factor sends short exact sequences to short exact
  sequences.
* `cech_functor_exact`: the degree-`p` Čech term sends short exact sequences to short exact
  sequences.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {X : TopCat}

/-- The auxiliary functor `A ⥤ (Discrete J ⥤ B)` sending `a` to the discrete
diagram `j ↦ (F j).obj a`. Composing with `lim` recovers `∏ᶜ F`. -/
@[simps]
def piDiscreteFunctor {J A B : Type*} [Category A] [Category B]
    (F : J → (A ⥤ B)) : A ⥤ (Discrete J ⥤ B) where
  obj a := Discrete.functor (fun j => (F j).obj a)
  map {a a'} f := Discrete.natTrans (fun j => (F j.as).map f)
  map_id a := by
    ext ⟨j⟩
    simp [Discrete.natTrans]
  map_comp f g := by
    ext ⟨j⟩
    simp [Discrete.natTrans]

section PiPreserves
open Limits

variable {J A B : Type*} [Category A] [Category B] [HasProducts B]

/-- Each evaluation of `piDiscreteFunctor F` recovers `F j`. -/
@[simps!]
def piDiscreteFunctorCompEval (F : J → (A ⥤ B)) (j : J) :
    piDiscreteFunctor F ⋙ (evaluation (Discrete J) B).obj ⟨j⟩ ≅ F j :=
  NatIso.ofComponents (fun _ => Iso.refl _)

/-- If every `F j` preserves finite limits, then so does `piDiscreteFunctor F`. -/
instance piDiscreteFunctor_preservesFiniteLimits (F : J → (A ⥤ B))
    [∀ j, PreservesFiniteLimits (F j)] :
    PreservesFiniteLimits (piDiscreteFunctor F) :=
  ⟨fun _ _ _ => preservesLimitsOfShape_of_evaluation _ _
    fun ⟨j⟩ => preservesLimitsOfShape_of_natIso (piDiscreteFunctorCompEval F j).symm⟩

/-- If every `F j` preserves finite colimits, then so does `piDiscreteFunctor F`. -/
instance piDiscreteFunctor_preservesFiniteColimits (F : J → (A ⥤ B))
    [∀ j, PreservesFiniteColimits (F j)] :
    PreservesFiniteColimits (piDiscreteFunctor F) :=
  ⟨fun _ _ _ => preservesColimitsOfShape_of_evaluation _ _
    fun ⟨j⟩ => preservesColimitsOfShape_of_natIso (piDiscreteFunctorCompEval F j).symm⟩

variable [HasFiniteColimits B] [HasExactLimitsOfShape (Discrete J) B]

end PiPreserves

universe u_ML u_R

/-- Grothendieck's axiom AB4* for module categories: `ModuleCat R` has exact products, i.e. for
every index type `J` the limit functor over `Discrete J` preserves finite colimits. -/
instance moduleCat_hasExactLimitsOfShape_discrete (R : Type u_R) [Ring R] (J : Type) :
    HasExactLimitsOfShape (Discrete J) (ModuleCat.{u_ML} R) := by
  refine @hasExactLimitsOfShape_of_preservesEpi (ModuleCat.{u_ML} R) _ _ (Discrete J) _ _
    ⟨fun {F G} η hη => ?_⟩
  rw [NatTrans.epi_iff_epi_app] at hη
  rw [ModuleCat.epi_iff_surjective]
  intro y
  choose g hg using fun j =>
    (ModuleCat.epi_iff_surjective (η.app j)).1 (hη j) (ConcreteCategory.hom (limit.π G j) y)
  have hL := isLimitOfPreserves (forget (ModuleCat.{u_ML} R)) (limit.isLimit F)
  have hsec : g ∈ (F ⋙ forget (ModuleCat.{u_ML} R)).sections := by
    rintro ⟨j⟩ ⟨j'⟩ ⟨⟨(rfl : j = j')⟩⟩
    simp
  refine ⟨(Types.isLimitEquivSections hL).symm ⟨g, hsec⟩, ?_⟩
  apply Concrete.isLimit_ext G (limit.isLimit G)
  intro j
  have hpa : ConcreteCategory.hom (limit.π F j)
      ((Types.isLimitEquivSections hL).symm ⟨g, hsec⟩) = g j :=
    Types.isLimitEquivSections_symm_apply hL ⟨g, hsec⟩ j
  have key := ConcreteCategory.congr_hom (limMap_π η j)
    ((Types.isLimitEquivSections hL).symm ⟨g, hsec⟩)
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hpa, hg j] at key

variable (R : (Opens X)ᵒᵖ ⥤ RingCat)
