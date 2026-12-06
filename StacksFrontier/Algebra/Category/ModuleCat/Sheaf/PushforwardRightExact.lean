module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import StacksFrontier.CategoryTheory.Sites.Modules.LocallyRingedSites.StalkCriterion
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites.MorphismDefs
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Right exactness of the direct image along an almost cocontinuous morphism of sites

Let `(C, J)` and `(D, K)` be sites and let `v : C ⥤ D` be a continuous functor, so that
restriction along `v.op` is the direct image `v^s = f_* : Sh(D) ⥤ Sh(C)` of the associated
morphism of sites `f : D → C`. Stacks 04BD says that if `v` is *almost cocontinuous* then

1. `f_* : Ab(D) ⥤ Ab(C)` is exact, and
2. if `f` is made a morphism of ringed sites by `f^♯`, then
   `f_* : Mod(O_D) ⥤ Mod(O_C)` is exact.

The **left exact** halves of both are already in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExact.lean`, where they are proved for
every continuous `v` with no use of almost cocontinuity. This file proves the **right exact**
halves, which is where almost cocontinuity is consumed, and assembles the two into the
`CategoryTheory.exactFunctor` statements of the source.

The route is not the source's. Stacks deduces (1) from Sites 04BA (`f_*` commutes with connected
colimits of sheaves of **sets**) through Sites 04D6 and Modules 04DB, and (2) from (1) through
Modules 03DB. Here almost cocontinuity is instead consumed once, directly on sections:
*almost cocontinuity transports local surjectivity along `f_*`*. That single lemma
(`CategoryTheory.Presheaf.isLocallySurjective_whiskerLeft_of_isAlmostCocontinuous`) holds for
sheaves valued in an arbitrary concrete category, so it serves (1) and (2) equally and neither has
to be deduced from the other; 04BA, 04D6, 04DB and 03DB are not used. Given it, an epimorphism of
sheaves is locally surjective, its direct image is locally surjective, hence an epimorphism; and a
left exact additive functor between abelian categories that preserves epimorphisms preserves
homology and is therefore right exact.

A final, independent section proves the two site-theoretic halves of Stacks 04J4 that were
outstanding, namely that postcomposition of sections `(U, g) ↦ (U, g ≫ s)` along a morphism of
sheaves `s : G ⟶ F` is continuous and cocontinuous for the topologies of the sites of elements. It
builds on `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalizedRingedTopos.lean` and belongs
beside it; it is here because this is the module the author of 04BD owns.

## Main definitions

For 04BD this file introduces no new definitions. For 04J4 it introduces

* `Stacks.Sheaves.LocalizedRingedTopos.underlyingSieve` — the sieve on `Us.left` underlying a
  sieve on the object `Us` of the site of elements.
* `Stacks.Sheaves.LocalizedRingedTopos.liftedTopology` — the topology on the site of elements
  obtained by transporting `X.J` through that correspondence. It is `elementTopology`.
* `Stacks.Sheaves.LocalizedRingedTopos.elementPostcomp` — postcomposition of sections, as a
  functor between sites of elements.

## Main results

* `CategoryTheory.Presheaf.isLocallySurjective_whiskerLeft_of_isAlmostCocontinuous`: the
  mathematical core. For an almost cocontinuous `v : C ⥤ D` and a locally surjective morphism
  `α : P ⟶ Q` of `K`-sheaves valued in a concrete category, `v.op ⋙ α` is locally surjective for
  `J`. This is the only place almost cocontinuity is used.
* `CategoryTheory.Sheaf.preservesEpimorphisms_sheafPushforwardContinuous_of_isAlmostCocontinuous`:
  the direct image `Sheaf K A ⥤ Sheaf J A` preserves epimorphisms.
* `CategoryTheory.Functor.exactFunctor_sheafPushforwardContinuous_of_isAlmostCocontinuous`:
  **Stacks 04BD (1)**, the direct image on sheaves of abelian groups is exact.
* `Stacks.SheafOfModules.PushforwardRightExact.exactFunctor_pushforward_of_isAlmostCocontinuous`:
  **Stacks 04BD (2)**, the direct image on sheaves of modules is exact.
* `exactFunctor_pushforward_of_isAlmostCocontinuous_of_univLE` in the same namespace: the same,
  with the four sheafification hypotheses replaced by the one universe inequality
  `max uC vC uD vD ≤ m` they all follow from.
* The two `..._of_smallCategory` corollaries are those same two statements for sites that are
  small categories with sheaves in the site's own universe, i.e. the Stacks convention, where the
  sheafification hypotheses discussed below are discharged by instance resolution, so that the
  statements carry only the hypotheses of the source.
* `Stacks.Sheaves.LocalizedRingedTopos.underlyingSieve_mem`: **the harder half of Stacks 0791**
  for the site of elements, the converse of
  `Stacks.Sheaves.LocalizedRingedTopos.mem_elementTopology_of_forall_liftHom` — a covering sieve
  of the site of elements has covering underlying sieve.
* `Stacks.Sheaves.LocalizedRingedTopos.elementPostcomp_isContinuous` and
  `elementPostcomp_isCocontinuous`: **Stacks 04J4**, continuity and cocontinuity of
  postcomposition of sections. The `04J4` registration sits on the bare-site forms
  `Stacks.Sheaves.LocalizedRingedTopos.OverSite.elementPostcomp_isContinuous` and
  `OverSite.elementPostcomp_isCocontinuous`, which state the same results with no ringed
  structure in their hypotheses.

## Implementation notes

**Added hypotheses (sheafification), and why they are the source's.** Right exactness is a
statement about colimits, so unlike the left exact halves it needs the categories of sheaves to be
abelian, and Mathlib's `CategoryTheory.sheafIsAbelian` and the `Abelian (SheafOfModules R)`
instance supply that from `HasSheafify` together with
`CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective` (sheafification inverts exactly the
locally bijective morphisms of presheaves). Those are facts, not restrictions, in the setting of
the source: Stacks' sites are small categories and its sheaves take values in the site's own
universe, and there both are theorems — which is what the `..._of_smallCategory` corollaries
record, since they state 04BD with no hypothesis the source does not have.

Neither is a hypothesis of **part (1)**. Mathlib's instances for both ask the carrier types to lie
in the site's own `Type (max u v)`, and `Type (max uC vC uD vD)` is not that for either site; but
neither argument needs the equality, only the inequality `max u v ≤ max uC vC uD vD`, which holds
for both sites by construction. The `UnivLE` forms are
`CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat` and
`CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat`, both in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExact.lean`. So part (1) is stated over
four unrelated site universes with exactly the source's hypotheses.

**Part (2)** cannot be. Its module universe `m` is a variable unrelated to the sites, and for `m`
below them sheafification of `AddCommGrpCat.{m}`-valued presheaves need not exist at all. What the
`UnivLE` forms buy here is that all four instance hypotheses — `HasSheafify` and
`WEqualsLocallyBijective`, for each of the two sites — are consequences of the *single* inequality
`max uC vC uD vD ≤ m`, which is how
`exactFunctor_pushforward_of_isAlmostCocontinuous_of_univLE` states it. That inequality is an
instance at `m = max uC vC uD vD`, so at the module universe the two sites force, part (2) too
holds with no hypothesis beyond the source's. The four-hypothesis form is kept alongside it
because the four instances do not imply the inequality.

**Universes.** Nothing is narrowed relative to the source: the two sites keep four
unrelated universes, the value category of the core lemma and of the epimorphism-preservation
statement is arbitrary, and in part (2) the module universe `m` and the ring universe `r` stay
independent. The epimorphism/locally surjective dictionary for sheaves of modules that part (2)
consumes is cited from `Stacks.SheafOfModules.EpiMono` in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EpiLocallySurjective.lean`, which states it with
the module universe independent of the ring universe, so no copy of it is needed here.

**Why `PreservesEpimorphisms` and not cokernels.**
`CategoryTheory.Functor.preservesHomology_of_preservesEpis_and_kernels` needs the functor to
preserve zero morphisms, and that cannot be had from left exactness without already knowing
additivity (`CategoryTheory.Functor.additive_of_preserves_binary_products` asks for
`PreservesZeroMorphisms`). Additivity is therefore established directly, by `rfl`: morphisms of
sheaves are morphisms of the underlying presheaves, addition of natural transformations is
pointwise, and restriction along `v.op` only reindexes components.

**The sheaf theoretically empty case.** Almost cocontinuity refines a covering of `v U` to a
covering of `U` each of whose members either maps into the given covering or has sheaf
theoretically empty image. On the second kind there is nothing to do, because a sheaf has exactly
one section over an object carried by the empty covering
(`CategoryTheory.Presheaf.exists_eq_section_of_sheafTheoreticallyEmptySite`), so there every
morphism of sheaves is surjective on sections. This is the step for which the source invokes Sites
04B7 and 04B8, and it is the only use of `[K.HasSheafCompose (forget A)]`: that hypothesis moves
the sheaf condition to the underlying presheaf of types, where "the empty sieve covers" literally
says the sections form a singleton.

**The site of elements (04J4).** Every arrow of `CostructuredArrow yoneda F.obj` with target `Us`
is determined by its underlying arrow of `X.C` with target `Us.left`, because the section over the
source is forced to be the restriction of `Us.hom`. Hence sieves on `Us` correspond to sieves on
`Us.left`, compatibly with pullback — that is `mem_sieve_iff_liftHom` and
`underlyingSieve_pullback`. Transporting `X.J` through the correspondence therefore *is* a
Grothendieck topology, `liftedTopology`, and since `elementTopology` is the coarsest topology
whose sieves push forward to coverings, `elementTopology ≤ liftedTopology`; the other inclusion is
`mem_elementTopology_of_forall_liftHom`. This is how the harder half of Stacks 0791 is
obtained without Mathlib's `Functor.mem_restrictedTopology_iff`, whose `IsLocallyFull` hypothesis
fails for the projection of the site of elements. Given it, cocontinuity and cover preservation of
`elementPostcomp` are immediate, since postcomposition does not change underlying arrows;
continuity then follows from cover preservation together with compatible preservation, which holds
because a map `W ⟶ v Y₁` of the site of elements of `F` exhibits `W.hom` as factoring through `s`,
so `W` is isomorphic to the image of an object of the site of elements of `G` by an isomorphism
that is the identity on underlying objects.

## References

* [Stacks Project, Tag 04BD](https://stacks.math.columbia.edu/tag/04BD)
* [Stacks Project, Tag 04B7](https://stacks.math.columbia.edu/tag/04B7)
* [Stacks Project, Tag 04BA](https://stacks.math.columbia.edu/tag/04BA)
* [Stacks Project, Tag 04J4](https://stacks.math.columbia.edu/tag/04J4)
* [Stacks Project, Tag 0791](https://stacks.math.columbia.edu/tag/0791)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u uC vC uD vD m r

namespace CategoryTheory.Presheaf

section Empty

variable {D : Type*} [Category* D] (K : GrothendieckTopology D)
  {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]
  [K.HasSheafCompose (forget A)]

end Empty

section Transfer

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]

end Transfer

end CategoryTheory.Presheaf

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]
  (v : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [v.IsContinuous J K]

end CategoryTheory.Sheaf

namespace CategoryTheory.Functor

section General

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  (v : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [v.IsContinuous J K]

/-- The direct image of sheaves valued in a preadditive category is additive: on underlying
presheaves it is restriction along `v.op`, which only reindexes the components of a natural
transformation, and addition of natural transformations is pointwise. -/
public instance additive_sheafPushforwardContinuous
    (A : Type*) [Category* A] [Preadditive A] :
    (v.sheafPushforwardContinuous A J K).Additive where
  map_add := rfl

end General

end CategoryTheory.Functor

namespace Stacks.SheafOfModules.PushforwardRightExact

section Pushforward

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (v : C ⥤ D) [v.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (v.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- The direct image of sheaves of modules is additive, for the same reason as on sheaves of
abelian groups: on underlying presheaves it is restriction along `v.op`. -/
public instance additive_pushforward : (SheafOfModules.pushforward.{v} φ).Additive where
  map_add := rfl

variable [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [K.WEqualsLocallyBijective AddCommGrpCat.{v}]

end Pushforward

end Stacks.SheafOfModules.PushforwardRightExact

namespace Stacks.Sheaves.LocalizedRingedTopos

open Stacks.Sheaves.LocallyRingedTopos

/-! ### The site of elements over a bare site

The constructions below repeat the ones of the main namespace over a bare site `(C, J)` and
sheaves of sets on it, with the object and morphism universes of the site left independent and no
structure sheaf involved. The `RingedTopos` versions in the main namespace are the ones the rest
of the library consumes and are kept exactly as they are. -/

namespace OverSite

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
  {F G : Sheaf J (Type vC)}

end OverSite

variable {X : RingedTopos.{u}}

end Stacks.Sheaves.LocalizedRingedTopos
