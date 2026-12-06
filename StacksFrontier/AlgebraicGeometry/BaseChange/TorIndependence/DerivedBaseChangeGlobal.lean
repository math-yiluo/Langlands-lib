module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import StacksFrontier.AlgebraicGeometry.InductionPrinciple.Basic
public import StacksFrontier.Homology.PseudoCoherent.BaseChange
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Unconditional
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.CompositionUnconditional
public import StacksFrontier.Topology.Sheaves.Cohomology.CechAndResolutions.KInjectiveRestriction
public import StacksFrontier.Topology.Sheaves.Cohomology.RelativeMayerVietoris.UnboundedDerivedPushforward
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The derived base-change map: the localization step and the cover step of Stacks 0DJ9

Let

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

be a commutative square of ringed spaces or of schemes, and let

`Lg^*(Rf_* K) ⟶ Rf'_*(L(g')^* K)`

be the derived base-change map of Stacks 08HY.  Stacks 0DJ9 asserts that this is an isomorphism
when `f` is quasi-compact and quasi-separated, `K` has quasi-coherent cohomology sheaves and the
chart comparisons of Stacks 0DJ8 (2) are invertible.  Its proof has three steps: localize the base
to an affine open; run an induction over the quasi-compact opens of `X`; settle the affine case
from the chart condition.  This module carries the first step in full and the engine of the second.

**The localization step.**  When the horizontal arrows `g` and `g'` are open immersions the
base-change map is an isomorphism for *every* `K`, with no finiteness or quasi-coherence
hypothesis.  Its content is Stacks 08FE — derived direct image commutes with restriction to an open
of the base — together with the observation that the comparison isomorphism 08FE provides *is* the
canonical map of Stacks 08HY.  The latter is what has to be checked, and the route to it is the
mates calculus: the canonical map is by construction the mate of the comparison of the two
iterated derived pullbacks, and a mate taken across two adjunctions with invertible counits is the
conjugate of that comparison, hence invertible with it.

**The cover step.**  Invertibility of the base-change map at one vertex of a distinguished triangle
in `D(𝒪_X)` follows from invertibility at the other two, and at a binary biproduct from
invertibility at the two summands.  Together with the Mayer–Vietoris triangle of Stacks 08HZ and
the induction of Stacks 08DR — both supplied below in the shape the step consumes — this is the
two-out-of-three mechanism of the induction over quasi-compact opens.

## Main definitions

All in the namespace `Stacks.Cohomology.DerivedBaseChange`.

* `openImmersionDerivedPullbackUnit` — the canonical derived pullback along an open immersion,
  equipped with the unit exhibiting it as a *right* derived functor of degreewise pullback.
* `derivedPushforwardRestrictIsoCanonical` — the isomorphism of Stacks 08FE, instantiated at the
  canonical derived pushforwards and pullbacks of the square.
* `openDerivedPushforward` — the chosen derived pushforward of the restriction of `f` to an open of
  its source, and `openDerivedPushforwardUnit` its canonical comparison.
* `derivedBaseChangeSourceCommShift`, `derivedBaseChangeTargetCommShift` — the shift
  compatibility of the two sides of the base-change two-square.  That of `Rf_*` itself is
  `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCommShift`, seated below
  as a local instance.
* `derivedBaseChangeNatTrans` — the base-change two-square of Stacks 08HY read as a plain natural
  transformation `Rf_* ⋙ Lg^* ⟶ Lg'^* ⋙ Rf'_*`.

## Main results

* `derivedBaseChangeMap_eq_mateEquiv_app` — the base-change map of Stacks 08HY, written out as the
  mate of the comparison of the two iterated derived pullbacks; and
  `derivedBaseChangeNatTrans_app`, its components read off `derivedBaseChangeNatTrans`.
* `isIso_mateEquiv_app_of_isIso_counit` — the abstract statement: in a square of four adjunctions
  in which the two "horizontal" ones have invertible counit, the mate of an invertible two-square
  of left adjoints is invertible, provided the square of right adjoints commutes up to some
  isomorphism.
* `isIso_derivedAdjunction_counit_of_isOpenImmersion` — the counit of the derived adjunction
  `Lf^* ⊣ Rf_*` of an open immersion of ringed spaces is invertible.
* `isIso_derivedBaseChangeMap_of_isOpenImmersions` — **the localization step**: the derived
  base-change map of Stacks 08HY on a Cartesian square of ringed spaces whose horizontal arrows are
  open immersions; and `isIso_derivedBaseChangeMap_of_isOpenImmersion`, the same for a Cartesian
  square of schemes whose bottom arrow is an open immersion.
* `compact_open_immersion_induction_on` — the induction of Stacks 08DR, reindexed by the schemes
  carrying an open immersion into `Y` rather than by the opens of `Y`.
* `exists_canonicalRelativeMayerVietorisTriangle` — the Mayer–Vietoris triangle of Stacks 08HZ at
  the canonical derived pushforwards.
* `isIso_app_first_of_all_shifts`, `isIso_app_of_biprod`, `isIso_app_shift_biprod` — the generic
  transports of invertibility of a natural transformation along a distinguished triangle and across
  a binary biproduct.
* `isIso_derivedBaseChangeNatTrans_app_of_distTriang` and
  `isIso_derivedBaseChangeNatTrans_app_shift_biprod` — **the cover step**, those transports applied
  to the base-change map.

## Implementation notes

*Scope.*  No declaration below carries the tag 0DJ9; Stacks 0DJ9 is
`AlgebraicGeometry.isIso_derivedBaseChangeComp_of_pointwiseBaseChange`.

*Why Stacks 08HZ is not restated over an open.*  Stacks 08HZ,
`Stacks.Cohomology.RelativeMayerVietoris.unboundedRelativeMayerVietoris`, is stated for a cover
`U ⊔ V = ⊤` of the whole source, while the induction of Stacks 08DR ranges over the opens of one
scheme.  Rather than restate 08HZ over an open subspace, `compact_open_immersion_induction_on`
reindexes the induction by an arbitrary quasi-compact quasi-separated scheme carrying an open
immersion into `Y`; at every stage the cover is then a cover of the whole source and 08HZ applies
as it stands.

*What the existential of Stacks 08HZ does not give.*  Its five natural transformations come with no
characterization, so `exists_canonicalRelativeMayerVietorisTriangle` says that *some* triangle
exists on the canonical vertices, not that the canonical restriction maps are its legs.  This is
why the cover step below is formulated as a transport along *one* distinguished triangle in the
source category rather than as a comparison of the triangles of `f` and of `f'`: comparing two
triangles would need their legs pinned down by the universal property of the right derived functor,
and strengthening 08HZ to expose that is a separate piece of work.

*Why the open-immersion case may not be deduced from Stacks 08IB.*  In this development the input
to 08IB, `AlgebraicGeometry.BaseChangeChart.isIso_derivedBaseChangeComparison`, is a statement
about the ring-level comparison on a chart; the chart-level statement 0DJ8 (2) is what 0DJ9
consumes, and the localization step is used in proving it.  The step therefore has to be obtained
from 08FE directly, which is what happens below; no Lean import cycle is involved, but the
mathematical order of the argument matters.

*Derived pullback as a right derived functor.*  Stacks 08FE is stated for arbitrary choices of
right derived functors of the four degreewise functors, so to apply it to the canonical derived
pullback — which this development constructs as a *left* derived functor, by K-flat resolutions —
one must also exhibit the canonical derived pullback as a right derived functor.  That is
`openImmersionDerivedPullback_isRightDerivedFunctor`, and it holds only for an open immersion:
there `pullbackOnHomotopy` inverts the quasi-isomorphisms, by Stacks 08FE's
`Stacks.Cohomology.derivedRestrictionUnit_isIso`, so the canonical comparison
`derivedPullbackComparison` is invertible and may be read backwards as a right-derived unit.
`pullbackOnHomotopy_hasRightDerivedFunctor`, which needs no open immersion, is recorded separately
because it is K-injective resolutions that provide it.

*No shift compatibility of the base-change map is used.*  The base-change map is built as a mate,
and nothing in this repository or in Mathlib derives `CategoryTheory.NatTrans.CommShift` for a
mate, so it does not give a morphism of triangles.  The cover step avoids needing one by going
through `Stacks.CategoryTheory.ComponentwiseInvertibility.isIso_app_middle_of_all_shifts`, which
asks only that the two functors be exact and pays for the missing shift compatibility with
hypotheses at every shift instead of only at the shift by one.  That is why the statements below
quantify over all shifts.

*Three places where the kernel's reduction budget is the binding constraint.*  First,
`derivedBaseChangeMap_eq_mateEquiv_app` and `derivedBaseChangeMap_eq_derivedBaseChangeSquare_app`
are chains of `rfl` steps joined by `Eq.trans`, each unfolding exactly one definition; the
composite equations are also true by `rfl`, but the kernel does not check them, because it reduces
through the `eqToIso` of `derivedPullbackCompIsoLeft` and so unfolds the derived functors on
objects.  Second, `isIso_mateEquiv_app_of_isIso_counit` takes an arbitrary two-square with an
invertible underlying transformation rather than an isomorphism of functors, so that the two-square
the library already built is handed to it verbatim instead of being rebuilt and matched up to
definitional equality.  Third, the cover step is stated for `derivedBaseChangeNatTrans` rather than
for `derivedBaseChangeSquare`: passing the latter as the natural-transformation argument of
`isIso_app_first_of_all_shifts` exceeds the budget, while a bare type ascription of it to
`Rf_* ⋙ Lg^* ⟶ Lg'^* ⋙ Rf'_*` — which is all `derivedBaseChangeNatTrans` is — does not.  The
shift and exactness data of the two functors are likewise passed as named constants rather than
found by instance search at the point of use.  `isIso_derivedBaseChangeNatTrans_app_iff` converts
between the two spellings one component at a time.

*The model of the derived category.*  Everything here is at `HasDerivedCategory.standard`, which
is the model `Stacks.Cohomology.DerivedBaseChange.derivedBaseChangeMap` is declared at, installed
as a file-local instance.  Nothing is claimed about the locally small model
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`; a statement proved here can be transported
to it by `StacksDraft.DerivedModel.isIso_shrinkComparison_functor_map_iff`, and a morphism taken
at that model can be brought here by `StacksDraft.DerivedModel.derivedPullbackModelIso` followed
by the inverse of `StacksDraft.DerivedModel.shrinkComparison`.

That transport cannot be carried out *in this module*, which is why it is not.  The proofs below
leave the `HasDerivedCategory` argument of `derivedPullback`, `derivedPushforward` and
`pullbackOnHomotopy` to instance search, and rely on search finding at the standard model the
`Functor.IsRightDerivedFunctor` and `Functor.HasLeftDerivedFunctor` instances that the derived
functors need.  Importing `StacksFrontier.Homology.DerivedCategory.LocallySmall`, which the
transport
needs, puts a second global `HasDerivedCategory` instance on
`SheafOfModules.{u} (structureSheafRing X)` in scope, and search then prefers it to the file-local
one: `pullbackOnHomotopy f` is elaborated with morphisms in `Type u` instead of `Type (u + 1)` and
nothing below typechecks.  A module combining the two must therefore spell every instance
explicitly, as `StacksFrontier/Homology/DerivedCategory/ModelComparison.lean` does, and that is
incompatible with leaving the derived-functor instances to search.  The affine case of Stacks 0DJ9,
which needs both, belongs in a module of its own.

## References

* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 08HZ](https://stacks.math.columbia.edu/tag/08HZ)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry RingedSpaceModuleAdjunction
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace Stacks.Cohomology.DerivedBaseChange

attribute [local instance] HasDerivedCategory.standard

/-! ### The mate of an invertible two-square, across adjunctions with invertible counit -/

section Abstract

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'}
  {H : C ⥤ C'} {I : C' ⥤ C} {J : D ⥤ D'} {V : D' ⥤ D}

end Abstract

/-! ### Derived pullback along an open immersion, read as a right derived functor -/

section OpenImmersion

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

end OpenImmersion

section Localization

/-! ### Stacks 08FE for the canonical derived pushforwards and pullbacks -/

/-! ### The base-change map of Stacks 08HY as a mate

The four steps below each unfold exactly one definition.  They are chained in
`derivedBaseChangeMap_eq_mateEquiv_app` and
`derivedBaseChangeMap_eq_derivedBaseChangeSquare_app`; see the implementation notes for why they
are not collapsed into a single `rfl`. -/

section Mates

variable {X' X S' S : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)

end Mates

/-! ### The localization step of Stacks 0DJ9 -/

end Localization

/-! ### The induction of Stacks 08DR, reindexed so that every cover is a cover of a whole space

The induction principle of Stacks 08DR is indexed by the opens of one scheme, while the relative
Mayer–Vietoris triangle of Stacks 08HZ is formed for a cover `U ⊔ V = ⊤` of the *whole* space it
lives over.  The two are reconciled below by indexing the property not by an open of `Y` but by an
arbitrary quasi-compact quasi-separated scheme carrying an open immersion onto that open: at every
stage of the induction the cover is then a cover of the whole source, and Stacks 08HZ applies as it
stands.  This is why no restatement of Stacks 08HZ over an open subspace is needed. -/

section CoverInduction

/-- **The induction of Stacks 08DR in the shape the cover step of Stacks 0DJ9 consumes.**  Let `Y`
be a quasi-compact quasi-separated scheme and let `P` be a property of the schemes carrying a
morphism to `Y`.  If `P Z jZ` holds whenever `Z` is affine and `jZ` an open immersion, and `P Z jZ`
follows for a quasi-compact quasi-separated `Z` with `jZ` an open immersion from `P` on the two
members of a two-open cover of `Z` and on their intersection, then `P Y (𝟙 Y)` holds.

The property is indexed by a scheme together with an open immersion into `Y` rather than by an
open of `Y`, which is exactly what makes the hypothesis `U ⊔ V = ⊤` of
`Stacks.Cohomology.RelativeMayerVietoris.unboundedRelativeMayerVietoris` available at every stage
rather than only at the top one.

Stacks 08DR itself, `Stacks.AlgebraicGeometry.InductionPrinciple.induction_isCompact_open`,
is what does the work; the content here is the reindexing.  It carries no tag: the source
states 08DR, not this repackaging of it. -/
theorem compact_open_immersion_induction_on {Y : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] (P : ∀ Z : Scheme.{u}, (Z ⟶ Y) → Prop)
    (affine : ∀ (Z : Scheme.{u}) [CompactSpace Z] [QuasiSeparatedSpace Z] [IsAffine Z]
      (jZ : Z ⟶ Y) [AlgebraicGeometry.IsOpenImmersion jZ], P Z jZ)
    (cover : ∀ (Z : Scheme.{u}) [CompactSpace Z] [QuasiSeparatedSpace Z]
      (jZ : Z ⟶ Y) [AlgebraicGeometry.IsOpenImmersion jZ] (U V : Z.Opens), U ⊔ V = ⊤ →
      P U.toScheme (U.ι ≫ jZ) → P V.toScheme (V.ι ≫ jZ) →
      P (U ⊓ V).toScheme ((U ⊓ V).ι ≫ jZ) → P Z jZ) :
    P Y (𝟙 Y) := by
  let property : Y.Opens → Prop := fun O =>
    ∀ (Z : Scheme.{u}) [CompactSpace Z] [QuasiSeparatedSpace Z]
      (jZ : Z ⟶ Y) [AlgebraicGeometry.IsOpenImmersion jZ], jZ.opensRange = O → P Z jZ
  have htop : property ⊤ := by
    refine Stacks.AlgebraicGeometry.InductionPrinciple.induction_isCompact_open
      (X := Y) property ?_ ?_ ⊤ isCompact_univ
    · intro O hOaff Z _ _ jZ _ hrange
      have : IsAffine Z := by
        have : IsAffine (⊤ : Z.Opens).toScheme :=
          jZ.isAffineOpen_iff_of_isOpenImmersion.mp
            (by rwa [Scheme.Hom.image_top_eq_opensRange, hrange])
        exact IsAffine.of_isIso Z.topIso.inv
      exact affine Z jZ
    · intro O V hO hVaff hPO hPV hPOV Z _ _ jZ _ hrange
      set first : Z.Opens := jZ ⁻¹ᵁ O with hfirst
      set second : Z.Opens := jZ ⁻¹ᵁ (V : Y.Opens) with hsecond
      have himg₁ : jZ ''ᵁ first = O := by
        simp [hfirst, Scheme.Hom.image_preimage_eq_opensRange_inf, hrange]
      have himg₂ : jZ ''ᵁ second = (V : Y.Opens) := by
        simp [hsecond, Scheme.Hom.image_preimage_eq_opensRange_inf, hrange]
      have hc₁ : IsCompact (first : Set Z) := by
        apply jZ.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
        simpa only [← Scheme.Hom.coe_image, himg₁] using hO
      have hc₂ : IsCompact (second : Set Z) := by
        apply jZ.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
        simpa only [← Scheme.Hom.coe_image, himg₂] using hVaff.isCompact
      have hc₁₂ : IsCompact ((first ⊓ second : Z.Opens) : Set Z) :=
        QuasiSeparatedSpace.inter_isCompact _ _ first.isOpen hc₁ second.isOpen hc₂
      have hcov : first ⊔ second = ⊤ := by
        rw [hfirst, hsecond, ← Scheme.Hom.preimage_sup, ← hrange]
        ext z
        simp [Scheme.Hom.opensRange]
      have : CompactSpace first.toScheme := isCompact_iff_compactSpace.mp hc₁
      have : QuasiSeparatedSpace first.toScheme := quasiSeparatedSpace_of_quasiSeparated first.ι
      have : CompactSpace second.toScheme := isCompact_iff_compactSpace.mp hc₂
      have : QuasiSeparatedSpace second.toScheme := quasiSeparatedSpace_of_quasiSeparated second.ι
      have : CompactSpace (first ⊓ second).toScheme := isCompact_iff_compactSpace.mp hc₁₂
      have : QuasiSeparatedSpace (first ⊓ second).toScheme :=
        quasiSeparatedSpace_of_quasiSeparated (first ⊓ second).ι
      refine cover Z jZ first second hcov ?_ ?_ ?_
      · exact hPO _ (first.ι ≫ jZ) (by simpa [Scheme.Hom.opensRange_comp] using himg₁)
      · exact hPV _ (second.ι ≫ jZ) (by simpa [Scheme.Hom.opensRange_comp] using himg₂)
      · refine hPOV _ ((first ⊓ second).ι ≫ jZ) ?_
        rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
        change jZ ''ᵁ (jZ ⁻¹ᵁ (O ⊓ (V : Y.Opens))) = O ⊓ (V : Y.Opens)
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hrange]
        exact inf_eq_right.mpr (inf_le_left.trans le_sup_left)
  exact htop Y (𝟙 Y) (by simp [Scheme.Hom.opensRange_of_isIso])

end CoverInduction

/-! ### The relative Mayer–Vietoris triangle at the canonical derived pushforwards -/

section MayerVietoris

open CategoryTheory.Pretriangulated TopologicalSpace
open Stacks.Cohomology.RelativeMayerVietoris

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (U : Opens X)

end MayerVietoris

/-! ### Transporting invertibility of the base-change map along a distinguished triangle

This is the two-out-of-three step the cover induction is run with: it reduces invertibility of the
base-change map at one vertex of a distinguished triangle to invertibility at the other two.  It
is obtained without any shift compatibility of the base-change map itself; see the implementation
notes. -/

section Transport

open CategoryTheory.Pretriangulated

variable {X' X S' S : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)

end Transport

end Stacks.Cohomology.DerivedBaseChange

end
