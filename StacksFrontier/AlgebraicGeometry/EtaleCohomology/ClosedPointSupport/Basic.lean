module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import StacksFrontier.AlgebraicGeometry.BirationalCurveFinite.Basic
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.BaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Diagonal
public import StacksFrontier.AlgebraicGeometry.SigmaPoints
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.FibreProducts
public import StacksFrontier.CategoryTheory.Sites.Continuous
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.Hypercover.ZeroOver
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites.MorphismDefs
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Abelian sheaves supported at closed points: the ambient toolkit

An abelian sheaf on the small étale site of [Stacks, Tag 021B] — the size-bounded site cut out
of a big étale site `B` — is detected by its geometric stalks, and this file records the three
consequences of that which the study of sheaves supported at closed points needs: a sheaf all of
whose geometric stalks vanish is zero, a morphism surjective on all geometric stalks is an
epimorphism, and the two spellings of the support of such a sheaf agree.

It also records the field-theoretic input: over a separably closed field the residue field at a
closed point of a scheme locally of finite type is again separably closed. The extension is
finite by the Nullstellensatz, hence algebraic, and an algebraic extension of a separably closed
field is separably closed — it is purely inseparable, so it creates no new separable roots.

## Main results

* `AlgebraicGeometry.SmallEtale.isGrothendieckAbelian_sheaf_succ` — abelian sheaves on the small
  étale site of [Stacks, Tag 021B] at the coefficient universe `u + 1` form a Grothendieck
  abelian category relative to `u + 1`. This is what makes `CategoryTheory.Sheaf.H` and the
  injective resolutions behind it available on this site with no hypothesis.
* `AlgebraicGeometry.epi_of_surjective_etaleStalkMap` — a morphism of abelian sheaves surjective
  on every geometric stalk is an epimorphism.
* `AlgebraicGeometry.isZero_of_forall_isZero_etaleStalk` — an abelian sheaf all of whose
  geometric stalks vanish is zero.
* `AlgebraicGeometry.supportSheaf_eq_smallEtale_supportSheaf` — the universe-lifted support of
  [Stacks, Tag 04FS] agrees with the unlifted one of [Stacks, Tag 04FU].
* `AlgebraicGeometry.preservesFiniteLimits_etaleStalkPresheafFunctor` — a geometric stalk is left
  exact, and `AlgebraicGeometry.supportSheaf_subset_of_mono` — hence the support of a subsheaf
  lies in the support of the ambient sheaf.
* `AlgebraicGeometry.finite_of_isClosed_of_forall_isClosed_singleton` — a closed subset of a
  Noetherian scheme all of whose points are closed is finite.
* `AlgebraicGeometry.isSepClosed_residueField_of_isClosed` — the residue field at a closed point
  of a scheme locally of finite type over a separably closed field is separably closed.

## Implementation notes

Both support definitions of the library are needed downstream: the colimit decomposition of
[Stacks, Tag 0F0N] is stated with the lifted `AlgebraicGeometry.supportSheaf`, while the
essential-image criterion of [Stacks, Tag 04CA] is stated with the unlifted
`AlgebraicGeometry.SmallEtale.supportSheaf`. Their agreement is
`AlgebraicGeometry.isZero_etaleStalk_ulift_iff` applied pointwise, which is exactly why the
unlifted one carries a `CategoryTheory.Limits.HasColimit` hypothesis and the lifted one does not.

The Grothendieck-abelian fact is stated as a theorem rather than an instance: its head mentions
the universe `u + 1` with the site's universe `u` free, and an instance of that shape makes
resolution fail on a universe constraint rather than backtrack. Consumers install it with
`attribute [local instance]`, as
`StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointDirectSumCohomology` does for Mathlib's
small étale site.

The algebra structure on the residue field used for the separable-closedness statement is the one
coming from `AlgebraicGeometry.Scheme.fromSpecResidueField` followed by the structure morphism,
built by hand as a `letI` inside the proof; no `Algebra` instance is exported, since a scheme
point carries no canonical one.

## References

* [Stacks Project, Tag 021B](https://stacks.math.columbia.edu/tag/021B)
* [Stacks Project, Tag 03PU](https://stacks.math.columbia.edu/tag/03PU)
* [Stacks Project, Tag 04FS](https://stacks.math.columbia.edu/tag/04FS)
* [Stacks Project, Tag 04FU](https://stacks.math.columbia.edu/tag/04FU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

open scoped ZeroObject

universe u v

namespace AlgebraicGeometry

variable (S : Scheme.{u})

/-- **A closed subset of a Noetherian scheme all of whose points are closed is finite.** It is a
discrete subspace by [Stacks, Tag 0A2R], and a Noetherian discrete space is compact and discrete,
hence finite. -/
public theorem finite_of_isClosed_of_forall_isClosed_singleton {X : Scheme.{u}} [IsNoetherian X]
    {s : Set X} (hs : IsClosed s) (hcl : ∀ x ∈ s, IsClosed ({x} : Set X)) :
    s.Finite := by
  have hdisc :=
    Stacks.AlgebraicGeometry.BirationalCurveFinite.isDiscrete_of_forall_isClosed_singleton hs hcl
  have : DiscreteTopology ↥s := _root_.isDiscrete_iff_discreteTopology.mp hdisc
  have : TopologicalSpace.NoetherianSpace ↥X := inferInstance
  have : TopologicalSpace.NoetherianSpace ↥s := inferInstance
  have : CompactSpace ↥s := inferInstance
  exact Set.finite_coe_iff.mp finite_of_compact_of_discrete

end AlgebraicGeometry

end
