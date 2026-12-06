module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import StacksFrontier.RingTheory.LocalCohomology.SectionsWithSupport
public import StacksFrontier.RingTheory.LocalCohomology.TorsionColimit
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Local cohomology with arbitrary support as a colimit over closed supports

Let `A` be a commutative ring and `T ⊆ Spec(A)` a subset. Degree-zero sections with support in
`T` are by construction the filtered union of the sections supported in a closed subset
`V(I) ⊆ T`, and this file promotes that union to the derived level: for every object `K` of
`D(A)` the canonical comparison
$$ \operatorname*{colim}_{V(I) \subseteq T} H^i_{V(I)}(K) \longrightarrow H^i_T(K) $$
is an isomorphism, naturally in `K`. This is Tag 0EF1.

The closed subsets of `T` are indexed by the ideals `I` with `V(I) ⊆ T`, ordered by reverse
inclusion, which is a filtered category. Each stage is the total right derived functor of
sections with support in `V(I)`, and the transition maps and the maps to the `T`-stage are
obtained by deriving the literal inclusions of section submodules; their compatibility with the
canonical derived units is what fixes the normalization.

## Main definitions

* `Stacks.LocalCohomology.ClosedSupportIdeal` — the filtered index category of closed subsets
  of `T`.
* `Stacks.LocalCohomology.sectionsWithSupportInInclusion` and
  `Stacks.LocalCohomology.derivedSectionsWithSupportInInclusion` — the inclusion of supported
  sections and its total right derived functor.
* `Stacks.LocalCohomology.closedSupportDiagram` — the diagram of closed-support local
  cohomology, functorial in the derived object.
* `Stacks.LocalCohomology.closedSupportStageComparison` and
  `Stacks.LocalCohomology.closedSupportCocone` — the canonical maps to local cohomology with
  support in `T`.
* `Stacks.LocalCohomology.colimitClosedSupportComparison` — the comparison induced by that
  cocone.

## Main results

* `Stacks.LocalCohomology.colimitClosedSupportComparison_isIso` — the comparison is an
  isomorphism.
* `Stacks.LocalCohomology.isColimitClosedSupportSectionsCocone` — the complexes of
  closed-support sections of a complex have the complex of `T`-supported sections as their
  filtered colimit.
* `Stacks.LocalCohomology.isColimitClosedSupportCoconeOfKInjective` — the stronger statement
  that the canonical cocone *is* a colimit cocone, for a K-injective complex.
* `Stacks.LocalCohomology.localCohomologyWithSupportInIsoOfKInjective` — for a K-injective
  complex, local cohomology with support in `S` is the cohomology of the complex of
  `S`-supported sections.
* `Stacks.LocalCohomology.preservesColimitsOfShape_homologyFunctor_of_exact` — cohomology of
  cochain complexes commutes with colimits of a shape whose colimits are exact (the
  general-shape form of the `ℕ`-indexed
  `Stacks.LocalCohomology.preservesColimitsOfShape_homologyFunctor`).

## Implementation notes

The source argues with a K-injective representative `J` of `K`: there `RH^0_T` is computed by
`H^0_T(J^\bullet) = colim_Z H^0_Z(J^\bullet)`, and filtered colimits being exact, cohomology
passes through the colimit. The formalization follows this literally. The unbounded total right
derived functor is `Stacks.LocalCohomology.derivedSectionsWithSupportIn`, whose canonical unit
`Stacks.LocalCohomology.derivedSectionsWithSupportInUnit` is invertible on a K-injective complex;
the filtered colimit of complexes is checked degreewise, where it is the statement that a section
supported in `T` is supported in the zero locus of its own annihilator; and `H^i` commutes with
the colimit because filtered colimits of modules are exact.

Neither Noetherianity nor stability under specialization is used: the degree-zero sections with
support in `T` are *defined* as the union over the closed subsets of `T`, so the identity
`H^0_T = colim_Z H^0_Z` holds for an arbitrary subset of the spectrum, and the unbounded derived
functor exists for an arbitrary commutative ring because every complex of modules admits a
K-injective resolution. The two hypotheses are therefore carried but unused, as the source's
surrounding section assumes them throughout.

The module universe is `max u v`, matching the folded support-section functor; the index
category lives in the ring's universe `u`, so the exactness of its colimits in
`ModuleCat.{max u v} A` is obtained from AB5 for abelian groups by universe shrinking rather
than from Mathlib's `AB5 (ModuleCat.{u} A)` instance.

## References

* [Stacks Project, Tag 0EF1](https://stacks.math.columbia.edu/tag/0EF1)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard IsFiltered.isConnected

universe u v

namespace Stacks.LocalCohomology

variable (A : Type u) [CommRing A]

section Square

variable {C : Type*} [Category* C]

end Square

section Generic

variable {C : Type*} [Category* C] [Abelian C]

end Generic

section Colimit

variable {A}

end Colimit

section KInjective

variable {A}

/-- Every cochain complex of modules admits a quasi-isomorphism to a K-injective complex. -/
theorem exists_quasiIso_isKInjective_moduleCat (K : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    ∃ (I : CochainComplex (ModuleCat.{max u v} A) ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f := by
  obtain ⟨I, q, hq, hI⟩ := CochainComplex.exists_quasiIso_isKInjective K
  exact ⟨I, q, hI, hq⟩

/-- On a K-injective complex the canonical comparison from supported sections to their total
right derived functor is invertible. -/
instance isIso_derivedSectionsWithSupportInUnit_app (S : Set (PrimeSpectrum A))
    (K : CochainComplex (ModuleCat.{max u v} A) ℤ) [K.IsKInjective] :
    IsIso ((derivedSectionsWithSupportInUnit.{u, v} A S).app
      ((HomotopyCategory.quotient (ModuleCat.{max u v} A) (ComplexShape.up ℤ)).obj K)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    ((sectionsWithSupportInFunctor.{u, v} A S).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh) exists_quasiIso_isKInjective_moduleCat).2
    DerivedCategory.Qh (derivedSectionsWithSupportIn.{u, v} A S)
    (derivedSectionsWithSupportInUnit.{u, v} A S) K inferInstance

end KInjective

section Main

variable {A}

end Main

end Stacks.LocalCohomology
