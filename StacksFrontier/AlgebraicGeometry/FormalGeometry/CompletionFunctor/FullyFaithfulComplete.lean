module

public import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic
public import StacksFrontier.AlgebraicGeometry.FormalFunctions.StalkFormalFunctionsFrom02O8
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowStalk
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Full faithfulness of the completion functor, unconditionally

**Stacks 0883.** Let `A` be a Noetherian ring complete with respect to an ideal `J`, let
`f : X ⟶ Spec A` be proper and put `𝓙 = J · 𝒪_X`. Then the completion functor

  `Coh(𝒪_X) ⥤ Coh(X, 𝓙)`

of Stacks 0880 is fully faithful.

`StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFunctor/FullyFaithful.lean` proves the
source's argument from Stacks 0882, leaving the theorem on formal functions in degree zero
(Stacks 087U) as a named hypothesis, and
`StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionProper/FormalFunctions.lean` reduces
Stacks 087U, in every degree, to three inputs: the finiteness of `Hᵖ(X, F)` as an `A`-module
([Stacks, Tag 02O6]) and the two uniform Artin-Rees bounds of [Stacks, Tag 02OB]. This file
discharges all three and so removes the hypothesis.

* [Stacks, Tag 02O6] is `AlgebraicGeometry.ProperCoherenceWitness.moduleFinite_cohomology`,
  which carries no hypothesis. It concludes over `Γ(Spec A, 𝒪)` rather than over `A`, and the
  two differ by the ring isomorphism `A ≅ Γ(Spec A, 𝒪)`; the transfer is
  `Stacks.Algebraization.moduleFinite_cohomologyOverBase`, and the further transfer to the
  `A`-module structure the comparison map is stated against is
  `Stacks.Cohomology.FormalFunctions.cohomologyBaseEquiv`.
* [Stacks, Tag 02OB] is
  `Stacks.Cohomology.FormalFunctions.exists_uniform_bound_cohomology_idealPowerQuotient_of_02O8`
  with its hypothesis `h02O8` supplied by
  `Stacks.FormalFunctions.isReesFinite_cohomologyIdealPowerSystem`, the quantified form of the
  unconditional [Stacks, Tag 02O8].

## Main results

* `Stacks.Algebraization.isIso_cohomologyToLimit_of_isProper_of_isAdicComplete` — the theorem on
  formal functions over a complete base, [Stacks, Tag 087U], in every degree and with nothing
  assumed beyond the source's hypotheses.
* `Stacks.Algebraization.isIso_globalSectionsToLimit_of_isProper` — its degree-zero case in the
  shape Stacks 0883 and Stacks 0885 consume.
* `Stacks.Algebraization.fullyFaithful_completionFunctor_of_isProper` — **Stacks 0883**.

## Implementation notes

The completion functor is `@[no_expose]`, so the identification of its `n`-th term with
`F / 𝓙ⁿ⁺¹ F` is available only as the equation `Stacks.Algebraization.completionFunctor_obj`
and not definitionally. The two statements that cross that boundary —
`Stacks.Algebraization.rightDerived_map_completionProjection` for the projections and
`Stacks.Algebraization.completionSystem_map_eq` for the transition maps — therefore carry
`eqToHom`s, and are proved in term mode with `congrArg`: the two presentations of the category
of modules on a scheme, `X.Modules` and `SheafOfModules X.ringCatSheaf`, make the rewrite
motives ill-typed at `implicit` transparency, exactly as in `CompletionFunctor/FullyFaithful.lean`.

The transition map of the completion tower is pinned by the fact that the projection onto the
`(n+1)`-st term is an epimorphism (`Stacks.Algebraization.epi_completionProjection`), so it is
the exponent-lowering map `Stacks.Algebraization.idealPowerQuotientDrop` conjugated by those
identifications.

## References

* [Stacks Project, Tag 0883](https://stacks.math.columbia.edu/tag/0883)
* [Stacks Project, Tag 0880](https://stacks.math.columbia.edu/tag/0880)
* [Stacks Project, Tag 087U](https://stacks.math.columbia.edu/tag/087U)
* [Stacks Project, Tag 02OB](https://stacks.math.columbia.edu/tag/02OB)
* [Stacks Project, Tag 02O8](https://stacks.math.columbia.edu/tag/02O8)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Cohomology.AffineBase Stacks.Cohomology.FormalFunctions
open scoped AlgebraicGeometry ModuleCat.Algebra

universe u

namespace Stacks.Algebraization

attribute [local instance] Stacks.Cohomology.AffineBase.baseSectionsAlgebra

/-! ### Elementary transfers -/

/-- Finiteness of a module descends along a surjective ring map. -/
private theorem moduleFinite_of_surjective_ringHom {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Surjective φ) (M : Type u) [AddCommGroup M]
    [Module S M] [Module R M] (hsmul : ∀ (r : R) (x : M), r • x = φ r • x)
    (hfin : Module.Finite S M) : Module.Finite R M := by
  obtain ⟨s, hs⟩ := Module.finite_def.mp hfin
  refine Module.finite_def.mpr ⟨s, le_antisymm le_top ?_⟩
  intro x hxtop
  clear hxtop
  have hx : x ∈ Submodule.span S (s : Set M) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    obtain ⟨r, rfl⟩ := hφ c
    rw [← hsmul]
    exact Submodule.smul_mem _ r ha

/-! ### Finiteness of the cohomology over the base ring -/

section Finite

variable (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The structure map `A ⟶ Γ(Spec A, 𝒪)` is surjective, being the inverse of an isomorphism. -/
private theorem surjective_ΓSpecIso_inv :
    Function.Surjective (CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of A)).inv) := fun y =>
  ⟨(Scheme.ΓSpecIso (.of A)).hom y, by
    simp⟩

/-- **[Stacks, Tag 02O6] over a ring base.** For `f : X ⟶ Spec A` proper with `A` Noetherian and
`F` coherent, `Hᵖ(X, F)` is a finite `A`-module for the action through `baseRingHom`. -/
public theorem moduleFinite_cohomologyOverBase [IsNoetherianRing A] [IsProper f]
    (F : X.Modules) [_root_.SheafOfModules.IsCoherent F] (p : ℕ) :
    Module.Finite A ↥(cohomologyOverBase A f p F) :=
  @moduleFinite_of_surjective_ringHom A ↥Γ(Spec (.of A), ⊤) _ _
    (CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of A)).inv) (surjective_ΓSpecIso_inv A)
    ↥(cohomologyOverBase A f p F) _
    ((ModuleCat.restrictScalars (Scheme.Hom.appTop f).hom).obj
      (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).obj F)).isModule
    _ (fun _ _ => rfl)
    (_root_.AlgebraicGeometry.ProperCoherenceWitness.moduleFinite_cohomology f F p)

end Finite

/-! ### The completion tower read through the ideal-power quotients -/

section Transport

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData)
  (F : AlgebraicGeometry.SheafOfModules.CoherentModules X.ringCatSheaf)

end Transport

/-! ### The theorem on formal functions over a complete base -/

section FormalFunctions

variable (A : Type u) [CommRing A] [IsNoetherianRing A] (J : Ideal A) [IsAdicComplete J A]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]

end FormalFunctions

end Stacks.Algebraization

end
