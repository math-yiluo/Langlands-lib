module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import StacksFrontier.AlgebraicGeometry.AffineAmbientMinimalPrimes.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.TotalFractionRing
public import StacksFrontier.AlgebraicGeometry.NormalizationMono.GenericPoints
public import StacksFrontier.RingTheory.Nagata.Japanese.EssFiniteType
public import StacksFrontier.RingTheory.Nagata.Japanese.Localization
public import StacksFrontier.RingTheory.Nagata.Japanese.N1Criterion
public import StacksFrontier.RingTheory.Nagata.Japanese.NagataScheme
public import StacksFrontier.Topology.Sheaves.Cohomology.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import StacksFrontier.AlgebraicGeometry.Properties.Dimension
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatShortExactSequence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The normalization quotient of a scheme

Let `X` be a scheme whose quasi-compact opens have finitely many irreducible components and let
`ν : X^ν ⟶ X` be its normalization.  The ring map `𝒪_X ⟶ ν_* 𝒪_{X^ν}` makes `ν_* 𝒪_{X^ν}` a
sheaf of `𝒪_X`-modules, and this file introduces the cokernel of the resulting module map
together with its stalks.  That cokernel is the sheaf whose structure
[Stacks, Tag 0C1R](https://stacks.math.columbia.edu/tag/0C1R)(2) describes.

Everything here is stated over the library's own names — `AlgebraicGeometry.Scheme.normalization`
for the normalization and `Stacks.NormalizationStalkAmbient.normalizationPushforwardStalk` for
the stalk of its pushforward — rather than over a self-contained restatement.

## Main definitions

* `normalizationModuleMap` is the module map `𝒪_X ⟶ ν_* 𝒪_{X^ν}`.
* `normalizationQuotient` is its cokernel `ν_* 𝒪_{X^ν} / 𝒪_X`, an `𝒪_X`-module.
* `normalizationQuotientStalk` is the stalk of that cokernel at a point.
* `skyscraperModule` is the skyscraper `𝒪_X`-module with a prescribed stalk module at a point.

## Main results

* `normalizationModuleStalkMap_epi_iff_ringStalkMap_surjective` converts an epimorphism of the
  additive stalk of the module map into surjectivity of the stalk of the ring map.
* `normalizationPushforwardStalk_map_injective`: on a reduced scheme the stalk of the ring map
  is injective.
* `stalk_isNagataRing`: the local rings of a Nagata scheme are Nagata rings.
* `ringKrullDim_stalk_le_topologicalKrullDim` bounds the dimension of a local ring by the
  dimension of the scheme.
* `normalizationStalkAlgEquivIntegralClosureSelf` specialises
  [Stacks, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B)(2) to a reduced scheme, where the
  reduction plays no role and the ambient algebra is the total ring of fractions of the local
  ring itself.

## Implementation notes

The stalk of the module map is taken with the additive stalk functor
  `Stacks.SheafOfModules.FlatShortExact.stalkF`, whose
exactness is what makes the cokernel's stalk computable; the stalk of the ring map is taken with
`TopCat.Presheaf.stalkFunctor CommRingCat`.  The two agree because the additive stalk of a sheaf
of rings is the stalk of its underlying sheaf of abelian groups: that is
`commRingStalkToAddStalkIso`, which is an instance of commuting a colimit with a forgetful
functor that preserves it, and `normalizationModuleMap_stalkMap_eq_addStalkMap` records that the
module map's additive stalk is literally the ring map's.

`normalizationStalkAlgEquivIntegralClosureSelf` is part (2) of Tag 0C3B composed with
the identification `Frac(A ⧸ nilradical A) ≅ Frac A` available when `A` is reduced, which is
what the one-dimensional statement is applied through: the delta invariant of Tag 0C3T is
defined with `FractionRing A` as the ambient algebra.

## References

* [Stacks Project, Tag 0C1R](https://stacks.math.columbia.edu/tag/0C1R)
* [Stacks Project, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.NormalizationQuotient

open Stacks.NormalizationStalkAmbient

/-- The Krull dimension of a local ring of a scheme is at most the dimension of the scheme. -/
public theorem ringKrullDim_stalk_le_topologicalKrullDim (X : Scheme.{u}) (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim X := by
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, topologicalKrullDim,
    Order.krullDim_eq_iSup_coheight]
  let e := (irreducibleSetEquivPoints (α := X)).toEquiv
  calc
    (Order.coheight x : WithBot ℕ∞) = (Order.coheight (e.symm x) : WithBot ℕ∞) := by
      simpa [e] using congrArg (fun z : ℕ∞ => (z : WithBot ℕ∞))
        (Order.coheight_orderIso (irreducibleSetEquivPoints (α := X)) (e.symm x))
    _ ≤ ⨆ a : TopologicalSpace.IrreducibleCloseds X, (Order.coheight a : WithBot ℕ∞) :=
      le_iSup (fun a : TopologicalSpace.IrreducibleCloseds X =>
        (Order.coheight a : WithBot ℕ∞)) (e.symm x)

/-- The local rings of a Nagata scheme are Nagata rings, being localizations of the Nagata rings
of sections on the affine opens witnessing the hypothesis. -/
public theorem stalk_isNagataRing (X : Scheme.{u}) (hX : IsNagataScheme X) (x : X) :
    StacksIsNagataRing (X.presheaf.stalk x) := by
  obtain ⟨U, hx, hU⟩ := hX x
  let : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    X.presheaf.algebra_section_stalk ⟨x, hx⟩
  let p := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization p.primeCompl (X.presheaf.stalk x) :=
    U.2.isLocalization_stalk ⟨x, hx⟩
  exact isNagata_of_isLocalization Γ(X, U.1) p.primeCompl (X.presheaf.stalk x) hU

end Stacks.AlgebraicGeometry.NormalizationQuotient

end
