module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
public import StacksFrontier.Algebra.Module.ProjResComplexFlat
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Topology.Sheaves.Points
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatCriterion
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkAdditive
public import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeStalk
public import StacksFrontier.CategoryTheory.Sites.Cohomology.TorAmplitude.FlatRepresentative
public import StacksFrontier.Homology.TensorComplex.TensorUnitIso
public import StacksFrontier.Homology.TorAmplitude.CompositionCanonical
public import StacksFrontier.Homology.TorAmplitude.DerivedComparison
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.TorAmplitudeStalkwise
public import StacksFrontier.AlgebraicGeometry.RingedSpace.KFlatResolution
public import StacksFrontier.Homology.TorAmplitude.CanonicalCertificate
public import StacksFrontier.Homology.TorAmplitude.ProjectiveResolutionModel
public import StacksFrontier.Topology.Sheaves.Cohomology.KFlat.TildeStalkKFlat
public import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.LocalTorAmplitude
public import StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.Restriction
import Mathlib.Tactic.CrossRefAttribute
import all StacksFrontier.Homology.TorAmplitude.CanonicalCertificate
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Relative Tor amplitude on affine schemes

Let `f : X = Spec A ⟶ S = Spec R` be the morphism of affine schemes corresponding to a ring map
`R → A`, let `M^•` be a complex of `A`-modules and let `E` be the associated object of `D(𝒪_X)`.
Stacks 0DHY compares the Tor amplitude of `E` over `f^{-1}𝒪_S` with the Tor amplitude of `M^•`
over `R`. Its proof reduces the sheaf side to the stalks by Stacks 09U9, identifies the stalk of
`f^{-1}𝒪_S` at a point `q ∈ Spec A` with `R_p` for `p = q ∩ R` and the stalk of `E` with `M^•_q`,
and globalises over the primes of `A` by Stacks 0B67.

This file carries the geometric setting of Stacks 0DHY — the relative ringed space
`(Spec A, f^{-1}𝒪_{Spec R})`, the structure map `f^{-1}𝒪_{Spec R} ⟶ 𝒪_{Spec A}` and the complex
of `f^{-1}𝒪_{Spec R}`-modules attached to `M^•` — and proves both parts of the comparison.

## Main definitions

* `AlgebraicGeometry.AffineRelativeTorAmplitude.relativeRingedSpace` is the ringed space
  `(Spec A, f^{-1}𝒪_{Spec R})`.
* `AlgebraicGeometry.AffineRelativeTorAmplitude.relativeStructureMap` is the canonical
  homomorphism `f^{-1}𝒪_{Spec R} ⟶ 𝒪_{Spec A}`.
* `AlgebraicGeometry.AffineRelativeTorAmplitude.relativeComplex` is the complex of
  `f^{-1}𝒪_{Spec R}`-modules attached to a complex of `A`-modules.
* `derTensorSite` is the derived tensor product of a ringed space, read at the
  universe-general ringed-site interface of Stacks 06YU.
* `relativeStalkIso` identifies the stalk of `f^{-1}𝒪_{Spec R}` at a prime `q` of `A` with the
  localisation `R_{q ∩ R}`.
* `relativePointFiberIso` is the same identification, read at the fibre of the point of the site
  of opens attached to `q`.
* `relativeRingStructureMap` and `relativeStalkStructureMap` are `relativeStructureMap` read for
  the underlying sheaves of rings, and the map it induces on the stalks at a prime `q` of `A`.
* `specStalkRingIso` identifies the `RingCat`-valued stalk of `𝒪_{Spec A}` at a prime `q` with
  the localisation `A_q`.
* `extendScalarsCompRestrictScalarsIso` compares extension of scalars along a ring homomorphism
  with extension of scalars along its composite with a ring isomorphism of the target.
* `tildeStalkRestrictScalarsIso` is Stacks 01HV read over a commutative ring isomorphic to the
  stalk ring, which is the form that composes with the fibre functors.
* `fiberToStalkRingHom` is the ring homomorphism `(f^{-1}𝒪_{Spec R})_q ⟶ 𝒪_{Spec A, q}` along
  which a fibre at a prime `q` of `A` is read.
* `relativeFiberFunctorIso` and `relativeFiberDerivedIso` identify the fibre of `relativeComplex`
  at a prime `q` of `A` with `A_q ⊗_A M^•` read over `R_{q ∩ R}`, degreewise and in the derived
  category.

## Main results

* `hasTorAmplitude_relativeComplex_iff`:
  **part (1) of Stacks 0DHY** — the complex of `f^{-1}𝒪_{Spec R}`-modules attached to `M^•` has
  Tor amplitude in `[a, b]` over `f^{-1}𝒪_{Spec R}` exactly when `M^•`, read as a complex of
  `R`-modules, has Tor amplitude in `[a, b]` over `R`.
* `locallyHasFiniteTorDimension_relativeComplex_iff`:
  **part (2) of Stacks 0DHY** — that complex locally has finite Tor dimension exactly when `M^•`,
  read as a complex of `R`-modules, has finite Tor dimension over `R`.
* `hasTorAmplitudeCanonical_derivedModuleFiber_iff`:
  the two sides of Stacks 0DHY agree at a single prime `q` of `A`.
* `hasTorAmplitudeCanonical_iff_hasTorAmplitude0DJF`:
  for an arbitrary cochain complex of modules over a commutative ring, Tor amplitude at the
  canonical derived tensor product (Stacks 0652) and the projective-resolution Tor amplitude
  (Stacks 0DJF) are the same condition.
* `hasTorAmplitudeCanonical_restrictScalars_iff_forall_isPrime`:
  a complex of `A`-modules has Tor amplitude in `[a, b]` over `R` exactly when its localisation
  at every prime `q` of `A` has Tor amplitude in `[a, b]` over `R_{q ∩ R}`. This is the module
  side of Stacks 0DHY.
* `locallyHasFiniteTorDimension_iff_hasFiniteTorDimension`:
  on a quasi-compact ringed space an object of `D(𝒪_X)` locally has finite Tor dimension exactly
  when it has finite Tor dimension. This is the step by which part (2) of Stacks 0DHY is reduced
  to part (1).
* `hasTorAmplitude_iff_forall_derivedModuleFiber`:
  Stacks 0DJJ at the derived tensor product of Stacks 06YU on a ringed space — Tor amplitude in
  `[a, b]` holds exactly when it holds at the derived fibre at every point of the site of opens.
  This is the sheaf side of Stacks 0DHY.
* `hasTorAmplitude_iff_forall_pointFiber`:
  the same criterion with only the *topological* points of `X` quantified over, those being a
  conservative family of points of the site of opens.
* `inverseImageStalkIso_inv_comp_eq_stalkMap`:
  the stalk map of `f : Spec A ⟶ Spec R` at a prime `q` of `A` factors through the stalk of
  `f^{-1}𝒪_{Spec R}`, the second factor being the stalk map of
  `f^{-1}𝒪_{Spec R} ⟶ 𝒪_{Spec A}`.
* `relativeStalkIso_inv_comp`:
  consequently that stalk map is, through `relativeStalkIso` and `Spec.stalkIso`, the
  localisation map `R_{q ∩ R} ⟶ A_q`.
* `specStalkRingIso_comp_commRingFiberStalkHom_eq_algebraMap`:
  the same identification at the fibre of the point of the site of opens attached to `q` and at
  the `RingCat`-valued stalks the module API uses: the ring homomorphism over which the fibre of
  `E` at `q` is a module is `algebraMap R_{q ∩ R} A_q` for
  `Localization.AtPrime.algebraOfLiesOver`, which is the algebra structure
  `StacksDraft.TorAmplitude.HasTorAmplitudeAt` measures Tor amplitude over.
* `specStalkRingIso_comp_germ_eq_algebraMap`:
  the companion identification on the other side, that the germ map `A ⟶ 𝒪_{Spec A, q}` is
  `algebraMap A A_q`.

## Implementation notes

The sheaf-level Tor-amplitude predicates used here are
`Stacks.Cohomology.TorAmplitude.HasTorAmplitude` and its relatives, whose derived tensor product
is *pinned* to the canonical one of Stacks 06YU on the site of opens; no certificate is
quantified over, so none of the statements below is weakened by a degenerate derived tensor
product.

`derTensorSite` bridges the two derived-tensor-product interfaces. The ringed-site
form of Stacks 0DJJ is phrased for `Stacks.SheafOfModules.DerivedTensorProduct`, whose K-flat
side conditions read `Stacks.SheafOfModules.IsKFlat`, whereas the pinned
`Stacks.Cohomology.TorAmplitude.derTensor` inhabits
`Stacks.DerivedTensor.RingedSite.DerivedTensorProduct`, whose read
`Stacks.SheafOfModules.KFlat.KFlat`. The two predicates are the same condition on the site of
opens of a ringed space, so the whole structure transports field by field with the same
bifunctor, and the Tor-amplitude predicates of the two interfaces are then the same
proposition.

The fibre at a prime `q` of `A` is identified in three steps, each of which is an isomorphism of
functors transported degreewise by `CategoryTheory.NatIso.mapHomologicalComplex` and then to the
derived category by `CategoryTheory.Functor.mapDerivedCategoryFactors`: the fibre at the point of
the site of opens is the stalk (`Opens.moduleFiberStalkFunctorIsoOfCommRing`), the stalk does not
see a restriction of scalars
(`AlgebraicGeometry.SheafOfModules.stalkFunctorRestrictScalarsFunctorIso`), and the stalk of an
associated sheaf is a base change along the germ map (Stacks 01HV).

`tildeStalkRestrictScalarsIso` exists because `Stacks.TildeStalk.tildeStalkFunctorIso` is stated
with the commutativity of the `RingCat`-valued stalk ring seated inside its right-hand side, so
that composing it with a restriction of scalars out of `ModuleCat 𝒪_{Spec A,q}` is not possible
directly. Pushing the base change along a ring isomorphism of the stalk ring by
`extendScalarsCompRestrictScalarsIso` removes the stalk ring from the coefficients of the base
change, and the resulting statement needs no `CommRing` instance on the stalk.

The additivity of `Stacks.sheafModuleFiberOfCommRing` is seated by hand inside
`relativeFiberDerivedIso`, together with the two exactness instances and the resulting
`PreservesZeroMorphisms` instances of the composites. Instance synthesis cannot find them here:
the sheaf argument is `(relativeRingedSpace R A).sheaf`, whose type is spelled `TopCat.Sheaf`
over a carrier that only unfolds at default transparency, so the generic instance does not match
at the transparency instance search uses.

The canonical-versus-projective-resolution bridge is proved for an *arbitrary* complex, not only
a bounded above one: `StacksDraft.TorAmplitude.hasTorAmplitude_iff_hasTorAmplitude0DJF` asks the
complex to be K-flat, bounded above and termwise flat, whereas
`CochainComplex.KFlat.exists_kFlat_resolution` resolves any complex by a K-flat one with no bound,
and at a K-flat complex the comparison field of
`CochainComplex.DerivedTensor.canonicalDerivedTensorProduct` computes the derived tensor product
against the K-flat projective resolution of the module directly.

The two Tor-amplitude conventions used here are not the same spelling: the sheaf-level and the
Stacks 0652 predicates say `i ∉ Set.Icc a b`, while the Stacks 0DJF predicate says
`i < a ∨ b < i`. The translation is done explicitly where the two meet.

## References

* [Stacks Project, Lemma 36.10.4 (Tag 0DHY)](https://stacks.math.columbia.edu/tag/0DHY)
* [Stacks Project, Lemma 20.48.8 (Tag 09U9)](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks Project, Lemma 20.48.9 (Tag 0DJJ)](https://stacks.math.columbia.edu/tag/0DJJ)
* [Stacks Project, Section 20.26 (Tag 06YU)](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Lemma 15.66.11 (Tag 0B67)](https://stacks.math.columbia.edu/tag/0B67)
* [Stacks Project, Definition 20.48.1 (Tag 08CG)](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Definition 15.66.1 (Tag 0652)](https://stacks.math.columbia.edu/tag/0652)
* [Stacks Project, Lemma 15.66.2 (Tag 0DJF)](https://stacks.math.columbia.edu/tag/0DJF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction StrictlyPerfect

universe u

namespace AlgebraicGeometry.AffineRelativeTorAmplitude

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

section ModuleSide

open StacksDraft.TorAmplitude CochainComplex.DerivedTensor CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

variable {S : Type u} [CommRing S]

end ModuleSide

section AtPrimes

open StacksDraft.TorAmplitude

attribute [local instance] HasDerivedCategory.standard

end AtPrimes

section Compact

open Stacks.Cohomology.TorAmplitude
open AlgebraicGeometry.RingedSpace.PseudoCoherence

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] restrictModules_preservesFiniteLimits
  restrictModules_preservesFiniteColimits

variable {X : RingedSpace.{u, u}}

/-- **On a quasi-compact ringed space, locally finite Tor dimension is finite Tor dimension.**
An object of `D(𝒪_X)` whose restriction to each member of some open covering has Tor amplitude in
some interval has Tor amplitude in a single interval on all of `X`.

A finite subcover exists by quasi-compactness, the finitely many intervals are contained in one
interval `[a₀, b₀]`, and Tor amplitude in a fixed interval is local on an open covering. The
converse is that Tor amplitude restricts to an open subspace.

This is the step by which part (2) of Stacks 0DHY — locally finite Tor dimension on
`(Spec A, f^{-1}𝒪_{Spec R})` — is reduced to part (1), the space `Spec A` being quasi-compact. -/
public theorem locallyHasFiniteTorDimension_iff_hasFiniteTorDimension [CompactSpace X.carrier]
    (E : DerivedCategory (OXMod.{u} X)) :
    LocallyHasFiniteTorDimension X E ↔ HasFiniteTorDimension X E := by
  classical
  constructor
  · rintro ⟨I, U, hsup, hfin⟩
    choose a b hab using hfin
    have hc : (Set.univ : Set X.carrier) ⊆ ⋃ i, (U i : Set X.carrier) := fun x _ =>
      Set.mem_iUnion.mpr (Opens.mem_iSup.mp (show x ∈ iSup U by rw [hsup]; trivial))
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun i => (U i : Set X.carrier)) (fun i => (U i).isOpen) hc
    obtain ⟨a₀, ha₀⟩ := (t.finite_toSet.image a).bddBelow
    obtain ⟨b₀, hb₀⟩ := (t.finite_toSet.image b).bddAbove
    refine ⟨a₀, b₀, hasTorAmplitude_of_iSup_eq_top X E a₀ b₀
      (fun i : (t : Set I) => U i.val) ?_ fun i => ?_⟩
    · refine le_antisymm le_top fun x _ => ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
      obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
      exact Opens.mem_iSup.mpr ⟨⟨i, hit⟩, hxi⟩
    · have hlow : a₀ ≤ a i.val := ha₀ ⟨i.val, i.property, rfl⟩
      have hhigh : b i.val ≤ b₀ := hb₀ ⟨i.val, i.property, rfl⟩
      exact fun F j hj => hab i.val F j fun hmem =>
        hj ⟨hlow.trans hmem.1, hmem.2.trans hhigh⟩
  · intro h
    exact ⟨PUnit, fun _ => ⊤, by simp, fun _ => hasFiniteTorDimension_restrictModules ⊤ E h⟩

end Compact

section DerivedTensorBridge

universe d

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u} X)]

-- `HasDerivedCategory` at the spelling of Stacks 06YU: the type is `OXMod X` by `rfl`, but
-- `structureSheafOfRings` is not reducible, so an instance proved at one spelling does not fire
-- at the other.
attribute [local instance] _root_.Stacks.Cohomology.TorAmplitude.hasDerivedCategoryModules

end DerivedTensorBridge

section StalkwiseCriterion

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSpace.{u, u})

end StalkwiseCriterion

section Stalk

end Stalk

section Fibre

open StacksDraft.TorAmplitude

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

end Fibre

section MainStatements

open StacksDraft.TorAmplitude (HasTorAmplitudeCanonical HasFiniteTorDimensionCanonical)
open Stacks.Cohomology.TorAmplitude (LocallyHasFiniteTorDimension)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat
attribute [local instance] Stacks.Cohomology.TorAmplitude.restrictModules_preservesFiniteLimits
  Stacks.Cohomology.TorAmplitude.restrictModules_preservesFiniteColimits

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

end MainStatements

end AlgebraicGeometry.AffineRelativeTorAmplitude

end
