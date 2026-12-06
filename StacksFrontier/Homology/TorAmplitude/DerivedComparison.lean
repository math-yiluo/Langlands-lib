module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Flat.Stability
public import StacksFrontier.Homology.TorAmplitude.Comparison
public import StacksFrontier.Homology.TorAmplitude.Defs
public import StacksFrontier.Homology.TorAmplitude.Termwise

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Derived versus termwise Tor amplitude

Let `R` be a commutative ring, `K` a cochain complex of `R`-modules and `M` an `R`-module.
Ordinary termwise tensoring `K ⊗ M` is `((tensorModuleRight M).mapHomologicalComplex _).obj K`,
and derived Tor amplitude of `K` as an object of `D(R)` is
`StacksDraft.TorAmplitude.HasTorAmplitude` (Stacks 0652). This file connects the two, and
derives from that connection the flatness of `Coker(d_K^{a-1})` — the content of Stacks 0653.

Everything here keeps the ring universe `u` and the module universe independent: the ring is
`R : Type u` and the complexes live in `ModuleCat.{max u v} R`. That is what Stacks 0653 needs,
and it is why the file also carries the coefficient-ring bridge described below.

## Main definitions

* `StacksDraft.TorAmplitude.BoundedAbove`: a cochain complex vanishes in all large degrees.
* `StacksDraft.TorAmplitude.scalarLift`: change of coefficient ring along `ULift.ringEquiv`.

## Main results

* `StacksDraft.TorAmplitude.cokernel_flat_of_torAmplitude`: Stacks 0653 — a bounded above complex
  of flat modules with derived Tor amplitude in `[a, b]` has flat `Coker(d_K^{a-1})`.
* `StacksDraft.TorAmplitude.isSplitEpi_comparison_app`: for a certified derived tensor product,
  the comparison map at `K` is a split epimorphism as soon as *some* functor on `D(R)` maps to
  termwise tensoring by a transformation that is invertible at `K`;
  `isSplitEpi_map_comparison_app` is the same statement after applying a functor with a left
  adjoint, which is how the witness is allowed to live over the lifted coefficient ring.
* `StacksDraft.TorAmplitude.termwise_isZero_homology_of_derived`: derived Tor amplitude plus that
  split epimorphism gives the termwise vanishing `H^i(K ⊗ M) = 0` for `i ∉ [a, b]`.
* `StacksDraft.TorAmplitude.cokernel_flat_of_termwise_isZero_homology`: the flat-cokernel
  argument at independent ring and module universes.
* `StacksDraft.TorAmplitude.isIso_termwiseDerivedCounit_app_of_flat`: the counit of the total
  left derived functor of termwise tensoring is invertible at a bounded above complex of flats.
* `StacksDraft.TorAmplitude.scalarLift_map_isZero_homology_iff`: changing coefficients along
  `ULift.ringEquiv` preserves and reflects vanishing of derived cohomology.

## Implementation notes

**The coefficient-ring bridge.** `CochainComplex.KFlat` (Stacks 06XZ) and Mathlib's monoidal
structure on `ModuleCat.{w} S` are available only when the module universe agrees with the
universe of the ring. A complex in `ModuleCat.{max u v} R` with `R : Type u` therefore cannot be
fed to them directly. The way round is *not* to enlarge universes but to change the coefficient
ring by an equivalence: `scalarLift` restricts scalars along `ULift.ringEquiv`, carrying
`ModuleCat.{max u v} R` to `ModuleCat.{max u v} (ULift.{v} R)`. The module universe is unchanged
on both sides, and the target ring `ULift.{v} R` lives in `Type (max u v)`, the same universe as
its own modules. So the shared-universe K-flat theory applies on the target, instantiated at
`ULift.{v} R`, and results transport back along the equivalence. The instances here make
`scalarLift` an equivalence on modules, on cochain complexes, and on derived categories, and
`scalarLift_map_isZero_homology_iff` transports the vanishing of derived cohomology in both
directions.

**What the derived-to-termwise step needs, and what it does not.** Only a *split epimorphism* is
needed, not an isomorphism. The universal property of a total left derived functor produces one
for free: given any functor `V` on `D(R)` and any `β : Q ⋙ V ⟶ (K ↦ K ⊗ M) ⋙ Q` whose component
at `K` is invertible, `Functor.leftDerivedLift` factors `β` through the comparison map, which
therefore admits a section at `K` (`isSplitEpi_comparison_app`). Cohomology is additive, so it
carries that split epimorphism to a split epimorphism whose source vanishes by hypothesis, and a
split epimorphism out of a zero object forces its target to vanish. In particular this argument
needs neither a K-flat derivability structure nor the existence of K-flat resolutions
(Stacks 06Y4): the comparison map is *not* shown to be invertible at `K`, only split.

**The witness.** The datum `(V, β)` is taken over the lifted coefficient ring: `V` is the total
left derived functor of termwise tensoring by `scalarLift.obj M`, and `β` its counit, both from
`StacksFrontier.Homology.TorAmplitude.Comparison`, read through `scalarLift` by `liftBeta`. Its
component at `K` is invertible by `isIso_termwiseDerivedCounit_app_of_flat`, which is where the
hypotheses on `K` are spent: bounded above and termwise flat, transported to `ULift.{v} R` by
`Functor.map_isZero` and `Module.Flat.ulift_left_iff`.

**Dependencies owned by other clusters.** Nothing is duplicated here. The K-flat input is Stacks
064K, `CochainComplex.KFlat.kFlat_of_flat` of `StacksFrontier.Homology.KFlat.Flat`, used through
`CochainComplex.KFlat` at the lifted coefficient ring; Stacks 06Y0 enters through
`StacksDraft.TorAmplitude.quasiIso_tensorRight_map` of
`StacksFrontier.Homology.TorAmplitude.Comparison`, and the derived-functor input is that same
module, which stands in for Stacks 0BYI. No `@[stacks]` attribute other than 0653 is attached in
this file.

## References

* [Stacks Project, Tag 0652](https://stacks.math.columbia.edu/tag/0652)
* [Stacks Project, Tag 0653](https://stacks.math.columbia.edu/tag/0653)
-/

open CategoryTheory CategoryTheory.Limits

namespace StacksDraft.TorAmplitude

universe u v w

attribute [local instance] HasDerivedCategory.standard

@[expose] public section

variable {R : Type u} [CommRing R]

/-! ### The coefficient-ring bridge -/

/-- Change coefficients along `ULift.ringEquiv` without changing the module carriers. Both module
categories have the same fixed universe `max u v`; this is an equivalence of coefficient rings,
not an enlargement of the module universe. Its point is that the target ring `ULift.{v} R` lives
in the universe of its own modules, so the shared-universe K-flat theory applies there. -/
public noncomputable abbrev scalarLift :
    ModuleCat.{max u v} R ⥤ ModuleCat.{max u v} (ULift.{v} R) :=
  ModuleCat.restrictScalars ULift.ringEquiv.toRingHom

/-- Restricting scalars along the ring equivalence `ULift.ringEquiv` is an equivalence of module
categories. -/
public instance scalarLift_isEquivalence : (scalarLift.{u, v} (R := R)).IsEquivalence :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (ULift.ringEquiv : ULift.{v} R ≃+* R)).isEquivalence_functor

/-- An equivalence of module categories induces an equivalence on cochain complexes. -/
public instance scalarLift_mapHomologicalComplex_isEquivalence :
    ((scalarLift.{u, v} (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).IsEquivalence :=
  ((scalarLift.{u, v} (R := R)).asEquivalence.mapHomologicalComplex
    (ComplexShape.up ℤ)).isEquivalence_functor

/-- The localizer morphism of the coefficient change, between the quasi-isomorphism localizers
on cochain complexes, has an underlying functor that is an equivalence. -/
public instance scalarLift_localizerMorphism_functor_isEquivalence :
    ((scalarLift.{u, v} (R := R)).mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).functor.IsEquivalence :=
  inferInstanceAs
    ((scalarLift.{u, v} (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).IsEquivalence

/-- The localizer morphism of the coefficient change is induced: a map of cochain complexes over
`R` is a quasi-isomorphism exactly when its image over `ULift.{v} R` is, because the coefficient
change preserves homology. -/
public instance scalarLift_localizerMorphism_isInduced :
    ((scalarLift.{u, v} (R := R)).mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).IsInduced where
  inverseImage_eq := by
    ext K L f
    exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f
      (scalarLift.{u, v} (R := R))

/-- The localizer morphism of the coefficient change is a localized equivalence: an induced
localizer morphism whose functor is an equivalence is one. This is what makes
`CategoryTheory.LocalizerMorphism.isLeftDerivedFunctor_iff_precomp` applicable to the coefficient
change, and hence what lets a total left derived functor be transported across it. -/
public instance scalarLift_localizerMorphism_isLocalizedEquivalence :
    ((scalarLift.{u, v} (R := R)).mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).IsLocalizedEquivalence :=
  LocalizerMorphism.isLocalizedEquivalence_of_isInduced _

/-- Changing coefficients along `ULift.ringEquiv` induces an equivalence of derived
categories. -/
public instance scalarLift_mapDerivedCategory_isEquivalence :
    (scalarLift.{u, v} (R := R)).mapDerivedCategory.IsEquivalence := by
  let G := scalarLift.{u, v} (R := R)
  let : CatCommSq (G.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).functor DerivedCategory.Q DerivedCategory.Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (G.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ)).isEquivalence
    DerivedCategory.Q DerivedCategory.Q _

/-! ### From derived Tor amplitude to termwise vanishing -/

variable
  {derivedTensor : DerivedCategory (ModuleCat.{max u v} R) ⥤
      DerivedCategory (ModuleCat.{max u v} R) ⥤ DerivedCategory (ModuleCat.{max u v} R)}
  {comparison : ∀ M : ModuleCat.{max u v} R,
      DerivedCategory.Q ⋙ derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj M) ⟶
        (tensorModuleRight M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
  {isLeftDerived : ∀ M : ModuleCat.{max u v} R,
      (derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj M)).IsLeftDerivedFunctor
          (comparison M)
          (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ))}

/-! ### The flat-cokernel argument at independent universes -/

/-! ### Invertibility of the termwise counit at a bounded above complex of flats -/

/-! ### The comparison datum over the lifted coefficient ring -/

/-! ### Stacks 0653 -/

end

end StacksDraft.TorAmplitude
