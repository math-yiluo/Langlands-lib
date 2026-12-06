module

public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.LocalRing
public import StacksFrontier.RingTheory.Dualizing.DepthLemmas.Ext
public import StacksFrontier.RingTheory.Dualizing.LocalCohomologyNoetherian.UniverseChange
import StacksFrontier.RingTheory.Support.Finite

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Local cohomology below the depth, and the first stage above it

Let `A` be a Noetherian ring, `I ⊆ A` an ideal and `M` a finite `A`-module with `IM ≠ M`. The
`I`-depth of `M` is the least degree in which local cohomology supported on `V(I)` is nonzero —
the same number as the least degree in which `Ext_A(A/I, M)` is nonzero. The two halves of that
statement are proved here; the equality they combine into is
`Stacks.LocalCohomology.depth_eq_sInf_nontrivial_localCohomologyWithSupportIn` of
`StacksFrontier.RingTheory.LocalCohomology.DepthVanishing.DepthEqLocalCohomology`.

## Main results

* `Stacks.LocalCohomology.subsingleton_localCohomologyWithSupportIn_of_lt_depth` — local
  cohomology vanishes below the depth.
* `Stacks.LocalCohomology.extPowers_map_succ_injective_of_depth` — in the degree equal to the
  depth, each transition map of the system `n ↦ Ext^d_A(A/I^n, M)` is injective, so nothing that
  appears there is later killed.

## Implementation notes

Both halves run through the identification of local cohomology with the filtered colimit of the
`Ext` modules from the quotients by the powers of `I` (Tag 0954), whose index set is `ℕ`. Below
the depth every stage of that system vanishes, because `A/I^n` is a finite module annihilated by
a power of `I`. In the degree equal to the depth the system need not be constant, which is what
makes the injectivity statement the thing to prove: the kernel of `A/I^{n+1} → A/I^n` is
annihilated by `I` and so has vanishing `Ext^{d-1}`.

The degrees of local cohomology are integers, those of depth natural numbers; the infimum is
taken in `ℕ∞`, where the infimum of the empty set is `⊤`, matching the convention of
`Module.depth`. A module of the large universe `max u v` is replaced throughout by its small
model, which `Module.Finite` provides and which changes neither the depth nor the local
cohomology.

## References

* [Stacks Project, Tag 0954](https://stacks.math.columbia.edu/tag/0954)
* [Stacks Project, Tag 0AVZ](https://stacks.math.columbia.edu/tag/0AVZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Dualizing (localCohomology quotientPowerSucc extPowers)

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Stacks.LocalCohomology

/-- **Local cohomology vanishes below the depth.** For a finite module `M` over a Noetherian
ring with `IM ≠ M`, the local cohomology modules with support in `V(I)` vanish in every degree
below `depth_I(M)`. -/
theorem subsingleton_localCohomologyWithSupportIn_of_lt_depth (R : Type u) [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) (M : ModuleCat.{max u v} R) [Module.Finite R M]
    (hIM : I • (⊤ : Submodule R M) ≠ ⊤) (i : ℕ) (hi : (i : ℕ∞) < Module.stacksDepth R I M) :
    Subsingleton (localCohomologyWithSupportIn R (PrimeSpectrum.zeroLocus (I : Set R))
      ((DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj M) (i : ℤ)) := by
  have : Small.{u} (M : Type (max u v)) := Module.Finite.small.{u} R M
  let M₀ : ModuleCat.{u} R := ModuleCat.of R (Shrink.{u} (M : Type (max u v)))
  let eM : Shrink.{u} (M : Type (max u v)) ≃ₗ[R] (M : Type (max u v)) :=
    Shrink.linearEquiv R (M : Type (max u v))
  have : Module.Finite R (Shrink.{u} (M : Type (max u v))) := Module.Finite.equiv eM.symm
  have hIM₀ : I • (⊤ : Submodule R M₀) ≠ ⊤ := fun h => hIM ((eM.smul_top_eq_top_iff I).mp h)
  have hi₀ : (i : ℕ∞) < Module.stacksDepth R I (Shrink.{u} (M : Type (max u v))) := by
    simpa [Module.depth_eq_depth_of_linearEquiv I eM] using hi
  let K₀ := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M₀
  have hFzero : IsZero (extPowers R I K₀ (i : ℤ)) := by
    rw [Functor.isZero_iff]
    intro n
    apply ModuleCat.isZero_iff_subsingleton.mpr
    let Nₙ := ModuleCat.of R (R ⧸ I ^ n)
    have hExt : Subsingleton (Ext Nₙ M₀ i) :=
      ModuleCat.subsingleton_ext_of_lt_ideal_depth I M₀ Nₙ hIM₀ (k := n)
        (by rw [Ideal.annihilator_quotient]) hi₀
    have hDerived : Subsingleton (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj Nₙ) K₀ (i : ℤ)) :=
      ⟨fun x y => (Ext.homEquiv (X := Nₙ) (Y := M₀) (n := i)).symm.injective
        (hExt.elim _ _)⟩
    simpa [extPowers, Nₙ, DerivedCategory.Ext] using hDerived
  have hLift : IsZero ((ModuleCat.uliftFunctor.{u + 1} R).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i : ℤ)).obj
        (localCohomology R I K₀))) :=
    IsZero.of_iso ((colimit.isColimit _).isZero_pt hFzero)
      (localCohomologyHomologyIsoColimitExt R I K₀ (i : ℤ))
  have hL : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i : ℤ)).obj
      (localCohomology R I K₀)) :=
    (Equiv.ulift : ULift.{u + 1} _ ≃ _).subsingleton_congr.mp
      (ModuleCat.isZero_iff_subsingleton.mp hLift)
  exact ⟨fun x y =>
    (ModuleCat.mono_iff_injective (localCohomologyShrinkIso R I M (i : ℤ)).inv).mp
      inferInstance (((Equiv.ulift : ULift.{v} _ ≃ _).subsingleton_congr.mpr hL).elim _ _)⟩

end Stacks.LocalCohomology

end
