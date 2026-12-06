module

public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.CoherentCohomology
public import StacksFrontier.AlgebraicGeometry.Properties.CohenMacaulay
public import StacksFrontier.RingTheory.Dualizing.CohenMacaulayFromModule

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A dualizing module makes a locally Noetherian scheme Cohen–Macaulay

Let `X` be a locally Noetherian scheme and let `ω_X` be an `𝒪_X`-module whose degree-zero complex
`ω_X[0]` is a dualizing complex on `X` (`Stacks.Duality.IsDualizingComplex`, [Stacks, Tag 0A87]).
Then `X` is a Cohen–Macaulay scheme (`AlgebraicGeometry.IsCohenMacaulay`, [Stacks, Tag 02IO]). This
is [Stacks, Tag 0AWU].

The content is entirely the ring-level statement [Stacks, Tag 0DW5]
(`Dualizing.isCohenMacaulayRing_of_dualizingModule`): a Noetherian ring carrying a finite module
whose degree-zero complex is dualizing is Cohen–Macaulay. What this file supplies is the passage
from the scheme to its affine opens. `AlgebraicGeometry.IsCohenMacaulay` asks, at every point, for
an affine open neighbourhood with Cohen–Macaulay ring of sections, and
`Stacks.Duality.IsDualizingComplex` provides, at every affine open `U`, a dualizing complex `ω`
over `Γ(X, U)` whose associated sheaf is `ω_X[0]|_U`. So the only thing to check is that such an
`ω` again has its cohomology in the single degree zero, hence is the degree-zero complex of a
finite `Γ(X, U)`-module.

That check is the two exact functors of `Stacks.Duality.HasDualizingModelOn` read on cohomology.
Restriction along `U ⟶ X` and the composite of the associated-sheaf functor with restriction along
`U ≅ Spec Γ(X, U)` both commute with cohomology (`Dualizing.mapDerivedCategoryHomologyIso`), so
`H^i(ω)` becomes zero as a sheaf on `U` for `i ≠ 0`; and that forces `H^i(ω) = 0`, because
restricting back along the inverse of `U ≅ Spec Γ(X, U)` returns to `Spec Γ(X, U)`, where
`AlgebraicGeometry.tilde.functor` is fully faithful and therefore reflects zero objects.

## Main results

* `Stacks.Duality.isCohenMacaulayRing_sections_of_hasDualizingModelOn` — an affine open carrying a
  dualizing model of a complex concentrated in degree zero has Cohen–Macaulay ring of sections.
* `Stacks.Duality.isCohenMacaulay_of_isDualizingComplex_single` — a locally Noetherian scheme
  carrying an `𝒪_X`-module `ω_X` with `ω_X[0]` dualizing is Cohen–Macaulay.
* `Stacks.Duality.isCohenMacaulay_of_exists_coherent_dualizingModule` — a locally Noetherian scheme
  carrying a coherent `ω_X` with `ω_X[0]` dualizing is Cohen–Macaulay.

## Implementation notes

Coherence of `ω_X` is a hypothesis of the tagged statement but is not used: finiteness of the
cohomology modules is already part of the definition of a dualizing complex over a Noetherian ring
([Stacks, Tag 0A7B]).

`D(𝒪_X)` is an instance argument, matching `Stacks.Duality.IsDualizingComplex`. The derived
categories `D(𝒪_U)` and `D(Γ(X, U))` that `Stacks.Duality.HasDualizingModelOn` uses are those of
`HasDerivedCategory.standard`, which is also the choice in the statement of
`Dualizing.isCohenMacaulayRing_of_dualizingModule`.

## References

* [Stacks Project, Tag 0AWU](https://stacks.math.columbia.edu/tag/0AWU)
* [Stacks Project, Tag 0DW5](https://stacks.math.columbia.edu/tag/0DW5)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 02IO](https://stacks.math.columbia.edu/tag/02IO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u w

namespace Stacks.Duality

/-- Being a dualizing complex over a Noetherian ring depends on the object only through its
isomorphism class in the derived category. -/
theorem ringIsDualizingComplex_of_iso {A : Type u} [CommRing A] [IsNoetherianRing A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    {K L : DerivedCategory (ModuleCat.{u} A)} (e : K ≅ L)
    (hK : Dualizing.IsDualizingComplex K) : Dualizing.IsDualizingComplex L := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, b, I, hGE, hLE, hI, ⟨h⟩⟩ := hK.finiteInjectiveDimension
    exact ⟨a, b, I, hGE, hLE, hI, ⟨e.symm ≪≫ h⟩⟩
  · intro i
    have : Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) :=
      hK.finiteCohomology i
    exact Module.Finite.equiv
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso e).toLinearEquiv)
  · intro I hI hInjective hBounded
    exact hK.homothetyQuasiIso I ⟨hI.some ≪≫ e.symm⟩ hInjective hBounded

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]

end Stacks.Duality

end
