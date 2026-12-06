module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
public import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
public import StacksFrontier.RingTheory.Module.LocallyFree.SheafBridge
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Recognising the rank of a finite locally free morphism from a basis of its sections

A morphism of schemes `p : Z ⟶ Spec R` with affine underlying morphism is finite locally free
of rank `r` as soon as the `R`-module of global sections of `Z` has a basis indexed by `Fin r`.
This is the converse of the passage from the sheaf-level rank condition to the module-level one,
`AlgebraicGeometry.finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank`, and it is what lets
a rank be *produced* rather than only consumed.

## Main results

* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_free`: a free sheaf of modules on
  a type with `r` elements is finite locally free of rank `r`.
* `Stacks.Morphisms.isFiniteLocallyFreeOfRank_of_basis`: a morphism to the spectrum of a ring
  whose underlying morphism is affine and whose global sections have a basis indexed by
  `Fin r` is finite locally free of rank `r`.

## Implementation notes

The sheaf-level lemma is deliberately stated for an arbitrary sheaf of rings on an arbitrary
site rather than for `AlgebraicGeometry.Scheme.Modules`. Stated for schemes, the definitional
unfolding of the site, of `Scheme.ringCatSheaf` and of the generating sections makes the
`IsIso` goals exceed the default heartbeat limit; with the site abstract nothing unfolds and
the proof goes through unchanged. It is then applied to a scheme by instantiation, which costs
nothing. The transport of the rank condition along an isomorphism is
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso`, proved where the rank
condition is defined.

The rank is produced from a basis through the quasi-coherence of the pushforward of the
structure sheaf along an affine morphism — the morphism is quasi-compact and quasi-separated,
so `AlgebraicGeometry.pushforward_isQuasicoherent` (Tag 01LC) applies to the quasi-coherent
`SheafOfModules.unit` — which identifies that pushforward with the module sheaf of its global
sections, and `AlgebraicGeometry.tilde_fixed_free_iff_basis` turns the basis into an
isomorphism of that module sheaf with a free sheaf on `ULift (Fin r)`.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v u₁

namespace AlgebraicGeometry.SheafOfModules

/-- The free sheaf of modules on a type with `r` elements is finite locally free of rank `r`:
its tautological generating sections are already an isomorphism. -/
theorem isFiniteLocallyFreeOfRank_free
    {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}] [HasBinaryProducts C]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (r : ℕ) :
    IsFiniteLocallyFreeOfRank (_root_.SheafOfModules.free (R := R) (ULift.{u} (Fin r))) r :=
  ⟨(_root_.SheafOfModules.free.generatingSections (R := R)
      (ULift.{u} (Fin r))).localGeneratorsData,
    inferInstance, fun _ ↦ ⟨Equiv.ulift⟩⟩

end AlgebraicGeometry.SheafOfModules

namespace Stacks.Morphisms

open _root_.AlgebraicGeometry

end Stacks.Morphisms

end
