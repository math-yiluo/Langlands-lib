module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp
public import StacksFrontier.AlgebraicGeometry.Schemes.ClosedImmersions.IsomorphismOfClosedSubspaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A closed immersion is determined by its ideal sheaf

A morphism of locally ringed spaces factors through a closed immersion exactly when the ideal
sheaf of that closed immersion dies in its structure sheaf, and the factorization is then
unique. Consequently two closed immersions with the same target and the same ideal sheaf are
uniquely isomorphic over the target.

This is the form of Tags 01HO and 01HP that applies to an arbitrary closed immersion rather
than to the closed subspace `Stacks.ClosedImmersion.closedSubspace` constructed from an ideal
sheaf.

## Main results

* `Stacks.ClosedImmersion.existsUnique_factorization`: the factorization criterion for a closed
  immersion.
* `Stacks.ClosedImmersion.existsUnique_iso_of_idealSheaf_iso`: two closed immersions with
  isomorphic ideal sheaves are uniquely isomorphic over their common target.

## Implementation notes

Both statements are obtained from the closed subspace associated to the ideal sheaf. A closed
immersion is isomorphic over its target to that subspace
(`Stacks.ClosedImmersion.existsUnique_iso_closedSubspace`), and the subspace carries the
factorization criterion `Stacks.ClosedImmersion.factorsThrough_closedSubspace_iff`; transporting
the factorization along the isomorphism gives the criterion for the closed immersion itself.
Uniqueness is not separate work: a closed immersion of locally ringed spaces is a
monomorphism.

For the second statement the two factorizations obtained from the hypothesis are mutually
inverse, again because the two closed immersions are monomorphisms.

## References

* [Stacks Project, Tag 01HO](https://stacks.math.columbia.edu/tag/01HO)
* [Stacks Project, Tag 01HP](https://stacks.math.columbia.edu/tag/01HP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace Stacks.ClosedImmersion

variable {X A B : LocallyRingedSpace.{u}}

/-- **The factorization criterion for a closed immersion.** A morphism `f : A ⟶ X` factors
through a closed immersion `g : B ⟶ X`, uniquely, as soon as the ideal sheaf of `g` dies in the
structure sheaf of `A`. -/
theorem existsUnique_factorization (g : B ⟶ X) [hg : IsClosedImmersion g.toShHom] (f : A ⟶ X)
    (h : kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom g.toShHom)) ≫
        SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toShHom) = 0) :
    ∃! t : A ⟶ B, t ≫ g = f := by
  obtain ⟨e, he, -⟩ := existsUnique_iso_closedSubspace g
  obtain ⟨a, ha⟩ := (factorsThrough_closedSubspace_iff
    (closedSubspace X (idealSheaf g.toShHom) (kernel.ι _) hg.kernel_locallyGenerated) f).2
    ((pullbackIdealMap_eq_zero_iff f _ _).2 h)
  have key : (a ≫ e.inv) ≫ g = f := by
    rw [Category.assoc, (Iso.inv_comp_eq e).2 he.symm]; exact ha
  exact ⟨a ≫ e.inv, key, fun t ht ↦ (cancel_mono g).1 (ht.trans key.symm)⟩

/-- **Two closed immersions with the same ideal sheaf agree.** If the ideal sheaves of two
closed immersions `f : A ⟶ X` and `g : B ⟶ X` are isomorphic compatibly with their inclusions
into `𝒪_X`, then `A` and `B` are uniquely isomorphic over `X`. -/
theorem existsUnique_iso_of_idealSheaf_iso (f : A ⟶ X) (g : B ⟶ X)
    [IsClosedImmersion f.toShHom] [IsClosedImmersion g.toShHom]
    (e : idealSheaf f.toShHom ≅ idealSheaf g.toShHom)
    (he : e.hom ≫ kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom g.toShHom)) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toShHom))) :
    ∃! t : A ≅ B, t.hom ≫ g = f := by
  obtain ⟨u, hu, hu'⟩ := existsUnique_factorization g f (by
    rw [(Iso.eq_inv_comp e).2 he, Category.assoc, kernel.condition, comp_zero])
  obtain ⟨v, hv, -⟩ := existsUnique_factorization f g (by
    rw [← he, Category.assoc, kernel.condition, comp_zero])
  refine ⟨⟨u, v, (cancel_mono f).1 (by rw [Category.assoc, hv, hu, Category.id_comp]),
    (cancel_mono g).1 (by rw [Category.assoc, hu, hv, Category.id_comp])⟩, hu,
    fun t ht ↦ Iso.ext (hu' _ ht)⟩

/-! ### Transport of the ideal sheaf along an isomorphism of the source -/

section Transport

end Transport

end Stacks.ClosedImmersion

end
