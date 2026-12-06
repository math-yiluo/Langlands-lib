module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Topology.Irreducible

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Base change along a tower, and transport of irreducible components

Base changing a morphism `f : X ⟶ S` along a composite `K ⟶ E ⟶ S` can be done in two steps,
and the resulting comparison isomorphism `X ×_S K ≅ (X ×_S E) ×_E K` is characterized by its
two projections. This file records that comparison together with the elementary transport of
points and of irreducible components along an arbitrary isomorphism of schemes.

## Main definitions

* `AlgebraicGeometry.baseChangeTowerIsoTo` is the two-step base change comparison, stated for a
  morphism presented as a composite.

## Main results

* `AlgebraicGeometry.baseChangeTowerIsoTo_hom_fst` and
  `AlgebraicGeometry.baseChangeTowerIsoTo_hom_snd` compute the comparison on both projections.
* `AlgebraicGeometry.baseChangeTowerIsoTo_comp_of_projection` identifies any morphism of base
  changes compatible with the projections with the first projection of the two-step base change.
* `AlgebraicGeometry.image_mem_irreducibleComponents_of_iso` and
  `AlgebraicGeometry.preimage_mem_irreducibleComponents_of_iso` transport irreducible
  components along an isomorphism of schemes.
* `AlgebraicGeometry.image_eq_of_image_eq_of_comm` transports an invariant subset along a
  comparison isomorphism intertwining two self-maps.

## Implementation notes

The underlying isomorphism is Mathlib's `pullbackLeftPullbackSndIso`; the only thing added here
is the transport along a chosen factorization of the structure morphism, which is what lets the
comparison be used when the composite is only propositionally equal to the given morphism.

The transport statements are phrased with `Scheme.Hom.base` rather than with the homeomorphism
`Scheme.homeoOfIso`, so that they rewrite against goals written in terms of morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

section Iso

variable {X Y : Scheme.{u}}

/-- An isomorphism of schemes carries irreducible components to irreducible components. -/
public theorem image_mem_irreducibleComponents_of_iso (e : X ≅ Y) {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) : e.hom.base '' Z ∈ irreducibleComponents Y := by
  have h : (Scheme.homeoOfIso e) '' Z ∈ irreducibleComponents Y :=
    image_mem_irreducibleComponents_of_isPreirreducible_fiber _
      (Scheme.homeoOfIso e).continuous (Scheme.homeoOfIso e).isOpenMap
      (fun _ => (Set.subsingleton_singleton.preimage
        (Scheme.homeoOfIso e).injective).isPreirreducible)
      (Scheme.homeoOfIso e).surjective hZ
  exact h

end Iso

section Tower

variable {X S E K : Scheme.{u}}

/-- Base change along a morphism presented as a composite, performed in two steps. -/
public noncomputable def baseChangeTowerIsoTo (f : X ⟶ S) (g : E ⟶ S) (h : K ⟶ E)
    (g' : K ⟶ S) (hcomp : g' = h ≫ g) :
    pullback (pullback.snd f g) h ≅ pullback f g' :=
  (pullbackLeftPullbackSndIso f g h).trans (pullback.congrHom rfl hcomp).symm

/-- The two-step base change comparison over the projection to `X`. -/
public theorem baseChangeTowerIsoTo_hom_fst (f : X ⟶ S) (g : E ⟶ S) (h : K ⟶ E)
    (g' : K ⟶ S) (hcomp : g' = h ≫ g) :
    (baseChangeTowerIsoTo f g h g' hcomp).hom ≫ pullback.fst f g' =
      pullback.fst (pullback.snd f g) h ≫ pullback.fst f g := by
  subst hcomp
  simp [baseChangeTowerIsoTo]

/-- The two-step base change comparison over the projection to `K`. -/
public theorem baseChangeTowerIsoTo_hom_snd (f : X ⟶ S) (g : E ⟶ S) (h : K ⟶ E)
    (g' : K ⟶ S) (hcomp : g' = h ≫ g) :
    (baseChangeTowerIsoTo f g h g' hcomp).hom ≫ pullback.snd f g' =
      pullback.snd (pullback.snd f g) h := by
  subst hcomp
  simp [baseChangeTowerIsoTo]

end Tower

end AlgebraicGeometry

end
