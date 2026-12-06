module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Dynamics.Newton
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import StacksFrontier.CategoryTheory.Triangulated.HomotopyLimit
public import StacksFrontier.RingTheory.AdicCompletion.Algebraization
public import StacksFrontier.RingTheory.Etale.Lifting
public import StacksFrontier.RingTheory.Excellent.Basic
public import StacksFrontier.RingTheory.FinitePresentation.ColimitsII.FaithfullyFlatModel
public import StacksFrontier.RingTheory.Flat.BaseChangeAlongFlatAlgebra
public import StacksFrontier.RingTheory.Jacobson.Nullstellensatz
public import StacksFrontier.RingTheory.Spectrum.Prime.Integral
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfPresheavesOfModules.TermFunctorExactness
public import StacksFrontier.RingTheory.Rig.AdicCompletionMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Rig-flatness is a local property of morphisms of Noetherian adic rings

A continuous homomorphism of Noetherian adic topological rings is rig-flat (Stacks 0GGP) when
it is adic, topologically of finite type, and all the maps it induces between completed
principal localizations are naively rig-flat. Stacks 0GGU asserts that this is a *local
property* in the sense of Situation 0CBA, in the Noetherian form of Remark 0ANI: writing a
localization diagram as

```
B ────────→ (B')^
│             │
│ φ           │ φ'
↓             ↓
A ────────→ (A')^
```

with `B → B'` and `A → A'` étale, rig-flatness ascends from `φ` to `φ'`, descends from `φ'` to
`φ` when `A → A'` is faithfully flat, and is preserved by finite products of targets.

Ascent is Stacks 0GGS and descent is Stacks 0GGT; what has to be supplied here is that the
horizontal maps of such a diagram satisfy their hypotheses. That is
`Rig.canonicalMap_facts` — the canonical map to the completion over the base is continuous,
adic, topologically of finite type and flat — together with the input of Stacks 0GGS that is
specific to the étale situation: the reduction `B/I → (B')^/I(B')^` of the source-side
horizontal map modulo an ideal of definition is étale. That reduction is identified with the
reduction `B/I → B'/IB'` of the étale map itself, because the completion over `B` modulo `I` is
`B'/IB'`; this is `Rig.etale_quotientMap_canonicalMap`.

The finite-product axiom rests on the identification of the completed principal localization of
a finite product with the product of the completed principal localizations
(`Rig.exists_completedAway_pi_equiv`), which in turn comes from the corresponding
identifications for principal localizations (`Rig.localizationAwayPiEquiv`), for quotients
(`Rig.quotientPiEquiv`) and for adic completions (`Rig.adicCompletionPiEquiv`).

## Main definitions

* `Rig.reduceCompletionOver` and `Rig.completionOverQuotientEquiv`: the reduction of the
  completion of `A` over `B` modulo an ideal of definition of `B`, and the resulting
  identification of that reduction with `A/IA`.
* `Rig.adicCompletionCongr`: the isomorphism of adic completions induced by an isomorphism
  matching the ideals.
* `Rig.localizationAwayPiEquiv`, `Rig.quotientPiEquiv`, `Rig.quotientPiPowEquiv`,
  `Rig.adicCompletionPiEquiv`: a finite product of rings commutes with principal localization,
  with quotients, and with adic completion.

## Main results

* `Rig.rigFlat_isLocalNoetherian`: **Stacks 0GGU**.
* `Rig.rigFlat_localizationPreserves`, `Rig.rigFlat_faithfullyFlatDescent`,
  `Rig.rigFlat_finiteProductPreserves`: the three axioms separately.
* `Rig.etale_quotientMap_canonicalMap`: the reduction of the canonical map of an étale
  localization diagram modulo an ideal of definition is étale.
* `Rig.canonicalMap_facts`: the canonical map to the completion over the base is continuous,
  adic, topologically of finite type and flat.
* `Rig.exists_completedAway_pi_equiv`: the completed principal localization of a finite product
  is the product of the completed principal localizations.

## Implementation notes

The three axioms are stated against the subcategory `TopologicalRing.IsNoetherianAdic` of
Noetherian adic topological rings, which is the subcategory appearing in Remark 0ANI; the
corresponding membership condition of Situation 0ANH, a finitely generated ideal defining the
topology, is supplied by `Rig.exists_fg_isAdic_of_isAdicRing` wherever the locality of adicness
and topological finite type is invoked.

## References

* [Stacks Project, Tag 0GGU](https://stacks.math.columbia.edu/tag/0GGU)
* [Stacks Project, Tag 0GGS](https://stacks.math.columbia.edu/tag/0GGS)
* [Stacks Project, Tag 0GGT](https://stacks.math.columbia.edu/tag/0GGT)
* [Stacks Project, Tag 0CBA](https://stacks.math.columbia.edu/tag/0CBA)
* [Stacks Project, Tag 0ANI](https://stacks.math.columbia.edu/tag/0ANI)
-/

@[expose] public section

universe u

namespace Rig

section EtaleQuotient

variable {B A : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [IsNoetherianRing B] [CommRing A] (f : B →+* A)
  {I : Ideal B} (hIadic : _root_.IsAdic I)

end EtaleQuotient

section CanonicalMap

end CanonicalMap

section Local

section Pi

/-! ### Finite products -/

/-- An isomorphism of rings matching two ideals induces an isomorphism of the adic
completions. -/
noncomputable def adicCompletionCongr {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (J : Ideal S) (h : I.map e.toRingHom = J) :
    AdicCompletion I R ≃+* AdicCompletion J S := by
  have hs : J.map e.symm.toRingHom = I := by
    rw [← h, Ideal.map_map]
    simp
  refine RingEquiv.ofRingHom (adicCompletionMap e.toRingHom I J h.le)
    (adicCompletionMap e.symm.toRingHom J I hs.le) ?_ ?_
  · rw [adicCompletionMap_comp _ _ _ _ _ _ _ (by simp)]
    simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.comp_symm] using
      adicCompletionMap_id J (by simp)
  · rw [adicCompletionMap_comp _ _ _ _ _ _ _ (by simp)]
    simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.symm_comp] using
      adicCompletionMap_id I (by simp)

namespace RingHom

end RingHom

end Pi

end Local

end Rig

end
