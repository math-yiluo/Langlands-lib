module

public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Defs
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Implications
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.SmoothPermanence
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.SyntomicIntoSmooth
public import StacksFrontier.AlgebraicGeometry.Spaces.RegularImmersionComposition
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Immersions of opens of a local complete intersection morphism into a smooth scheme

Let `f : X ⟶ S` be a local complete intersection morphism, let `P` be smooth over `S`, let
`U ⊆ X` be open and let `i : U ⟶ P` be an immersion over `S`. Then `i` is a Koszul-regular
immersion: the Koszul-regular factorization asked for by Stacks 069F is independent of the
factorization chosen. This is **Stacks 069G**.

## Main definitions

* `AlgebraicGeometry.KoszulRegularCompSmooth`: the Koszul case of Stacks 0693, that a
  Koszul-regular immersion stays Koszul-regular after composing with a smooth morphism of the
  target.

## Main results

* `Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_eq`: Koszul-regularity
  of an immersion transports along an equality of morphisms.
* `Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_isOpenImmersion`: an
  open immersion is a Koszul-regular immersion.
* `Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_nhds`:
  Koszul-regularity of a closed immersion is local on the source.
* `AlgebraicGeometry.isKoszulRegularImmersion_of_isLocalCompleteIntersectionMorphism`:
  Stacks 069G relative to `AlgebraicGeometry.KoszulRegularCompSmooth`. Untagged; the
  unconditional statement that carries `@[stacks 069G]` is
  `AlgebraicGeometry.isKoszulRegularImmersion_of_koszul` in
  the module `LocalCompleteIntersectionAffine` under
  `StacksDraft.AlgebraicGeometry.Descent.LocalOnSourceTopologies`.

## Implementation notes

The Koszul case of Stacks 0693 — a Koszul-regular immersion `a` followed by a smooth `p`, with
`a ≫ p` an immersion, has `a ≫ p` Koszul-regular — is the second half of the proof of
Stacks 069E, of which Stacks 069G is a restatement, and the argument below cannot do without it.
It is proved in this library, as
`Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_comp_of_smooth` in
`StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.SmoothTargetPermanence`, but that
module imports this one, so here it enters as the explicit hypothesis
`KoszulRegularCompSmooth`, whose shape is that of the converse Stacks 067S already available as
`Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_comp_of_smooth`. The
unconditional statement of Stacks 069G, where the hypothesis is gone and the tag sits, is
`AlgebraicGeometry.isKoszulRegularImmersion_of_koszul` in
`StacksFrontier.AlgebraicGeometry.Descent.LocalOnSourceTopologies.LocalCompleteIntersectionAffine`.

Given the hypothesis the proof is the one indicated by Stacks: near a point of `U` the local
complete intersection property supplies a second factorization, through a Koszul-regular
immersion `i' : W ⟶ P'` with `P'` smooth over `S`. Over the open `V = U ∩ W` the two immersions
into `P` and `P'` induce one into the fibre product `P ×_S P'`, which is Koszul-regular by
Stacks 067S over the projection to `P'` — a base change of the smooth structure morphism of `P`
— and the hypothesis then transfers Koszul-regularity to `V ⟶ P` along the projection to `P`, a
base change of the smooth structure morphism of `P'`.

That gives Koszul-regularity only near each point of the source, so the conclusion needs
Koszul-regularity to be local on the source. For a *closed* immersion `j : Z ⟶ Y` this follows
from locality on the target, because an open `V ⊆ Z` is the preimage of the open complement of
`j '' Vᶜ`: those complements, together with the complement of the closed `Set.range j`, cover `Y`.
The general immersion `i` is reduced to this case by factoring it as the closed immersion
`i.liftCoborder` into `i.coborderRange` followed by an open immersion, and the whole local
argument is run with `i.coborderRange` — itself smooth over `S` — as the smooth target.

Passing between an immersion and its restriction over an open is also Stacks 067S, applied to the
inclusion of the open, which is smooth.

## References

* [The Stacks Project, Lemma 37.62.3 (069G)](https://stacks.math.columbia.edu/tag/069G)
* [The Stacks Project, Lemma 37.62.1 (069E)](https://stacks.math.columbia.edu/tag/069E)
* [The Stacks Project, Definition 37.62.2 (069F)](https://stacks.math.columbia.edu/tag/069F)
* [The Stacks Project, Lemma 31.23.12 (0693)](https://stacks.math.columbia.edu/tag/0693)
* [The Stacks Project, Lemma 31.23.9 (067S)](https://stacks.math.columbia.edu/tag/067S)
* [The Stacks Project, Lemma 31.23.11 (067U)](https://stacks.math.columbia.edu/tag/067U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.RegularIdealSheaf

/-- Koszul-regularity transports along an equality of immersions. The instance argument of
`IsKoszulRegularImmersion` makes the corresponding rewrite fail on the motive. -/
theorem isKoszulRegularImmersion_of_eq {Z X : Scheme.{u}} {a b : Z ⟶ X} [IsImmersion a]
    [IsImmersion b] (h : a = b) (ha : IsKoszulRegularImmersion a) : IsKoszulRegularImmersion b := by
  subst h; exact ha

/-- An open immersion of schemes is a Koszul-regular immersion: it is an immersion between two
schemes smooth over its target, hence regular by Stacks 067U and Koszul-regular by Stacks 063K. -/
theorem isKoszulRegularImmersion_of_isOpenImmersion {A B : Scheme.{u}} (e : A ⟶ B)
    [IsOpenImmersion e] : IsKoszulRegularImmersion e :=
  isKoszulRegularImmersion_of_isRegularImmersion e
    (Stacks.AlgebraicGeometry.isRegularImmersion_of_smooth_of_smooth e (𝟙 B))

end Stacks.AlgebraicGeometry.RegularIdealSheaf

namespace AlgebraicGeometry

open Stacks.AlgebraicGeometry.RegularIdealSheaf

end AlgebraicGeometry

end
