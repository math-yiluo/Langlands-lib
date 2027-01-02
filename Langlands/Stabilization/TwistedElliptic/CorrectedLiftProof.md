# Realizing a matching character at a rational marking

`correctedLift` proves `CorrectedLiftStatement`. The main issue is to test
the bracket of the endoscopic character against the original adelic group.
The proof works at the given marking, so its ordinary prenorm pair stays
fixed.

## The two cohomology maps

`continuous_toRational` uses the coinduced group topology on degree-zero
class cohomology. On the defining edge from adelic points the map is
induced by the isomorphism of quotient tori, hence is continuous. On the
ambient complex `mapAmbient` uses the marking's isomorphisms of the
covering torus and the ambient torus. The quotient square of the marking
makes its composition with the rational edge agree with `toRational`
after the quasi-split edge. This is `toRational_ambient`, proved on cocycles
as in the torus alignment calculation in `EndoscopicRestrictionReduction`.

## Bracket and link

Given the representatives of an inner abelianization of $g$,
`hasAmbientAb` uses the chart and notation of `CorrectedLiftGeometry` and
`CorrectedLiftCocycle`. It chooses $e^{-1}(XQ^{-1}P)$ as the rational
covering factor. Projecting $Q$ gives the conjugate of $\pi(P)$ by $t$.
The chart identity on the ambient torus then recovers the original $g$.
The equation `corrected_twist` and descent of $e$ recover the rational
Galois equation. The map of ambient complexes transports the cycle proof
and the class.

The Pontryagin pullback of the matching character therefore has the
prescribed inner bracket by `innerMatches`. Take the endoscopic pair
formed from this character on the original torus. Its descent, geometric
properties, root system and realization give an elliptic endoscopic datum.
Finally `Corrected.Lift.link_exists` takes an equivalent member of the
system, chooses a compatible group isomorphism by `endoscopicEquivalence`,
and uses the stable class of the image of the rational conorm. The class
representative is stably conjugate to that image by the quotient identity.
