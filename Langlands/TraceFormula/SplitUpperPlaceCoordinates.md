# Split local coordinates and the actual upper places

`SplitUpperPlaceCoordinatesStatement` concerns a finite extension of number
fields, a finite place of the base, and a specified split algebra
isomorphism from its local tensor algebra to `Fin l → Kᵥ`. It gives a
bijection between the places above the base place and the `l` coordinates.
The actual tensor comparison in each upper completion is evaluation at the
corresponding split coordinate followed by the canonical completion
embedding. Each embedding is a continuous algebra isomorphism with
continuous inverse.

Compose the inverse of the supplied split coordinates with the actual
completed tensor comparison. Each upper coordinate is an algebra map from
a finite product of copies of the base completion to a field. A coordinate
idempotent must map to one because the idempotents sum to one. Multiplying
by it identifies the algebra map with the stated evaluation. Surjectivity
of the completed comparison prevents two upper places from using the same
coordinate, and injectivity requires every split coordinate to occur.
Surjectivity onto each upper factor then makes the completion embedding
surjective. Continuity is the completion-map continuity and continuity of
its inverse linear map in the finite-dimensional local-field topology.
