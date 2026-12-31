# From lower scalar modes to discrete trace class

`HasLowerFaceModes` asks for `HasPolynomialCorootModes` at each finite
level inside the chosen compact and each standard index missing at least
two simple roots. The bounds may depend on the face and the level.
Only represented discrete eigenrows whose strict subface terms vanish
enter the scalar estimate at that face.

`cuspidalFaceImages.toFamily` relates the finite sets of roots used by
`LowerConstantTermFiltration` to the parabolics of the standard family
associated to the maximal split torus. A subset of the simple roots is
unchanged on intersection with them. Each strictly smaller index is finite
and yields a strictly smaller finite root set. The identity
`constantTerm_eq_familyConstantTerm` thus converts both the image and the
vanishing conditions.

`IsCorootCountingFrame.traceClass` combines two estimates on a single
adapted frame. For maximal faces it uses the sector count from
`CorootCountingFrame`. For each lower face it applies
`HasPolynomialCorootModes.rowSpan` to get polynomial rank of the image
at that level and uses `HasMaximalSectorCount.traceClass_of_lower_images`
to remove the lower vanishing constraints. Both estimates use discrete
trace class for standard Levis with fewer simple roots.

`canonicalTraceClass_of_lower_modes` discharges those Levi hypotheses by
strong induction on the number of simple relative roots over the fixed
field. The intrinsic standard root data of a Levi indexed by $Q$ have
simple root set $Q$, giving the required decrease. In ranks zero and one
there are no lower scalar bounds to check.

This reduction assumes the smoothness, boundary restriction, cuspidal
height section, maximal cutoff integrability and inducing radial statements.
It also requires a compatible compact and a coroot counting frame with the
lower scalar bounds for each group and choice of standard data in the
induction. It does not prove those scalar bounds.
