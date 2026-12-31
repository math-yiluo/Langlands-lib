# Bounding the geometric orbits of special prenorms

`SpecialSupport.geometric_finite` bounds the number of geometric twisted orbits of special points with a locally everywhere prenorm meeting a compact set $\Omega$ modulo the positive twisted centre. This is an intermediate finiteness result for the special prenorms of Labesse, *Stable twisted trace formula, elliptic terms* (2004), IV.2 and V.3.2.

The theorem `twistedOrbitSeparation` gives finitely many invariant regular functions distinguishing the geometric quasi-semisimple twisted classes in the quasi-split chart. By `specialInvariantValues`, each of these functions has finite image on the indicated special points.

There are finitely many tuples of possible values. The lemma `finite_reps` chooses one representative among the points realizing each attained tuple. Every special point comes from an L-pair and hence preserves a geometric Borel pair. Separation therefore places each such point in the twisted geometric orbit of its tuple's representative.
