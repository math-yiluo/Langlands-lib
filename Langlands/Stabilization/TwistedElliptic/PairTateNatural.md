# Changing the target of the adelic comparison

Let \(S\xrightarrow{f} T\xrightarrow{v} U\) be morphisms of tori over
a number field. `postMap` is the map of shifted adelic complexes from
\([S\to T]\) to \([S\to U]\) induced by the identity and \(v\).
Suppose the geometric cocharacter cokernels of \(f\) and \(vf\) have
integral presentations with projections \(p:X_*(T)\to M\) and
\(q:X_*(U)\to N\), respectively. Let \(d:M\to N\) be an intertwiner
such that \(qv_*=dp\).

`LatticePresentation.toTorsion_post` proves that the two global
coordinates intertwine `postMap.onH0` and the map on torsion
coinvariants induced by \(d\). This is the naturality required by
`RelativeCentre.DegreeOneSquare` for its change of target torus.

At a common splitting level, a representative \((s,x)\) for the first
pair gives \((s,v_*x)\) for the second by compatibility of postcomposition
with the norm. The map on total cocycles has this formula by `one_map`
since the first cochain stays fixed. Apply `toTorsion_total` on both
sides. Cocharacter extension commutes with postcomposition, so the
resulting equality follows from \(qv_*=dp\) on geometric cocharacters.
Finally, choose a splitting field for \(U\) and apply `exists_total` above
that field to evaluate the formula on any adelic class of the first pair.
