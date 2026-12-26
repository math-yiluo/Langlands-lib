# Orbit maps of an inner model on the special space

`SpecialMeasure` normalizes the measure on the special space
\(A=\) `Enlargement.Space` through the orbit maps of an inner model \(B\)
(`Enlargement.Inner`), following Labesse, *Stable twisted trace formula*,
§V.3, p. 526. Write \(I\) for the image of the inner group in the
geometric adelic points of the enlargement \(H\) (`(wideMap P.i).range`),
\(\psi_1\) for `Inner.wide` composed with `extend`, and
\(\operatorname{Stab}(x)=\{g\in B(\mathbb A_F): x\psi_1(g)x^{-1}\in I\}\)
(`Inner.stabilizer`). Points of \(A\) are cosets \(Ix\) all of whose
representatives are admissible. This module turns the orbit map
\(g\mapsto Ix\psi_1(g)\) into a map
\(\operatorname{Stab}(x)\backslash B(\mathbb A_F)\to A\) and builds the
topology of \(A\) from these maps.

## Hypothesis

All results that land in \(A\) take as hypothesis `hD` the first clause
of `Enlargement.Descent`: \(x\) is admissible exactly when its coset is a
point of \(A\). This gives that admissibility depends only on the coset.
Together with `admissible_acts` (module `InnerAction`) it shows that
every representative of \(Ix\psi_1(g)\) is admissible when \(x\) is
(`acts_mem_space`).

## Orbit maps

* `acts_acts`, `acts_one`: \(x\mapsto x\psi_1(g)\) is a right action.
* `mk_acts_eq_iff`: \(Ix\psi_1(g)=Ix\psi_1(h)\) if and only if
  \(\operatorname{Stab}(x)g=\operatorname{Stab}(x)h\), because
  \(x\psi_1(h)\,(x\psi_1(g))^{-1}=x\psi_1(hg^{-1})x^{-1}\).
* `orbitSpace hD hx` is the induced map
  \(\operatorname{Stab}(x)\backslash B(\mathbb A_F)\to A\) for admissible
  \(x\); `orbitSpace_orbitMap` gives its values and
  `orbitSpace_injective` its injectivity, both from `mk_acts_eq_iff`.

## Change of representative

Suppose \(Ix'=Ix\psi_1(h)\), say \(x'=ix\psi_1(h)\) with \(i\in I\).

* `mem_stabilizer_of_mk_eq`:
  \(g\in\operatorname{Stab}(x')\iff hgh^{-1}\in\operatorname{Stab}(x)\).
* `mk_acts_of_mk_eq`: \(Ix'\psi_1(g)=Ix\psi_1(hg)\).
* `mk_eq_acts_inv`: \(Ix=Ix'\psi_1(h^{-1})\), and
  `mk_eq_acts_of_mk_acts_eq` recovers \(Ix'=Ix\psi_1(gg'^{-1})\) from
  \(Ix'\psi_1(g')=Ix\psi_1(g)\).
* `orbitShift` is \(\operatorname{Stab}(x')g\mapsto\operatorname{Stab}(x)hg\),
  well defined by `mem_stabilizer_of_mk_eq`; `orbitSpace_orbitShift`
  says it intertwines the two orbit maps.
* `orbitHomeomorph` makes it a homeomorphism of the quotient spaces, with
  inverse the shift by \(h^{-1}\). Continuity (`continuous_orbitShift`)
  comes from continuity of left multiplication in \(B(\mathbb A_F)\),
  which needs \(B\) affine.

## The orbits partition the space

`range_orbitSpace_eq` shows that the orbits at \(x\) and at \(x'\) have
the same image when \(Ix'=Ix\psi_1(h)\). `range_orbitSpace_eq_of_mem`
deduces that two orbits meeting in a point have the same image, and
`mem_range_orbitSpace_self` that every point of \(A\) lies on the orbit
of each of its representatives.

## Topology

`orbitTopology hD` is the finest topology on \(A\) for which every orbit
map is continuous: the supremum, over admissible \(x\), of the topologies
coinduced by `orbitSpace`. By `isOpen_orbitTopology_iff`, a set is open
exactly when all its preimages are open.

* `isOpenEmbedding_orbitSpace`: every orbit map is an open embedding for
  this topology. It is continuous and injective. For openness, let \(V\)
  be open in the orbit at \(x\) and let \(x'\) be admissible. The preimage of
  the image of \(V\) under the orbit map at \(x'\) is empty if \(x'\) lies
  on another orbit. Otherwise it is the preimage of \(V\) under the
  continuous `orbitShift`.
* `eq_orbitTopology`: conversely, a topology for which every orbit map is
  an open embedding equals `orbitTopology`. An open set is the union of
  the images of its preimages, by `mem_range_orbitSpace_self`.
* `eq_orbitSpace`: a map on an orbit with the values
  \(\operatorname{Stab}(x)g\mapsto Ix\psi_1(g)\) is `orbitSpace`.
  So the open embeddings of `Inner.MeasuredOrbit` are the orbit maps, and
  `topology_eq_of_measures` concludes that a volume satisfying
  `Inner.Measures` for \(Y\) carries the orbit topology of \(Y\).
