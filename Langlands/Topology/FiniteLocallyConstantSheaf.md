# Finite locally constant sheaves of modules and their frame coverings

Let \(T\) be a topological space, \(R\) a commutative ring and \(G\) a sheaf
of \(R\)-modules on \(T\). All declarations are in the namespace
`TopCat.Sheaf`.

## Definitions

- `IsFiniteLocallyConstant G`: every point \(t\) of \(T\) has an open
  neighbourhood \(V\) with an \(R\)-module \(N\) whose underlying set is
  finite and an \(R\)-linear map \(\varphi : N \to G(V)\) such that, for every
  \(y \in V\), the composite of \(\varphi\) with the germ map
  \(G(V) \to G_y\) is bijective. Mathematically this says that the restriction
  of \(G\) to \(V\) is isomorphic to the constant sheaf with value \(N\), by
  the morphism that \(\varphi\) determines. The file uses the germwise form
  and does not prove that equivalence.
- `framePresheaf G M`, for an \(R\)-module \(M\): the presheaf of sets whose
  sections over an open \(U\) are the frames of \(G\) over \(U\) modelled on
  \(M\). A frame is an \(R\)-linear map \(s : M \to G(U)\) whose composite
  with the germ map at every point of \(U\) is bijective. Restriction composes
  \(s\) with the restriction map of \(G\).
- `frameProjection G M`: the projection from the étalé space of
  `framePresheaf G M` (Mathlib's `TopCat.Presheaf.EtaleSpace`) to \(T\).
- `frameAt G M g`: for a germ \(g\) of frames at \(y\), the linear map
  \(M \to G_y\) obtained from a chosen representative \(s\) on an open
  \(U \ni y\), namely \(s\) followed by the germ map at \(y\).

## Results

- `IsFiniteLocallyConstant.pullback`: the ordinary inverse image
  `TopCat.Sheaf.pullback` along any continuous map preserves finite local
  constancy.
- `frameAt_germ`: `frameAt` of the germ of a frame \(s\) on \(U\) at \(y\) is
  \(s\) followed by the germ map at \(y\), so it does not depend on the chosen
  representative. `bijective_frameAt`: it is always bijective.
- `isCoveringMap_frameProjection`: if \(T\) is locally connected, \(G\) is
  finite locally constant and \(M\) has finite underlying set, then the
  projection of germs of frames is a covering map.
- `finite_fiber_frameProjection`: under the same hypotheses every fibre is
  finite.
- `surjective_frameProjection`: if moreover \(T\) is preconnected and there is
  a germ of frames at one point, then the projection is surjective.
- `exists_pullbackFrame`: for every continuous map \(q : Z \to E\) into the
  étalé space \(E\) of frames, with \(f = \mathrm{proj} \circ q\), there is a
  linear map \(\psi : M \to (f^{*}G)(Z)\) whose composite with the germ map at
  every point of \(Z\) is bijective. No hypothesis on \(G\) is needed.
- `nonempty_iso_constantSheaf`: a sheaf \(H\) on \(Z\) with a linear map
  \(\psi : M \to H(Z)\) whose composites with all germ maps are bijective is
  isomorphic to the constant sheaf with value \(M\).
- `exists_trivializing_finiteCovering`: if \(T\) is connected and locally
  connected and \(G\) is finite locally constant, there are an \(R\)-module
  \(M\) with finite underlying set, a space \(E\) and a surjective covering
  map \(\pi : E \to T\) with finite fibres such that, for every continuous map
  \(q : Z \to E\), the ordinary inverse image of \(G\) along \(\pi \circ q\) is
  isomorphic to the constant sheaf with value \(M\) on \(Z\).

The space \(E\) is the bundle of frames of the local system \(G\). Its fibre
over \(y\) is the set of linear bijections \(M \to G_y\), as in the usual
correspondence between locally constant sheaves and covering spaces. The proof
of Théorème 4.4(i) in SGA 4, Tome 3, Exposé XI (printed p. 75, PDF p. 78)
uses that correspondence to compare finite locally constant sheaves with
finite coverings.

## Proof

Let \(V\), \(N\), \(\varphi\) be a local model of \(G\) as in the definition.
On a nonempty preconnected open \(W \subseteq V\), the composite of
\(\varphi\) with restriction to \(W\) is bijective. (Nonemptiness is needed:
the sections over the empty open are zero.) Fix a point \(y \in W\).
Injectivity follows from the germ map at \(y\). For surjectivity, a section
\(s\) of \(W\) gives, at each point, the unique element of \(N\) with the
same germ as \(s\). This function \(W \to N\) is locally constant because
sections with equal germs agree near the point, hence constant on the
preconnected \(W\). Its value at \(y\) maps to \(s\) by
`TopCat.Presheaf.section_ext`. Consequently, on a preconnected open of
\(V\) every germ map at a point of that open is bijective, and the
restriction map from a preconnected open \(W \subseteq V\) to a nonempty
preconnected open \(W' \subseteq W\) is bijective. On a locally connected
space every point therefore has a preconnected open neighbourhood \(U\) with
finite sections, all of whose germ maps are bijective, and whose restriction
maps to nonempty preconnected opens \(W' \subseteq U\) are bijective.

Over such a \(U\), taking germs of frames at any \(y \in U\) is bijective.
Injectivity: two frames with the same germ agree on a preconnected open
neighbourhood of \(y\), and restriction to it is injective. Surjectivity: a
frame \(s\) on \(W \ni y\) is restricted to a preconnected open
neighbourhood \(W' \subseteq W \cap U\) of \(y\) and transported back to \(U\) through the bijective
restriction \(G(U) \to G(W')\). The result is a frame on \(U\) because its
composites with the germ maps at points of \(U\) are composites of
bijections. Mathlib's criterion `TopCat.Presheaf.EtaleSpace.isCoveringMap_base`
then gives the covering property. The fibre over \(x\) is in bijection with
the stalk of frames at \(x\), the bijective image of the finite set of
frames over \(U\). For surjectivity, the set of points with a germ of frames is open and
closed: on a neighbourhood \(U\) as above, a point of \(U\) has a germ of
frames exactly when \(U\) has a frame. It contains the given point, so it is
everything.

For `exists_pullbackFrame`, the point \(q(z)\) is a germ of frames at
\(f(z)\). `frameAt` followed by the stalk isomorphism of the inverse image
(`Langlands.DeligneFormalSpace.inverseImageStalkIso`) gives a bijective linear map
\(a_z : M \to (f^{*}G)_z\). Locally on \(Z\), the map \(q\) lands in the set
of germs of one frame \(s\) on \(U\)
(`TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto`). There \(a\) is
induced by \(s\), pulled back to sections of \(f^{*}G\)
(`TopCat.Sheaf.pullbackOpenSection` and
`TopCat.Sheaf.pullbackOpenSection_germ`). For each
\(m \in M\) the germs \(a_z(m)\) are thus locally represented by sections, and
they glue to a global section of \(f^{*}G\)
(`TopCat.Sheaf.exists_globalSection_of_locally_represented_germs`, module
`Langlands.Topology.OrdinaryPullbackStalk`). Linearity of the
result is checked on germs.

For `nonempty_iso_constantSheaf`, the adjunction between the constant sheaf
functor and global sections (`constantSheafAdj`) turns \(\psi\) into a
morphism \(\chi\) from the constant sheaf to \(H\). On stalks, \(\chi\)
composed with the germ of the constant section map
`Langlands.ModuleSheaf.constantSheafGerm` is the composite of \(\psi\) with
the germ map. That composite is bijective, and
`Langlands.ModuleSheaf.constantSheafGerm_surjective`
shows the first factor is surjective. Hence it is bijective, and so is the
stalk map of \(\chi\). A morphism of sheaves that is an isomorphism on all
stalks is an isomorphism.

`exists_trivializing_finiteCovering` takes \(M = N\) at some point \(t_0\),
the germ of the local model \(\varphi\) as the starting germ for
surjectivity, and combines the results above.
