# The covering of lifts of a prescribed section

Let \(T\) be a topological space, \(R\) a commutative ring and
\(0 \to K_1 \to K_2 \xrightarrow{g} K_3 \to 0\) a short exact sequence of
sheaves of \(R\)-modules on \(T\), given as a short complex `K` with
`K.ShortExact`. Fix a global section \(s \in K_3(T)\) and consider the
étalé space of `sectionLiftPresheaf g s`, the space of germs of local
lifts of \(s\) through \(g\), with its projection to \(T\).

## Declarations

- `sectionLifts_surjective`: the projection is surjective.
- `isCoveringMap_sectionLifts`: if \(T\) is locally connected and \(K_1\) is
  isomorphic to the constant sheaf of a module \(M\), then the projection is a
  covering map.
- `finite_fiber_sectionLifts`: under the same hypotheses and with \(M\)
  finite, every fibre of the projection is finite.

## Proof

Since \(g\) is an epimorphism of sheaves, it is locally surjective. Hence
every point has an open neighbourhood on which \(s\) has a lift. This gives
surjectivity.

For the covering property, choose such a neighbourhood and shrink it to a
connected open \(U\) with a lift \(a\) of \(s|_U\). Translation by \(a\) is a
bijection from \(K_1(U)\) onto the lifts of \(s|_U\). Translation by the germ
of \(a\) at a point \(y \in U\) is a bijection from the stalk of \(K_1\) at
\(y\) onto the stalk lifts of the germ of \(s\). These bijections use
exactness of the sequence after evaluation at \(U\) and after taking stalks;
both functors preserve kernels. Germs commute with the two translations. For
a constant sheaf on a connected open, taking the germ at a point of \(U\) is
bijective (`TopCat.bijective_constantModuleGerm`). Hence taking germs of
lifts on \(U\) is bijective at every point of \(U\). By the criterion
`TopCat.Presheaf.EtaleSpace.isCoveringMap_base`, the projection is then a
covering map.

For finiteness, the stalk of the constant sheaf at \(x\) is the bijective
image of the sections over a connected open neighbourhood. These sections are
locally constant functions to \(M\), hence constant, so the stalk is finite.
The fibre of the étalé space over \(x\) is the stalk of the lift presheaf. By
`sectionLiftFiberEquiv` and translation by one germ of a lift, it embeds into
this stalk.
