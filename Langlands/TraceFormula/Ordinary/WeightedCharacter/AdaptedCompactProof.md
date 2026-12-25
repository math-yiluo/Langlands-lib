# Choosing a common special compact subgroup

`adaptedCompact` proves `AdaptedCompactStatement` at every universe `u`.
The mathematical setting is Waldspurger, *La formule de Plancherel pour les
groupes p-adiques d'après Harish-Chandra* (2003), I.1, p. 240: a special
maximal compact subgroup \(K\) at a maximal split torus satisfies \(G = PK\)
for the semistandard parabolics \(P\). The proof below follows the Lean
implementation, which assembles results already in the Library.

## The criterion for a fixed compact subgroup

The private theorem `adapted_of_products` proves the last conjunct of the
statement. Let \(K\) be an open subgroup with
`SpecialCompactProperties F i ν K` and `DynamicParabolicProducts K`.

* Factorization. For each cocharacter \(\chi\) of \(G\), the first point
  product equality of `DynamicParabolicProducts K` at \(\chi\) says that
  the set product \(P_\chi(F)\,K\) is all of \(G(F)\). Membership of \(g\)
  in it gives \(g = pk\) with \(p\in P_\chi(F)\) and \(k\in K\). Applying
  this to \(\chi\) and to its inverse cocharacter, whose parabolic is the
  opposite parabolic of \(\chi\), gives the two fields `hPK` and `hOppK`
  of `OppositeCompact`.
* Compactness. The second conjunct of `SpecialCompactProperties`,
  `IsCompactOpenMaximal`, includes compactness of \(K\), which is the field
  `hK`.
* Levi projections. Fix \(\xi\) in the cocharacter lattice of the torus
  embedded by \(i\) and put \(\chi = \xi \circ i\) (in Lean,
  `CommGroupScheme.groupHom ξ ≫ i`). The theorem
  `commonDecomposition_projection_mem_of_specialCompact` says that, for a
  cocharacter \(\zeta\) of the torus whose dynamic centralizer equals that
  of \(\chi\), the projection of \(P_{\zeta\circ i}(F)\cap K\) to that
  common centralizer stays in \(K\). Applying it with \(\zeta=\xi\) gives
  the field `split`. Applying it with \(\zeta=-\xi\) gives `splitOpp`:
  `groupHom_neg_comp_eq_oppositeCocharacter` identifies \((-\xi)\circ i\)
  with the inverse cocharacter of \(\chi\), and
  `Dynamic.centralizer_inverseCocharacter` shows that this inverse has the
  same dynamic centralizer as \(\chi\).

These fields form an `OppositeCompact` for \(\xi\circ i\) whose subgroup is
\(K\) itself. Since \(K\) does not depend on \(\xi\), this proves
`AdaptedAtTorus i K`. The generic cocharacter \(\nu\) enters only through
the hypothesis `SpecialCompactProperties F i ν K`; \(\xi\) is arbitrary and
may lie on walls.

## A common special vertex compact

The private theorem `common_compact` proves the middle conjunct. The
theorem `hasSpecialPacketCompact` supplies an open subgroup \(K\) that is a
special vertex compact (`WeakExpansion.IsSpecialVertexCompact ν hi K`) and
satisfies `ParabolicPointProductFamily i ν K`. The second component of the
product family is `DynamicParabolicProducts K`. Unfolding
`IsSpecialVertexCompact` gives a special apartment vertex \(x\) whose
compact subgroup satisfies `SpecialCompactProperties` and equals \(K\);
rewriting along that equality gives `SpecialCompactProperties F i ν K`.
The criterion then gives `AdaptedAtTorus i K`.

## Arbitrary cocharacters

For the first conjunct, let \(\chi\) be any cocharacter of \(G\). The
proof records the smoothness of the connected reductive group \(G\) as a
local instance. The theorem `cocharacterMaximalSplitTorus` factors
\(\chi\) as \(\xi\circ i\) for a maximal split torus \(i\) and a
cocharacter \(\xi\) of that torus. The torus is split, so
`IsSplitTorus.exists_genericCocharacter` gives a generic cocharacter
\(\nu\). The common compact at \((i,\nu)\) satisfies
`AdaptedAtTorus i K`, and its instance at \(\xi\) is an `OppositeCompact`
for \(\chi\).
