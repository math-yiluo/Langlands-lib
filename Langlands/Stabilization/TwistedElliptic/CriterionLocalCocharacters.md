# Cocharacter conditions through completion

The local conditions in `LocalLatticeConditions` concern the action on the
cocharacters of a global torus over a splitting field. This module derives
sufficient tests on tori over the completions. These tests allow a choice of
local tori before the global splitting field is known. They are internal to
the torus argument for the discrepancy in Labesse, *Stable twisted trace
formula, elliptic terms* (2004), IV.2.2, pp. 513–515.

`Adelic.ArchimedeanNorm` is a predicate on a commutative group scheme $S$
over a field $K$. For each finite extension $M/K$ with $M$ algebraically
closed and each nonidentity $K$-automorphism $t$ of $M$, every $t$-invariant
cocharacter of $S_M$ must have the form $y+ty$. At real completions this is
the norm for complex conjugation. At complex completions there is no such
automorphism.

## Comparison and local tests

* `lattice_comparison` starts with $T/F$ split by $E$, an isomorphism
  $T_K \simeq S$, and a common overfield $M$ of $E$ and $K$ over $F$.
  Extension from $E$ to $M$ is bijective on cocharacters since $T_E$ is
  split. The canonical base change comparison and the given isomorphism
  then identify this lattice with that of $S_M$. The composite intertwines
  any two automorphisms of $E/F$ and $M/K$ that agree on $E$.
* `finite_cocharacters` applies this to a finite place with $E/F$ Galois
  and $M$ the completion of $E$ above $K$. A decomposition invariant maps
  to a Galois invariant, which descends to a cocharacter of $S$ by
  `galoisInvariantLattices`. If all such cocharacters vanish, the original
  invariant vanishes.
* `infinite_cocharacters` extends a nonidentity stabilizer element to the
  completion using `infiniteTransport`. The extension fixes $K$ and remains
  nontrivial on the embedded $E$. The place of $E$ is complex, so the
  completion is algebraically closed and finite over $K$. Apply
  `ArchimedeanNorm` to the image of an invariant and pull a preimage under
  the norm back through the lattice isomorphism.
