# Comparing neutral twisted centralizers at the diagonal and under translation

Let $G$ be connected reductive over a number field $F$, let $θ$ be an
$F$-automorphism, and let $p$ belong to $G(F)$. Write $N(p)$ for the identity
component of the group scheme fixed by $\operatorname{Int}(p)\circ θ$.
`OrbitalNeutralComparisonStatement` gives two comparisons at every finite and
real place $v$.

* For the diagonal adelic image of $p$, the local group $N(p_v)$ is isomorphic
  over $F_v$ to the base change of $N(p)$.
* Take a morphism $i\colon I\to G$ of group schemes over $F$ and adelic cosets
  `c`, `c'` for $i$. Suppose `c'` is the right translate of `c` by
  $g\in G(\mathbb A_F)$ and that the two cosets have endpoints $δ,δ'$ for
  the same $θ,p$. Then $N(δ_v)$ and $N(δ'_v)$ are isomorphic over $F_v$.

These are the diagonal and translation parts of
[the local endpoint statement](AdelicEndpointLocalStatement.md), extended to
arbitrary $p$ and, for translation, arbitrary $i$. The first comes from base
change of fixed subgroups and identity components. The second comes from the
endpoint formula $δ'=g^{-1}δθ(g)$, which identifies the local fixed groups by
conjugation. Neither comparison requires quasi-semisimplicity. Existence of
endpoints, local quasi-semisimplicity and comparison of an arbitrary endpoint
with the diagonal at almost all places are separate questions.
