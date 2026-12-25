# Proof of the proper and stable sums at a level

The theorem `levelSums` proves `LevelSumsStatement` from the module
`Langlands.Stabilization.StandardModel.LevelSums`, the pair of
`LevelSums.Spectral` and `LevelSums.Stable`. It is the finite reindexing
of Arthur, *The endoscopic classification of representations* (2013),
§4.3, (4.3.1)–(4.3.2), and §4.4, (4.4.1)–(4.4.6), and of Mok, *Endoscopic
classification of representations of quasi-split unitary groups*,
(5.4.9)–(5.5.11) and (5.6.4)–(5.6.16), in the form recorded in
`LevelSums.md`. The proof is finite algebra and uses only the hypotheses
`ProperAt` and `StableAt` of the statement.

## Collecting the weighted occurrences

The private lemma `collect` is the common step. Let $P$ be a finite type of
occurrences, $g : P \to E$ a map to an arbitrary type, $U \subseteq E$ a
finite set and $c, t : E \to \mathbb C$, $a : P \to \mathbb C$. Suppose that
for every $e$

$$
 \mathbf 1_U(e)\,t(e) = \sum_{p\,:\,g(p)=e} a(p).
$$

Then

$$
 \sum_{e\in U} c(e)\,t(e) = \sum_{p\in P} c(g(p))\,a(p).
$$

The proof enlarges $U$ to the finite set $V = U\cup g(P)$ and writes the left
side as $\sum_{e\in V} c(e)\,\mathbf 1_U(e)\,t(e)$. The hypothesis replaces
each value by its fibre sum, the coefficient $c(e)$ moves inside and equals
$c(g(p))$ on the fibre over $e$, and `Finset.sum_fiberwise_of_maps_to` sums
the fibres over $V$.

## The proper remainder

`properSum` proves `LevelSums.Spectral`. By definition `H.remainder J T f`
is the sum over all rational pairs $j$ of
`(H.family.levi j.1).coefficient j.2.val` times the sum over `T` of
`H.proper J f j`. For each $j$, `HasSum.tsum_eq` applied to the field
`trace` of `ProperAt` identifies this sum with the sum of `unweighted r₀ ε a`
over the regular triples assigned to $j$ by `toPair`. Then `collect`, with
$U$ the whole finite set of pairs, gives a sum over the regular triples
$p = (l, x, w)$ of the coefficient at `toPair p` times
`unweighted r₀ ε a w`.

`LeviDatum.coefficient` is $w(M)^{-1}\,|\det(u-1)|^{-1}$. The fields `order`
and `determinant` of `ProperAt` replace $w(M)$ by $|\Gamma_l|$ and the
absolute class determinant by $d(w)$. After the casts to $\mathbb C$ each
term becomes

$$
 |\Gamma_l|^{-1}\,\bigl(d(w)^{-1}\,\mathrm{unweighted}(w)\bigr).
$$

`Fintype.sum_sigma` splits the sum by the lift $l$ and
`Fintype.sum_prod_type` by the class in `Y.Γ l ⧸ Y.stab l` and the regular
Weyl element. The factor $|\Gamma_l|^{-1}$ comes out of the inner sums.

The private lemma `regularRows` turns the sum over the regular Weyl elements
$w$ ($d(w)\neq 0$) of $d(w)^{-1}\,\mathrm{unweighted}(w)$ into the sum over all
$w$ of `WeylRegrouping.row d r₀ ε a w`. It splits the full sum by the
predicate $d(w)\neq 0$ (`Fintype.sum_subtype_add_sum_subtype`). A singular row
vanishes because its first factor is $(0:\mathbb C)^{-1} = 0$. A regular row
is $d(w)^{-1}\,\mathrm{unweighted}(w)$ up to associativity. The result is
`WeylRegrouping.lifted Y d r₀ ε a`.

## The stable sums

`stableSum` proves `LevelSums.Stable`. Its auxiliary step `direct` holds for
an arbitrary value function $v$ with `StableAt U iota v L B σ κ ε a`. Apply
`collect` with the active set $U$, the map `datum`, the coefficients `iota`
and the occurrence values `expected B σ ε a y`. The hypothesis of `collect`
is the field `stable`. `Fintype.sum_prod_type` splits the occurrences
`Pairs L B` into the lifts in $L$ and the dependent pairs.
`Fintype.sum_sigma` splits these into the parameters $y$ and the classes in
`(B y).Out ⧸ (B y).outer`. At each occurrence the field `coefficient`
replaces `iota` by $\kappa^{-1}|Z|^{-1}|\mathrm{Out}|^{-1}$. Unfolding
`expected` gives the summand of `EndoscopicRegrouping.lifted B L σ κ ε a`.

With $v$ = `value` this is the first conjunct. For the second, let
$e_0\in U$ with $\iota(e_0)=1$, let $m\in\mathbb C$, and suppose `StableAt`
for `replace value e₀ m`. By `direct` the lifted sum equals
$\sum_{e\in U}\iota(e)\,\mathrm{replace}(e)$. For each $e$,

$$
 \iota(e)\,\mathrm{replace}(e) = \iota(e)\,\mathrm{value}(e)
 + \begin{cases} m-\mathrm{value}(e_0) & e=e_0,\\ 0 & e\neq e_0,\end{cases}
$$

using $\iota(e_0)=1$ at $e_0$. Since $e_0\in U$, the second sum over $U$ is
$m-\mathrm{value}(e_0)$, and `ring` gives the formula.
