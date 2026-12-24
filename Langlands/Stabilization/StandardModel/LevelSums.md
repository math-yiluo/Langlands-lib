# The proper and stable sums at a level

`LevelSumsStatement` passes from the individual traces and stable forms to the two lifted sums of `WeylRegrouping` and `EndoscopicRegrouping`. This is a finite reindexing step in Arthur, *The endoscopic classification of representations* (2013), §4.3, pp. 185–187, (4.3.1)–(4.3.2), and §4.4, pp. 191–194, (4.4.1)–(4.4.6). See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, pp. 116–118, (5.4.9)–(5.5.11), and pp. 123–126, (5.6.4)–(5.6.16).

## The proper remainder

At a fixed level `J`, label set `T` and test `f`, the individual traces are `H.proper J f j` from `Global.HeckeSplit`. The index $j$ specifies a rational proper Levi and a regular twisted normalizer class. In `ProperAt`, each triple of a lift, a Levi parameter in its orbit and a regular Weyl element is assigned to such a $j$. The rational Weyl order and the absolute class determinant are identified with $|\Gamma_l|$ and $d(w)$.

For each $j$, `trace` requires a convergent sum of the selected traces over `T` whose value is the sum over the triples assigned to $j$ of

$$
 |M|^{-1}\sum_{k\in M}r_0(w)\varepsilon(w,k)a(w,k).
$$

This is the individual expansion after the lower Levi multiplicity formula and normalization of intertwining operators. These analytic and representation theoretic inputs remain hypotheses. The conclusion is an equality for `H.remainder` itself, including the rational coefficient exactly once. It applies when all regular triples are assigned to **proper** classes. In particular it does not restore an ambient expected trace in rank zero.

## Active endoscopic data

Let $U$ be a finite active set of data, possibly in an infinite index type. `StableAt` assigns each occurrence of a datum and parameter pair over a lift to a datum $e$. It requires the coefficient at this occurrence to equal $1/(\kappa|Z||\mathrm{Out}|)$ and the supplied value at $e$, extended by zero off $U$, to be the sum of

$$
 |\pi_0(H)|^{-1}\sigma(H^0)\varepsilon_y a_y
$$

over its occurrences. Off $U$ this condition asks only for vanishing of the aggregate at each datum. For nonsimple terms the expansion is supplied by the lower stable formula. Simple terms in this expression use the prediction entering the stable remainder.

`Stable` gives the equality of the active weighted sum and the lifted endoscopic sum. For the ordinary use it also treats a distinguished active datum $e_0$ of coefficient one. If its prediction is $m$, apply `StableAt` to `replace value e₀ m`. The resulting expression on the left is

$$
 \sum_{e\in U}\iota_e\,\mathrm{value}(e)-\mathrm{value}(e_0)+m.
$$

Thus no equality of the stable form at the ambient degree with its prediction is assumed. For the twisted use the predictions at all simple data are included in `value` from the outset.
