# A fixed coset for a Weyl cocycle

`MW.fixedCosets` proves the coset assertion `MW.FixedCosets` used in
`MWRealization`. The argument follows the regular-element construction
of `RegularWeylOfLift` and `RegularWeylReduction`, starting here with a
locally constant Weyl cocycle $w$ for the frame torus $S$. The Weyl
action in `Carries` is measured on `A.T.Target`, the coinvariant target
of the torus.

## Twisting a covering torus

Apply `weylLiftOfFixed fixedWeyl` to the frame. This gives a quasi-split
simply connected group $D$, a Galois-equivariant homomorphism $p$ on
geometric points to the chart group, and a maximal torus $C$ of $D$
whose geometric points are exactly the inverse image of $S$. Choose
$n_\sigma$ in $D$ individually so that $p(n_\sigma)$ normalizes $S$ and induces
$w_\sigma$ on this target.

The proof of `twist_cover` uses `carries_of_lift` to obtain the
corresponding automorphisms $d_\sigma$ of $C_{\bar F}$. Two lifts
of the same Weyl element act identically on $C$ by `same_action`.
In particular $n_{\sigma\tau}$ and $n_\sigma\sigma(n_\tau)$ give
the same action, by Galois compatibility and the cocycle law of $w$.
Evaluating on geometric points gives the descent law for $d$. The
fibre $w^{-1}(1)$ is an open subgroup by local constancy and the
cocycle law. On this subgroup $d$ is the identity by comparison with
the lift $1$. This supplies all the hypotheses of `WeylLift.exists_twist`
without imposing any continuity condition on the chosen lifts.

## A single conjugator

On the resulting twisted torus, `WeylLift.regular_point` gives a
Galois-fixed point whose image $z$ has centralizer contained in $C$.
Descent means $n_\sigma\sigma(z)n_\sigma^{-1}=z$. Hence
`WeylSteinberg.fixed_conjugate` applies to give $g$ such that $gzg^{-1}$
is Galois-fixed. Comparing the two equations shows that
$g^{-1}\sigma(g)n_\sigma^{-1}$ centralizes $z$ and therefore lies in $C$.
Projecting by $p$ shows that $p(g)^{-1}\sigma(p(g))$ acts by $w_\sigma$.
For any original representatives $m_\sigma$ of $w_\sigma$,
`MW.Frame.diff_mem_torus` now gives
$$
p(g)^{-1}\sigma(p(g))m_\sigma^{-1}\in S(\bar F).
$$
Thus the same point $p(g)$ gives the required coset for all $\sigma$.
