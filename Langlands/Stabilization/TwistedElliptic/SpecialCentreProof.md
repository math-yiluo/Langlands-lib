# The centre of the auxiliary group of a special point

`specialCentre` proves `SpecialCentreStatement` in `SpecialPrenormSteps`.
Work over the algebraic closure of a field of characteristic zero. Fix a
point $q\theta^*$ preserving a Borel pair $(B,T)$ and write
$\alpha=\operatorname{Int}(q)\circ\theta^*$. Write $C$ for its full
centralizer, so $C$ is the fixed group of $\alpha$. The four conclusions
are the geometric facts used in Labesse, *Stable twisted trace formula,
elliptic terms*, III.4.4, p. 504. They use II.1.4–5, p. 484 and the last
assertion of II.2.1, p. 486.

## The first three conclusions

By `StableGroupTransport.stable_points_product`, an element of $I_q$ is a
product of a central element in $C$ and an element of $C^\circ$. The
first lies in $T$ by `centerInMaximalTorus`. Both $T$ and $C^\circ$ lie
in $J_q$ by definition, proving $I_q\subseteq J_q$. The inclusion
`stable_le_full` gives $I_q\subseteq C$. The lemma `full_iff` expresses
membership in $C$ in geometric coordinates as the twisted conjugation
equation $b^{-1}q\theta^*(b)=q$.

The third conclusion is `QuasiSplitChart.centerJ_of_commute_I` from
`PreservedPairCentre`. An element of $J_q$ centralizing $I_q$ belongs to
$Z(J_q)$.

## The fixed central elements of the auxiliary group

Take $b\in Z(J_q)\cap C$. It commutes with $C^\circ$, so
`mem_preserved_torus` puts it in $T$. To compare the actions on tori,
choose a conjugator $x$ from the pinned Borel pair to $(B,T)$. Since the
pinned pair is preserved by $\theta^*$ and $(B,T)$ by $\alpha$, the two
conjugators $x$ and $q\theta^*(x)$ take the pinned pair to the same pair.
Their ratio $x^{-1}q\theta^*(x)$ centralizes the pinned torus by
`pair_centralizes`. Consequently the inclusion of the pinned torus
followed by conjugation by $x$ intertwines the pinned torus action with
$\alpha$. This identifies $b$ with a fixed point $t$ in pinned coordinates.

`fixed_torus_in_stable` takes the inverse image of $C^\circ$ in these
coordinates. Every fixed cocharacter maps into $C$ by equivariance and
into its identity component by connectedness of the multiplicative group.
Thus `PinnedFixedCocharacters.correct` provides a point $y$ in the inverse
image for which $t/y$ maps to a central element. Conjugation preserves
centrality. Both $t$ and $y$ map to $C$, so their quotient maps to
$Z(G)\cap C$. Multiplying this central factor by the image of $y$ recovers
$b$, now in $I_q$ by the same product description. This proves the last
conclusion for the actual action of $q\theta^*$ on the preserved torus.
