# An absolute bound through Levi descent

In Arthur, *A stable trace formula I. General expansions*, §3, pp. 45–49,
(3.11) gives the measure inside (3.13), and (3.14)–(3.15) regroup the
original spectral side before passage to invariant characters. The
majorants here record the cost of these operations for one radius.

For each test $g$ on an ambient Levi $N$, fix canonical sections $Z(N,g)$.
Let $m_{N,g}(M,K)$ be `CanonicalSections.mass` for $M\le K\le N$ and
write $w(K,M)=|W_0^M|/|W_0^K|$. Define `weightedMass` to be zero if
$K\not\le N$ and otherwise to be

$$B_K(N,g)=\sum_{M\le K}w(K,M)m_{N,g}(M,K).$$

For all the estimates, assume finite profiles at the fixed radius for
every Levi and measurable equality on the representation classes. Take
separated induction parameters with values in finite-dimensional real
normed spaces carrying their Borel σ-algebras. Under these hypotheses
`weighted_integrable` gives integrability of the weighted term times the
coefficient for $K\le N$. In
`weighted_bound` the integral of the norm splits over the finite sum of
measures in (3.11). Each measure scalar has real value equal to the norm
of the corresponding complex Weyl ratio. `induced_bound` applies to
each summand. Outside the overgroups of $K$ the character is extended by
zero.

The well-founded recurrence `invariantMass` is

$$A_K(N,g)=B_K(N,g)+\sum_{R<N} A_K(R,\phi_R^N g),$$

where the tests use the same lifts as the local invariant character.
`invariant_bound` expands the character by its defining subtraction and
applies the integral triangle inequality to the difference and the finite
sum. Integrability of all terms follows from that of the weighted terms
by spectral descent. Induction on $N$ bounds the norm integral for the
invariant character by $A_K(N,g)$.

Finally `expansion_bound` combines the expansion and integrability from
`BlockSections.expansion` with this estimate. For $N=G$ the sum of the
absolute integrals with outer Weyl factors is at most
`totalMass`, namely $\sum_K w(G,K) A_K(G,g)$. No summability of these
majorants as the radius varies is asserted.
