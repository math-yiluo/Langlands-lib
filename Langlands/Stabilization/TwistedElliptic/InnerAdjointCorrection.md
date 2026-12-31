# The adjoint correction of a stable discrepancy

Let $I\hookrightarrow H$ be the enlarged stable inclusion, $x$ an
admissible representative and $\pi:I\to A$ an adjoint quotient.
`Enlargement.AdjointCorrection` records a cochain $m$ of geometric
adelic points of $I$, a geometric adelic point $w$ of $A$ and a finite
set $s$ of places. Conjugation by the discrepancy of $x$ on the image of
$I$ agrees with conjugation by $m_\sigma$. Outside $s$ we have
\[
 (w\pi(m_\sigma))_p=(\sigma w)_p
\]
for every $\sigma$, with equality over $\overline F\otimes_F F_p$.

`exists_adjointCorrection` starts with `cochain_discrepancy` and writes
that discrepancy as $z_\sigma i(m_\sigma)$ using admissibility. Here
$z_\sigma$ is a constant point from the specified geometric centre.
Taking a fixed inverse on the image of $i$ preserves local constancy.
The centralizer assertion of `enlargementCentre` gives the required
conjugation formula.

For the crossed identity we use the centralizer calculation underlying
`DiscrepancyLevel`. In the defect of the discrepancy, commute
$\sigma z_\tau$ past $i(m_\sigma)$. This expresses the image of the
defect of $m$ as the product of $(z_\sigma\sigma z_\tau)^{-1}$, the
prescribed central defect of the ambient cochain, and $z_{\sigma\tau}$.
All three centralize the stable inclusion on every test scheme. Since
the inclusion is a monomorphism, the defect of $m$ belongs to the
scheme-theoretic centre of $I$ and is killed by $\pi$.

The resulting crossed cocycle has values in a connected reductive group.
Apply `Adelic.crossed_partial_coboundary` and include the infinite places
in the exceptional set. The construction takes place in the adjoint
quotient and imposes no simultaneous lifting condition on $w$.
