# Arthur projections on a regular ray

Fix minimal Iwasawa data and a direction $v$ strictly positive on the
simple roots. Write $T(a)=T_0+av$. The predicate `IsArthurProjectionRay`
asks for a family of complete subspaces $S(a)$ of the canonical Hilbert
space with the following properties on $a\ge0$.

* The orthogonal projection $P_a$ realizes Arthur truncation at $T(a)$,
  and all smooth compactly supported tests have trace-class compressions
  to $S(a)$.
* For $a,b\ge0$, if the shift from $T(a)$ to $T(b)$ dominates the loss in
  each fundamental weight under translation by the norm-one factor of
  $g$, then $R(g)S(a)\subseteq S(b)$.

`exists_arthurProjectionRay` constructs such a family for any sufficiently
regular $T_0$. The proof takes the larger threshold from
`TruncationCompression` and `TruncationNesting`. All points of the ray
satisfy both bounds. For convenience the constructed family uses the
initial subspace at negative arguments as well.

The compact action preserves $S(a)$ since compact elements have trivial
central height and the Iwasawa height is right compact invariant.
Applying this also to the inverse and using unitarity gives commutation
with $P_a$. The spaces increase with $a$ since every fundamental weight
is positive on $v$. Consequently `rayTail`, defined by $Q_a x=x-P_a x$,
satisfies for $a,b\ge0$ and $d=\max(a,b)$
\[
  \langle Q_a x,Q_b y\rangle=\langle Q_d x,Q_d y\rangle.
\]
Indeed the deeper tail is orthogonal to both projection ranges.

For maximal compact Iwasawa data `shifted_orthogonality` applies the
uniform linear bound in `TruncationHeightShift`. For each smooth
directional flow $c$ at infinity there is $B\ge0$ such that for all
sufficiently small $t$ and all $x$, the vector $Q_{B|t|}x$ is orthogonal
to both $S(0)$ and $R(\iota_\infty(c(t)))S(0)$. Both spaces lie in
$S(B|t|)$. This conclusion holds independently of spectral or boundary
expansions.
