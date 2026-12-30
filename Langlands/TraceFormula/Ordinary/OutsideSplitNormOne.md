# The norm-one subgroup of adelic SL₂

For a number field $F$, let $G=\mathrm{SL}_2$ and let $H$ denote the
character logarithm on $G(\mathbb A_F)$. Given `TestCompacts` whose compact
subgroup is maximal compact, `Upper.ambientEquiv` identifies $G(\mathbb A_F)^1$
with $G(\mathbb A_F)$ by the inclusion, as topological groups. The inverse
sends a point to the same point with its membership proof.

The proof computes $H$ on the three factors of `Upper.testChart`.
The antidiagonal matrix with entries $-1,1$ conjugates every diagonal
element to its inverse. Additivity therefore gives $H(m)=-H(m)$, hence
$H(m)=0$ by evaluation at each rational character. On the upper radical,
conjugation by $\operatorname{diag}(2,1/2)$ multiplies the upper entry by
four, taking $u$ to $u^4$. This gives $H(u)=4H(u)$ and again $H(u)=0$.
The vanishing on the compact factor follows from
`characterLog_eq_zero_on_compactSubgroup`. Iwasawa factorization now gives
`log_ambient` and the kernel description of the norm-one subgroup gives
`ambient_mem`.

This is a derived comparison for the induced actions paired with the
outside factors in Arthur, *A stable trace formula I. General expansions*,
§3, (3.7)–(3.10) and Lemma 3.2. It allows an action on the full adelic
ambient group to be expressed on the norm-one group. The inducing torus
has its own norm-one condition, which this comparison leaves unchanged.
