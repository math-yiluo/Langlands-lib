# Transport of the Eisenstein sum by an automorphism and character

`EisensteinPullbackStatement` is a pointwise comparison over a number field.
Write $a=\tau^{-1}$ on adelic points. The affine group schemes $P,Q$ have
closed immersions $p,q$ in $G$ with Iwasawa compacts $K,L$. The isomorphism
$e:Q\to P$ satisfies $p\circ e=\tau^{-1}\circ q$, and $a(L)\subseteq K$.
Take any character $\chi:G(\mathbb A)\to S^1$, real parameter $\nu$ for $Q$,
complex parameter $\lambda$ for $P$, and scalar function $v$ on $G(\mathbb A)$.
Set $\lambda_Q=e^*\lambda+i\nu$, $U=\texttt{packetPullback}$ and
$T=\texttt{shiftedSection}$ for these data.

The first part compares the absolute value, the height twist and the
positive right action `parameterRightAction` on functions. It asserts
\[
 |Tv(g)|=|v(ag)|,\qquad (Tv)_{\lambda_Q}=U(v_\lambda),\qquad
 I_Q(\lambda_Q,y)Tv=\chi(ay)\,T(I_P(\lambda,ay)v).
\]
Here $ag$ means $a(g)$. The multiplier comes from evaluating the character
at $a(gy)$. A direct derivation uses $g=q(x)k$ with $k\in L$. Pairing
$e^*\lambda$ with the height of $g$ then gives the pairing of $\lambda$
with the height of $a(g)$. The extra height power at $i\nu$ has absolute
value one and cancels the denominator of $T$.

Assume further that $\chi$ is trivial on $G(F)$ and $v$ is left invariant
under $p(P(F))$. Then $Tv$ is left invariant under $q(Q(F))$. For every $g$
the terms of `eisensteinSeries` for $Tv,\lambda_Q,g$ are summable exactly
when those for $v,\lambda,a(g)$ are summable, and
\[
 E_Q(Tv,\lambda_Q)=U(E_P(v,\lambda)).
\]
Indeed $a$ induces a bijection $Q(F)\backslash G(F)\to P(F)\backslash G(F)$.
The rational invariance and `IsIwasawaCompact.height_rational_mul` remove
the difference between the chosen representatives. The multiplier on
every term at $g$ is the same nonzero number $\chi(a(g))$. This explains
both the summability clause and the equality of unconditional sums, even
with the convention that a nonsummable family has sum zero.

These identities are derived from the definitions in `AdelicEisensteinSeries`,
`AdelicEisensteinRightTranslation` and `ShiftedSection`. They concern the
sum itself. Meromorphic continuation, preservation of the space of inducing
forms and descent to the automorphic quotient require separate arguments.
