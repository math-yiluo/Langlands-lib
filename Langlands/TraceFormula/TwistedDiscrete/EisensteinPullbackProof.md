# Transport of the Eisenstein sum by an automorphism and character: proof

`Langlands.TraceFormula.TwistedDiscrete.eisensteinPullback` proves
[`EisensteinPullbackStatement`](EisensteinPullbackStatement.md), with the
hypotheses stated there and nothing more: arbitrary functions $v$ and arbitrary
circle-valued characters $\chi$ in the first three assertions, and in the last
three only the additional assumptions that $\chi$ is trivial on $G(F)$ and $v$ is
left invariant under $p(P(F))$. No continuity, automorphy or convergence
assumption enters, and the nonsummable case is covered.

## Notation

Write $a=\tau^{-1}$ on $G(\mathbb A)$ (`AdelicGroupPoints.map F G G τ.inv`),
$H_P$ and $H_Q$ for the Iwasawa heights of $K$ and $L$ (`IsIwasawaCompact.height`),
$m_P(g)^\lambda=\exp\langle\lambda,H_P(g)\rangle$ and
$m_Q(g)^\mu=\exp\langle\mu,H_Q(g)\rangle$ for the height powers
(`IsIwasawaCompact.heightPower`), and
$\lambda_Q=e^*\lambda+i\nu$. By definition (`shiftedSection`, `packetPullback`,
`IsIwasawaCompact.parameterTwistEquiv`), unfolded in the private lemma
`shiftedSection_apply`,
$$
(Tv)(g)=\frac{\chi(ag)\,v(ag)}{m_Q(g)^{i\nu}} .
$$

## The height of $a(g)$

The private lemma `height_map_inv` shows $H_P(a g)=e_*H_Q(g)$, where $e_*$ is
`realCharacterDualMap F Q P e.hom`. Factor $g=q(x)k$ with $x\in Q(\mathbb A)$ and
$k\in L$ (`IsIwasawaCompact.exists_eq`). Functoriality of the adelic-point map
(`map_comp_apply_of_hom`) and $p\circ e=\tau^{-1}\circ q$ give
$a(q(x))=p(e(x))$ (private lemma `map_inv_map_q`), so
$a(g)=p(e(x))\,a(k)$ with $a(k)\in K$ by the hypothesis $a(L)\subseteq K$.
Then `IsIwasawaCompact.height_eq` computes both heights from these
factorizations, and `characterLog_map` gives
$\log_P(e(x))=e_*\log_Q(x)$.

The pairing of a restricted parameter is adjoint to push-forward:
$\langle e^*\lambda,Y\rangle=\langle\lambda,e_*Y\rangle$ (private lemma
`pairing_parameterRestrict`, by induction on pure tensors). Together these give
$m_Q(g)^{e^*\lambda}=m_P(ag)^\lambda$ (`heightPower_parameterRestrict`). The
height power is additive in the parameter (`heightPower_add`), and an imaginary
parameter pairs with a real height to $i$ times a real number
(`complexParameterPairing_imaginaryParameter_eq_mul_I`), so $|m_Q(g)^{i\nu}|=1$
(`norm_heightPower_imaginary`, from `Complex.norm_exp_ofReal_mul_I`).

## The first three assertions

*Absolute value.* Since $|\chi(ag)|=1$ and $|m_Q(g)^{i\nu}|=1$, the formula for
$Tv$ gives $|Tv(g)|=|v(ag)|$.

*Height twist.* The private lemma `parameterTwist_shiftedSection` states, for
every function $v$ and every $g$,
$$
(Tv)(g)\,m_Q(g)^{\lambda_Q}=\chi(ag)\,v(ag)\,m_P(ag)^\lambda .
$$
Indeed $m_Q(g)^{\lambda_Q}=m_P(ag)^\lambda\,m_Q(g)^{i\nu}$ and the factor
$m_Q(g)^{i\nu}\neq 0$ cancels the denominator of $Tv$. The right side is
$U(v_\lambda)(g)$, which is the second assertion after `funext`.

*Right action.* Multiply both sides at $g$ by the nonzero number
$m_Q(g)^{\lambda_Q}$ (`mul_right_cancel₀`). On the left,
`IsIwasawaCompact.parameterTwist_parameterRightAction` turns
$\bigl(I_Q(\lambda_Q,y)Tv\bigr)(g)\,m_Q(g)^{\lambda_Q}$ into
$(Tv)_{\lambda_Q}(gy)$, which the twist identity rewrites as
$\chi(a(gy))\,v_\lambda(a(gy))$. On the right, the twist identity applied to
$w=I_P(\lambda,ay)v$, followed by the same lemma for $K$, gives
$\chi(ay)\,\chi(ag)\,v_\lambda(ag\cdot ay)$. Since $a$ and $\chi$ are
multiplicative, both sides agree.

## The last three assertions

Assume $\chi$ is trivial on $G(F)$ and $v(p(x)h)=v(h)$ for $x\in P(F)$.
Group-scheme morphisms preserve rational points (private lemma
`map_mem_rationalSubgroup`, from `rational_naturality`).

*Rational invariance.* For $x=\mathrm{rational}(r)\in Q(F)$ one has
$a(q(x)g)=p(e(x))\,a(g)$ with $e(x)\in P(F)$ and $p(e(x))\in G(F)$. Hence the
character factor and $v$ do not change, and
`IsIwasawaCompact.height_rational_mul` shows that
$m_Q(q(x)g)^{i\nu}=m_Q(g)^{i\nu}$.

*The bijection of cosets.* The restriction of $a$ to $G(F)$ is a group
automorphism (private `rationalAut`, with inverse given by $\tau$). It carries
$q(Q(F))$ onto $p(P(F))$ (`rationalAut_mem_iff`): one inclusion is
$a(q(x))=p(e(x))$, and for the other, if $a(z)=p(y)$ with $y\in P(F)$, then
$x=e^{-1}(y)\in Q(F)$ satisfies $a(q(x))=p(y)=a(z)$, so $q(x)=z$ after applying
$\tau$. Since the relation `QuotientGroup.rightRel` is $w z^{-1}\in H$, it is
preserved, and `Quotient.congr` gives a bijection
$$
\sigma\colon Q(F)\backslash G(F)\to P(F)\backslash G(F),\qquad
\sigma[z]=[a(z)]
$$
(private `cosetEquiv`). For every coset $c$, the representative
$\mathrm{out}(\sigma c)$ and $a(\mathrm{out}\,c)$ lie in the same right coset of
$p(P(F))$. So $a(\mathrm{out}\,c)=p(y)\,\mathrm{out}(\sigma c)$ for some
$y\in P(F)$ (`exists_out_cosetEquiv`).

*The terms.* Left translation by $p(P(F))$ leaves $v_\lambda$ unchanged
(`parameterTwist_rational_mul`: invariance of $v$ and
`IsIwasawaCompact.height_rational_mul`). With the twist identity,
$\chi(a(\mathrm{out}\,c))=1$ and the previous paragraph, the private lemma
`eisensteinTerm_shiftedSection` shows that for every $g$ and every coset $c$
$$
\texttt{eisensteinTerm}_Q(Tv,\lambda_Q,g)(c)
 =\chi(ag)\;\texttt{eisensteinTerm}_P(v,\lambda,ag)(\sigma c).
$$

*Summability and the sum.* The factor $\chi(ag)$ is nonzero, so
`summable_mul_left_iff` and `Equiv.summable_iff` for $\sigma$ give the
equivalence of summability at every $g$. For the sums,
`tsum_mul_left` holds without any summability hypothesis in a division ring,
and `Equiv.tsum_eq` reindexes along $\sigma$. So
$E_Q(Tv,\lambda_Q)(g)=\chi(ag)\,E_P(v,\lambda)(ag)=U(E_P(v,\lambda))(g)$, also when
both families are nonsummable and both sums are $0$.
