# Algebraic separation of the Weyl span by rank-one sums

The theorem `weylSpan` proves `WeylSpanStatement` from the module `RGroupWeylSpan`. Both assertions of the statement reduce to the private lemma `span_of_commutes`, which is purely algebraic. It uses only the finiteness of $W$, the inner product on $V$ and the normalization $U_1=1$ (the field `WeylAction.one`). The isometry and projective-product fields of `WeylAction` are not used.

## The algebraic criterion

Let $T$ be a linear endomorphism of $V$ commuting with every rank sum $D_{v,y}(x)=\sum_a\langle U_a y,x\rangle U_a v$ of `WeylAction.rankSum`. The inner product is conjugate linear in its first argument and linear in its second.

The proof uses the algebraic double annihilator criterion `Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff` in the vector space $\operatorname{End}_{\mathbb C}(V)$. It suffices to show $\varphi(T)=0$ for every linear functional $\varphi$ on $\operatorname{End}_{\mathbb C}(V)$ that vanishes on the span of the $U_a$. Fix such a $\varphi$, so $\varphi(U_a)=0$ for every $a$, and put $c_a=\varphi(TU_a)$.

1. For fixed $y,x\in V$, the commutation $T(D_{v,y}x)=D_{v,y}(Tx)$ for all $v$ is the operator identity
   $$
   \sum_a\langle U_a y,x\rangle\, TU_a=\sum_a\langle U_a y,Tx\rangle\, U_a .
   $$
2. Applying $\varphi$, the right side vanishes and the left side becomes $\sum_a c_a\langle U_a y,x\rangle$. This is $\langle(\sum_a\overline{c_a}\,U_a)y,x\rangle$, so it vanishes for all $x$ and $y$. By `ext_inner_right` this gives the operator identity $\sum_a\overline{c_a}\,U_a=0$.
3. Multiply this identity on the left by $T$ and apply $\varphi$. This gives $\sum_a\overline{c_a}\,c_a=\sum_a|c_a|^2=0$, which the Lean proof writes with `Complex.normSq` after `Complex.mul_conj`.
4. The summands are nonnegative, so each vanishes (`Finset.sum_eq_zero_iff_of_nonneg`). In particular $c_1=0$. Since $U_1=1$, $c_1=\varphi(T)$, so $\varphi(T)=0$.

No completeness of $V$ and no continuity of $T$ is used.

## Self-intertwiners

For the second assertion, assume that each $D_{v,y}$ is realized as `schwartzAction hw hρ hTρ f` for some $f$ in `Space Ξ σ`, and let $T$ commute with every $\rho(g)$. The proof packages $T$ as an intertwining map $\rho\to\rho$ and applies `schwartzAction_intertwining` from the module `SchwartzActionFamily` with both representations equal to $\rho$. This shows that $T$ commutes with the Schwartz operator of $f$. Rewriting this operator as $D_{v,y}$ through the realizing function shows that $T$ commutes with every rank sum. The criterion above then puts $T$ in the span of the $U_a$.
