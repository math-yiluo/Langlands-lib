# The degree-four unitary matrix test

`specialPrenormObstruction` proves `SpecialPrenormObstructionStatement`.
The first conjunct is `SpecialPrenormObstruction.norm_mem`. For the second,
`unitary_obstruction` applies that necessary condition to concrete matrix
hypotheses on the image of the geometric points. This is a conditional
calculation. It does not construct the groups, pinning or inner twisting
that would realize the hypotheses.

Write $S$ for the geometric stable subgroup, $C$ for the full geometric
centralizer of $p\theta$, $P=\operatorname{diag}(1,1,1,-1)$ and $i=a^2$,
so $i^2=-1$. The image of the representation $\rho$ is $\mathrm{SL}_4(k)$.
The full-centralizer hypothesis identifies $C$ with the inverse image of
the group preserving $P$ under $X\mapsto XPX^t$. We use this inverse image
as the subgroup $K$ in the norm condition.

## Three matrices in the stable image

For $j=0,1,2$, let $B_j(t)$ act on coordinates $j,3$ by the block

$$
\begin{pmatrix}x&y\\y&x\end{pmatrix},\qquad
x=(t+t^{-1})/2,\quad y=(t-t^{-1})/2,
$$

and fix the other two coordinates. For $t\ne0$ this has determinant one
and preserves $P$ since $x^2-y^2=1$. Block multiplication gives
$B_j(t)^n=B_j(t^n)$.

The subgroup `StableIndexCount.fullStable` in the geometric points of the
full centralizer has finite index because it contains the kernel of the
component map. In `plane_mem`, let $n$ be the factorial of that index.
Every $n$-th power lies in this subgroup by the finite-index power lemma.
Choose an $n$-th root $s$ of $t$ in $k$. The matrix $B_j(s)$ lifts to a
point of $C$, hence to the geometric points of the full centralizer.
Raising the lift to the $n$-th power proves $B_j(t)\in\rho(S)$.

In particular $\rho(S)$ contains the sign changes $B_2(-1)$ and $B_1(-1)$,
with diagonal entries $(1,1,-1,-1)$ and $(1,-1,1,-1)$ respectively. It also
contains the product $B_0(i)B_1(-i)B_2(i)$, which `shift_eq` computes as

$$
\begin{pmatrix}
0&1&0&0\\0&0&1&0\\0&0&0&i\\i&0&0&0
\end{pmatrix}.
$$

## The commutant and the two products in the norm condition

If $z$ centralizes $S$, `scalar_of_commute` uses the two sign changes to
kill all off-diagonal entries of $\rho(z)$. The displayed matrix forces all
diagonal entries to coincide. Thus $\rho(z)=cI$ and $c^4=1$ by the determinant
condition. The lemmas `stable_matrices` and `scalar_of_stable` separate this
calculation from the Galois hypotheses. For injective $\rho$, it gives
$z^4=1$ by applying $\rho$ to both sides (`unitary_commutant`). This
bounds the exponent of the commutant even without any descent data.

For the norm calculation, injectivity is unnecessary. In `bar_fourth`, $c$ is one of $\pm 1,\pm a^2$, so $\bar c c=1$ follows from
$\bar a a=1$. The unitary Galois relation

$$
\rho(\sigma t)P\overline{\rho(t)}^{\,t}=P
$$

now gives $\rho(\sigma z)=cI$. Hence $\rho(\sigma(z)z)=c^2I$ preserves
$P$, as proved in `scalar_norm_mem`. The inclusion $S\subseteq C$ and
these products give the two hypotheses on $K$ in `norm_mem`.

For the original cochain put $g=\psi^{-1}(u(\sigma))$. By group descent,
$\psi(\sigma(g)g)=u(\sigma)\sigma(u(\sigma))$. Write $R=\rho(g)=aPJ^{-1}$,
where $J$ is antidiagonal with entries $1,-1,1,-1$ from the top down.
`origin_norm` computes $P\bar R^t=-\bar a(PJ^{-1})P$ entry by entry.
The Galois relation at $g$ therefore implies
$\rho(\sigma(g)g)=-a^2I$. This scalar multiplies the form by $a^4=-1$,
so `scalar_not_mem` excludes $\sigma(g)g$ from $K$. This contradicts the
necessary condition for any special prenorm, before imposing quasi-splitness
of its stable centralizer.
