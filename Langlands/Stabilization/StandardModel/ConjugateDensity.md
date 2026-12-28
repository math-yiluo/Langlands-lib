# Polynomial density of the conjugates of a maximal torus

For a connected complex algebraic matrix group $G$ and a torus $T$
in it, assume $C_G(T)^\circ\le T$. This holds for a maximal torus in
the reductive case by `MaximalTorus.centralizer`. The theorem `dense`
shows that every polynomial vanishing on the union $S$ of the conjugates
of $T$ vanishes on $G$. It is a step toward conjugacy of maximal tori.

Let $p$ vanish on $S$. At $ata^{-1}$ with $a\in G$ and $t\in T$,
write $D(V)$ for its differential on the matrix $atVa^{-1}$.
Varying $a$ by multiplication by an exponential gives
$D(\operatorname{Ad}(t)V)=D(V)$ on tangent vectors of $G$.
If $t$ has the same centralizer as $T$, the fixed vectors of
$\operatorname{Ad}(t)$ exponentiate into $C_G(T)^\circ$, by the
connected centralizer tangent lemma. Varying $t$ along these exponentials
gives $D=0$ on the fixed vectors.

For such $t$ of finite order, sum the translates of a tangent vector
over the cyclic group. This sum is fixed, and applying $D$ gives the
order times the original value, hence zero. The lemma `finite_order`
uses only that the set being conjugated contains the translate by $t$
of its connected centralizer. Here $t$ need only normalize the connected
group, so all its powers preserve the tangent space. This also applies to
torus cosets in other components.
Conjugating the input vector
back by $a^{-1}$ proves vanishing of the derivative in the direction
$MV$ at $M=ata^{-1}$. For fixed $a$ this derivative is a Laurent
polynomial in the torus coordinates. `RegularTorsion.regular` extends
vanishing to every $t$.

Thus the vanishing ideal of $S$ is stable under all these derivatives.
Since the identity belongs to $S$, `GenericExponential.polynomial`
proves the assertion.
