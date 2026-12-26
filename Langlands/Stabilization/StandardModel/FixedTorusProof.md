# Norm calculation for the connected fixed torus

`fixedTorus_translation` proves `FixedTorusStatement` from the module `Langlands.Stabilization.StandardModel.FixedTorus`. Let $T$ be a complex matrix torus with a chart `A : TorusChart T`, let $s$ normalize $T$, and let $m>0$ be such that $s^m$ commutes with every element of $T$. Write $a(y)=sys^{-1}$, so that $a$ preserves $T$ (`conj_mem`) and $a^m$ is the identity on $T$. For every $t\in T$ the theorem gives $u\in T$ and $v$ in `fixedTorus T s`, the identity component $(T^s)^0$ of $T\cap Z(s)$ for the complex topology, with

$$
 t s = u (v s) u^{-1}.
$$

This is the torus calculation in Arthur, *The endoscopic classification of representations* (2013), §4.5, p. 202. The proof takes an $m$-th root $x$ of $t$ in $T$ and uses $v=N_m(x)$, the norm $x\,a(x)\cdots a^{m-1}(x)$.

## Steps of the Lean proof

1. **Commutativity.** `comm` shows that $T$ is commutative, since the chart `A.coord` is a group isomorphism from the commutative group $(\mathbb C^\times)^r$ onto $T$.

2. **An $m$-th root.** `root` takes an $m$-th root of each coordinate of $A^{-1}(t)\in(\mathbb C^\times)^r$, using that $\mathbb C$ is algebraically closed. This gives $z$ with $z^m=A^{-1}(t)$, so $x=A(z)\in T$ satisfies $x^m=t$.

3. **The norm.** `orbitProduct` is the recursion $N_0=1$ and $N_{j+1}=x\,a(N_j)$, so $N_j=x\,a(x)\cdots a^{j-1}(x)$. `cyclic` proves $N_j\,a^j(x)=x\,a(N_j)$ by induction on $j$.

4. **A conjugating element.** `telescope` proves by induction that $N_j\in T$ and that some $u_j\in T$ satisfies $u_jN_j=x^j\,a(u_j)$. It starts with $u_0=1$ and takes $u_{j+1}=x^j a(u_j)$; the step uses commutativity of $T$.

5. **The norm is fixed.** In `fixed`, at $j=m$ the identity of step 3 reads $N_m x=x\,a(N_m)$ because $a^m(x)=x$. Commutativity in $T$ turns the left side into $xN_m$, and cancelling $x$ gives $a(N_m)=N_m$. So $N_m$ lies in $H=T\cap Z(s)$, for every choice of $x$.

6. **Identity component.** `continuousCoord` proves that $z\mapsto A(z)$ is continuous from $(\mathbb C^\times)^r$ to $\mathrm{GL}_n(\mathbb C)$: each matrix entry is a polynomial in the coordinates and their inverses (the field `regular` of `TorusChart`), and the inverse matrix is the value of the chart at $z^{-1}$. `productCont` deduces by induction that $z\mapsto N_j(A(z))$ is continuous. So $z\mapsto N_m(A(z))$ is a continuous map from $(\mathbb C^\times)^r$ into $H$ with the subspace topology, and it sends $1$ to $1$ since $N_j(1)=1$. Its domain is connected, so its image lies in the connected component of $1$ in $H$. By definition `fixedTorus T s` is the image of that component in $\mathrm{GL}_n(\mathbb C)$, so $v=N_m(x)\in$ `fixedTorus T s`.

7. **Conclusion.** With $u=u_m$, step 4 gives $u\,v=t\,a(u)=t\,s\,u\,s^{-1}$. Multiplying on the right by $s\,u^{-1}$ gives $u(vs)u^{-1}=ts$.

Only the chart `coord` and its field `regular` are used from `TorusChart`; the fields `closed` and `inverse_regular` play no part in the proof.
