# Translation in a torus coset

Let $T$ be a complex matrix torus with algebraic coordinates `TorusChart`, and let $s$ normalize $T$. Suppose conjugation by $s$ has finite order on $T$, expressed by the existence of $m>0$ such that $s^m$ commutes with every member of $T$. The subgroup `fixedTorus T s` is the identity component of the intersection of $T$ with the centralizer of $s$, taken in the usual complex topology.

`FixedTorusStatement` asserts that for every $t\in T$ there are $u\in T$ and $v\in (T^s)^0$ with

$$
 t s = u (v s) u^{-1}.
$$

This is the torus calculation in Arthur, *The endoscopic classification of representations* (2013), §4.5, p. 202, in the reduction to translation by the torus $T_{\psi,x}$ before the Levi argument. The finite order hypothesis on the action is explicit. The result separates this calculation from the choice of a representative stabilizing a torus and Borel pair and from compatibility of transfer with passage to a Levi.
