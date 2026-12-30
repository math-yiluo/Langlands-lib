# Constant values over the geometric adeles

The purpose of `finite_constant_values` is to apply discreteness of the principal adeles to a function with geometric coefficients. Let $F$ be a number field, $K/F$ a field extension and $A$ an $F$-algebra. A family of algebra homomorphisms $f_x:A\to\mathbb A_F$ on a topological space is assumed continuous upon evaluation at each $a\in A$. For each $t\in K\otimes_F A$ and compact set $C$ of parameters, only finitely many $k\in K$ satisfy
$$
(1\otimes f_x)(t)=k\otimes 1
$$
for some $x\in C$.

Choose an $F$-basis of $K$. Applying a coordinate functional on the first factor gives an adelic value. For a pure tensor $b\otimes a$ it is the corresponding scalar coordinate of $b$ times $f_x(a)$. Tensor induction gives continuity for each coordinate and a common finite set outside of which the coordinates vanish identically. If the value is $k\otimes 1$, the resulting adeles are the principal images of the coordinates of $k$. A compact subset meets the closed discrete subgroup of principal adeles in a finite set, using `principalAdeles_discreteTopology` and `principalAdeles_isClosed`. Injectivity of the scalar embedding and the basis representation then embed the set of possible $k$ into a finite product of finite sets.
