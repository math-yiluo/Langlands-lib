# Twisted orbits after finite local changes

`adelicTwistedOrbitLocalGlobal` proves `AdelicTwistedOrbitLocalGlobal`. The projection formula `atPlace_adelicTwistedConj` follows by functoriality of the action on affine points.

First suppose $z$ has closed orbit and $y$ is locally twisted conjugate to $z$ everywhere. For a finite set $T$, insert a family of local conjugators on $T$ with identity elsewhere. The resulting conjugate is
$$
\operatorname{truncate}_T(yz^{-1})z.
$$
These points converge to $y$ by `tendsto_truncate`. Closedness puts $y$ in the orbit of $z$.

Now let $x$ agree locally with the class of $z$ outside $S$. Define $p(y)$ by replacing the coordinates in $S$ with those of $z$. This is continuous by induction on $S$ using `truncate_insert`. The first step shows that $p(y)$ belongs to the orbit of $z$ exactly when $y$ agrees locally with the class of $x$ off $S$. In particular $p(x)$ is in that orbit. When $y$ agrees with the class of $x$ everywhere, take a conjugator from $p(x)$ to $p(y)$ and replace its coordinates on $S$ by local conjugators from $x$ to $y$. This finite correction gives an adelic conjugator by `exists_atPlace_eq_of_eventually_one` applied to the ratio of the two families.

Consequently the orbit of $x$ is the intersection of the inverse image under $p$ of the orbit of $z$ and the inverse images of the local orbits on $S$ under the corresponding projections. This proves the claimed closedness.
