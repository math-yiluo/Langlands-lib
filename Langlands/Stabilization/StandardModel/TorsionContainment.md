# Containment of torsion in a maximal torus

For a connected reductive complex matrix group $G$, `into` proves
that every element $s$ of finite order is conjugate into any given
maximal torus $T$.

By `CentralizerReductive.reductive` the connected centralizer of $s$
is reductive. Choose a maximal torus $U$ there. Its connected centralizer
in that group lies in $U$ by `MaximalTorus.centralizer`. Consequently
`TorsionCoset.dense` applies to $sU$. The function algebra generated
by the entries of $a,u$, their inverses and $a(su)a^{-1}$ for
$a\in G$, $u\in U$ makes these matrices a dense family in which the
displayed form survives every complex specialization.

Intersect this family with the regular conjugates of $T$ from
`TorusFamily` using `Family.common`. This gives $x(su)x^{-1}=t$ for
some $x\in G$, $u\in U$ and $t\in T$ with centralizer equal to that
of $T$. Since $U$ commutes with $su$, `TorusTransport.into_of_commutes`
puts $xUx^{-1}$ in $T$. Dividing out $xux^{-1}$ gives $xsx^{-1}\in T$.
