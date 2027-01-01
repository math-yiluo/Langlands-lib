# Additive radii for the gauge comparison

In a finite completion $K$ let $A$ be its valuation ring, $\mathfrak m$ its maximal ideal and $q$ the size of its residue field. For a generator $t$ of $\mathfrak m$ the positive radii $r_n=\|t\|^n$ tend to zero. For $x\in A$,

$$
x\in\mathfrak m^{n+1}\quad\Longleftrightarrow\quad \|x\|<r_n.
$$

The case $n=0$ is the valuation criterion. In the inductive step either condition implies divisibility by $t$. Write $x=tz$ and cancel the positive factor $\|t\|$ in the norm inequality, reducing both conditions to the previous level for $z$.

The sup norm identifies $A^d$ with the closed unit ball in $K^d$ and the kernel of reduction modulo $\mathfrak m^{n+1}$ with the open ball of radius $r_n$. The coordinatewise quotient map is surjective. The prime-power quotient cardinality formula gives index $(q^d)^{n+1}$. The relative index formula for translation-invariant measures therefore gives

$$
(q^d)^{n+1}\,\operatorname{gaugeBall}(v,d,r_n)=\operatorname{gaugeUnitMass}(d,v).
$$

Both measures use the same `Measure.addHaar` on the Borel space of tuples. No choice of absolute scale enters the index argument.
