# Translations in the normalizer of a regular slice

Write $A=P.T$ for a maximal torus of the connected centralizer of a torsion element $s$, and $T=Q.T$ for an ambient maximal torus containing $A$. This is a refinement of `RegularSlice.unique` for the affine Weyl sum of `SliceNormalizer.twisted_sum`.

Under `MatrixSchemeStatement` and `MatrixSubtorusCentralizerStatement`, the centralizer of $A$ in the neutral group is connected. Its inclusion into the neutral component of the centralizer in the whole group gives one containment in $T$ by `RegularSlice.unique`. Commutativity of $T$ gives the other. Thus the kernel of the conjugation action of the slice normalizer on $A$ is its intersection with $T$.

For $s$ normalizing $T$, set $\delta(x)=s^{-1}xsx^{-1}$. This defines a homomorphism on $T$ by commutativity, with kernel $T^s$. Its restriction to the slice normalizer in $T$ has image $A\cap\delta(T)$, since $xsx^{-1}=s\delta(x)$. This intersection is finite by the finiteness of the orbit of $s$ proved in `SliceNormalizer.finite`.

The decomposition $T=\delta(T)A$ uses $s^k=1$ with $k>0$. Induction shows that $(sx)^k$ belongs to $\delta(T)x^k$ for $x\in T$. The power commutes with $sx$ and with $x$, hence with $s$. The map $x\mapsto(sx)^k$ on the connected torus is continuous and sends the identity to the identity. Its image therefore lies in $(T^s)^\circ=A$ by `RegularSlice.fixed`. Taking $k$th roots in the torus chart gives the decomposition. These displacement calculations use no connectedness hypothesis on the full centralizer.
