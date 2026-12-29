# Local weights with a finite matrix correction

In Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49, the passage from (3.14) to (3.15) involves local weights in the induced spaces. The following is a sufficient condition for two analytic estimates on these weights. It applies, for example, to a cutoff on finitely many basis vectors and allows the identity on the whole space as a separate term.

`ControlledScalar p f` requires measurability and polynomial growth in the norm of the parameter `p`. In a Hilbert basis indexed by $\iota$, `BlockWeight.op` acts by $sI+\sum_{i,j\in B}a_{ij}|i\rangle\langle j|$, where $B\subseteq\iota$ is finite and independent of the twist. The scalar $s$ and entries $a_{ij}$ on this block must be controlled. For two fixed vectors $v,w$ in the coordinate space, the corresponding matrix coefficient is
$$
s\langle v,w\rangle+\sum_{i,j\in B}a_{ij}w_j\overline{v_i}.
$$
The formula follows by applying each rank-one operator and using the isometry to the coordinate space. Finite addition and multiplication by constants preserve scalar control.

`SectionFamily.BlockBasis` requires such a presentation of the local weight in a common countable indexing of the varying bases, with measurable coefficients for the group action. `growth` uses the scalar bounds for all pairs of coordinate vectors and the uniform boundedness argument of `SectionGrowth`. `localTrace` uses the basis coefficients and `SectionCoefficients` to obtain strong measurability of the weighted local trace. The construction assumes the finite block presentation and its scalar estimates.
