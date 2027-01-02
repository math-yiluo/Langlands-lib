# Spectral Haar measure in dual coroot coordinates

Müller and Wakatsuki, *Absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, §8 p. 12 and §11 p. 16, use an ordered basis of projected coroots to separate the variables in (11.2). `SpectralJacobian.Statement` isolates the change of variables implicit in that estimate and records its normalization.

Write $Q=A/(S+\operatorname{im}(t-1))$, $m=\dim Q$. Here $A$ models the ordinary height space of the outer Levi, $S$ its ambient central directions, and $t$ its twist. For a periodic action preserving $S$, `TwistedCoroots.fixedEquiv` compares this quotient with fixed heights modulo fixed central directions. The linear map $\pi$ projects the original coroot vectors $v$ into $A$. The spectral parameter space $V$ is real, with an explicit identification $e:V\simeq Q^*$ after removing the imaginary unit. The choice of this identification and the spectral Haar measure $\mu$ are inputs.

For an ordered tuple $\beta$ in `ProjectedWalls.Tuples`, `chart e β` applies `TwistedCoroots.coordinates` to $e(x)$. Coordinate $i$ evaluates that functional on the class of $\pi(v(\beta_i))$. The reference basis $b$ on $Q$ fixes the unit of volume. `scale μ e b` is the mass of the closed unit cube in the corresponding dual coordinates. Relative to those coordinates the new chart multiplies vectors by the transpose of the matrix of projected coroots in $b$. Thus the required pushforward is

$$
(\operatorname{chart}_{e,\beta})_*\mu
= \frac{\operatorname{scale}(\mu,e,b)}{|\det_b(\beta)|}\,dx,
$$

where $dx$ is product Lebesgue measure and the denominator is `ProjectedWalls.covolume`. The numerator and denominator are required to be positive. This inverse covolume cancels the covolume in the ordered operator term when both use the same reference basis. The factorial and the Weyl weights are separate. At $m=0$ the required covolume is one and $\mu$ is the point mass at zero multiplied by the reference scale.

The final estimate bounds $D+\|\operatorname{chart}_{e,\beta}(x)\|^2$ by a constant times $D+\|x\|^2$, uniformly for $D\geq 0$. Finite dimensionality makes the chart bounded. This permits one height comparison for all blocks in the product integral. The module states these assertions for general finite-dimensional parameters. It does not identify a particular automorphic measure or prove convergence.
