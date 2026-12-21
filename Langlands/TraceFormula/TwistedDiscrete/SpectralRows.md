# Summable spectral rows and trace norms

`SpectralRows` consists of a Hilbert basis in each labelled space and nonnegative weights $w_{ji}$ summable in the basis index $i$, with the sums summable in the label $j$. The construction gives a Hilbert space criterion for the absolute convergence required by the normalized discrete Fourier coefficient of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206. It is derived directly from the definition of trace class by the positive left modulus.

Suppose $T_j(p)$ has almost everywhere strongly measurable diagonal entries and for some nonnegative integrable $g$ satisfies

$$|\langle b_{ji}, T_j(p)x\rangle|\le w_{ji}g(p)\|x\|$$

for every $j,i,p,x$. Then `SpectralRows.traceNormEstimate` proves `TraceNormEstimate` with majorants $(\sum_i w_{ji})g(p)$.

For one operator $T$ and unit vector $y$, evaluate the row estimate at $T^*y$ to bound $\|T^*y\|$. For $M=\sqrt{TT^*}$ the identity $M^2=TT^*$ gives $\|My\|=\|T^*y\|$, so Cauchy–Schwarz bounds the nonnegative real diagonal of $M$ by the same constant. `traceNorm_le_of_rows` sums this inequality in the given basis and uses basis independence for the bound in every other basis. For the trace, the diagonal series can be restricted to the countable support of the weights in each space. This establishes measurability without any separability assumption. Integrating the majorants leaves the common integral of $g$ times the summable weights.

The criterion allows infinite-dimensional selected spaces. Its application requires actual row estimates and summability of the spectral weights.
