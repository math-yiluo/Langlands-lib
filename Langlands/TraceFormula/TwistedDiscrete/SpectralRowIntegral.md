# Traces of weak integrals with summable spectral rows

For a family of Hilbert spaces indexed by $j$, let $R$ give orthonormal bases $e_{ji}$ and nonnegative summable weights $w_{ji}$ whose sums are summable across the family. `SpectralRows.Bound` uses one nonnegative integrable function $g$ to express

$$
|\langle e_{ji},T_j(p)x\rangle|\le w_{ji}\,g(p)\,\|x\|.
$$

The diagonal entries must be almost everywhere strongly measurable. `Bound.estimate` applies the spectral row theorem to get `TraceNormEstimate`, and `Bound.absolute` deduces integrability of each trace and summability of their absolute integrals. `Bound.pointwise` gives the bound $(\sum_i w_{ji})g(p)$ for the trace norm at every $p$ in every Hilbert basis indexed by a set of vectors.

For a measurable unimodular phase $\varphi$, suppose a bounded operator $Z$ has rows given by the integrals of the rows of $\varphi(p)T_j(p)$. `Bound.weakIntegral` proves trace class of $Z$, bounds its trace norm by $(\sum_i w_{ji})\int g$, and proves

$$
\operatorname{tr} Z=\int \varphi(p)\operatorname{tr} T_j(p)\,dp.
$$

The norm estimate on the integrals supplies the rows of $Z$ with the same spectral weights. Apply `traceNorm_le_of_rows` to these rows. The diagonal sums for both operators reduce to the support of $w_{ji}$, which is countable by summability. The weighted diagonal entries have integrable majorants $w_{ji}g$ with summable integrals, so the sum and integral commute. This argument uses scalar diagonal measurability and permits an uncountable basis.

The result is derived from the spectral row bound and absolute integration of series. It applies in particular to Fourier inversion on the fixed height space.
