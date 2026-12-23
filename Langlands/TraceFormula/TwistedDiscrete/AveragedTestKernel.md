# Integrating operator kernels with a compact auxiliary variable

`averagedKernel` integrates a continuous operator family $A((x,y),u)$ in the auxiliary variable $u$ against a finite measure $\alpha$ on a compact space $U$. The output is a continuous kernel $B(x,y)$ on $K\times K$. Here $K$ is compact and the entries act on a complex Hilbert space. The construction is useful for integrating over a compact part of a unipotent radical in an induced representation.

## The bound

Suppose $b_i$ is a Hilbert basis and every finite sum of $\|A((x,y),u)^* b_i\|^2$ is at most $C$, uniformly in all three variables. `averagedKernel_adjoint_sq` proves

$$\sum_{i\in T} \|B(x,y)^* b_i\|^2 \le \alpha(U)^2 C$$

for every finite $T$. Adjoint commutes with the Bochner integral by conjugate linearity and compatibility with real scalars. After evaluation at $b_i$, the integral triangle inequality and Cauchy–Schwarz with the constant function one give the bound by $\alpha(U)$ times the integral of the squared norm. Summing and integrating the pointwise bound gives the second factor of $\alpha(U)$. The argument includes zero mass. `map_averagedKernel_apply` also commutes evaluation followed by a bounded linear map with integration.

`CountedDiscreteSpectrum.isHilbertSchmidt_averagedKernel` applies this estimate to an elliptic test family on $(K\times K)\times U$ compressed to any closed invariant subspace of the discrete part of a counted representation. The input bound is `CountedDiscreteSpectrum.uniform_adjoint_sq`. The averaged kernel defines a Hilbert–Schmidt operator on the full vector-valued $L^2(K)$ by `isHilbertSchmidt_continuousOperatorKernel`, with $K$ second countable and equipped with a Borel probability measure.

## The canonical Levi quotient

`CanonicalDiscreteTraceClass.exists_averagedKernel` uses `nonempty_countedSpectrum_iff_canonicalTraceClass` for the canonical quotient of a connected reductive $M$. The assumption is trace class of every adelic test on the discrete part. Compression is compatible with the ambient integral by `coe_canonicalDiscreteIntegratedAction`.

`CanonicalDiscreteTraceClass.exists_parameterKernel` specializes the resulting kernel using `exists_translatedRestriction_family`. For a closed immersion $j:M\to G$, a morphism $l:M\to P$, a complex character parameter $\lambda$ of $P$, an adelic test $f$ on $G$ and continuous $a,b:(K\times K)\times U\to G(\mathbb A)$, its entries act by

$$B(p)v=\int_U\int_{M(\mathbb A)} l(m)^\lambda f\bigl(a(p,u)j(m)b(p,u)\bigr)\,R_M(m)v\,dm\,d\alpha(u).$$

Here $dm$ is `Measure.haar`, $R_M$ is the canonical right action and the equality holds in ambient $L^2$ for each discrete vector $v$. Both $G$ and $M$ have specified smooth relative dimensions. The power is `parameterPower`. Each infinite slice is a constant multiple of a plot-smooth character by `parameterPower_map_ofInfinite_mem_infinitePlotSmoothFunctions`, and compact finite subgroups lie in the norm-one subgroup. This proves the required adelic smoothness for arbitrary fixed $\lambda$.

The result constructs the operator on all of $L^2(K,L^2_{\mathrm{disc}}([M]))$. Identifying its action on an induced subspace requires the corresponding integral formula for that representation.
