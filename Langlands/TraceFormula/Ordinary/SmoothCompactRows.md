# Smooth tests for compactness of adelic averages

`smoothAverage` integrates a continuous isometric adelic representation
against a `CompactTest` using `Measure.haar`. `CompactTestsOn` asks for
compactness of every such operator with domain restricted to $W$ and
codomain the ambient Hilbert space.

`CompactTestsOn.average` extends this property to real continuous
compactly supported kernels when $W$ is closed and invariant. Write $T$
for the continuous kernel operator. In the notation of `TestFunctionOperators`
it is a `testOp`, so it preserves $W$, and `continuous_comp_testOp` gives
operator-norm continuity of $g\mapsto\rho(g)T$. Given $\varepsilon>0$,
choose an identity neighborhood where the difference from $T$ has norm
less than $\varepsilon/2$. By `exists_normalizedAdelicTestFunction` there
is a nonnegative smooth kernel $a$ of mass one supported there. The
restriction of $\rho(a)T$ to $W$ factors through the restriction of
$\rho(a)$ to $W$ and is therefore compact. Averaging the displacement
bound gives an error at most $\varepsilon/2$ in operator norm. The result
follows from closedness of the compact operators.

`DiscreteComponent.CompactInducingTests` requires compactness on each
full source space indexed by a regular pair. Restricting to the closed
invariant discrete part and applying the preceding result gives the
inducing averages of `CompactRows`. `finiteProfiles_of_tests` combines
this with the residual count deduced from `CanonicalDiscreteTraceClass`
by `ResidualTraceClass` and the criteria of `ProperRows`. It assumes
compact inducing tests, trace class on the canonical discrete spectrum,
an adapted frame and the radius Casimir identity.
