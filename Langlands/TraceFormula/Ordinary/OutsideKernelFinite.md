# Trace class for a compact-finite test

In the scalar compact picture of `OutsideKernelAction`, `LeftFinite`
means that all functions $k\mapsto f(k^{-1}g)$ on $K$, as $g$ runs over
$G$, lie in a single finite-dimensional complex space. For such a test
`traceClass` proves that `operator I f dm du dk w` is trace class for
every continuous scalar weight $w$ on the Levi. Hence
`trace_of_leftFinite` evaluates the trace at $w=\delta\chi$ as the
integral of `descend I f du dk δ` times $\chi$, with the measures of
`InducingKernel.trace`.

This is a finite-rank argument for the scalar inducing contribution
in Arthur, *A stable trace formula I*, §3. Restrict the given space of
functions to its continuous members $V$. It is finite dimensional by
injectivity of passage from continuous maps to functions, hence closed
in the uniform norm. Each kernel column belongs to $V$ by `column_mem`.
Indeed it is the Bochner integral of weighted compact translates with
the uniform compact support bound of `support_box`.

More generally, `profile_mem` shows that any closed subspace of the
continuous functions containing all columns contains every continuous
output of the kernel. It integrates the column against the input, using
the uniform bound on the columns and the inclusion of $L^2$ in $L^1$
for a finite measure. Both arguments use `integral_mem_of_isClosed`.
The operator thus factors through the finite-dimensional image of $V$
in $L^2(K,dk)$ and `operatorTrace_finite_compression` gives trace class.
