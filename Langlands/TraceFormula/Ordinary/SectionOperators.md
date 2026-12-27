# Local weighted operators from the inducing action and normalized chambers

The local integral in Arthur, *A stable trace formula I*, §3, p. 39,
and the chamber comparison on pp. 48–49 involve two different operations.
The normalized chamber limit gives the weight. Extending the test in the
ambient height variable contributes a Fourier scalar to the integrated
action. This module separates them for the product extension of
`HeightCutoff`.

`LocalChambers D K N d` records a Hilbert space with a unitary local
`SectionAction` on the height domain of $N$, its trace-class hypothesis
for tests with measures $d$, and an operator family for the chambers of
$K$ in the root subsystem of $N$. Its scalar matrix elements must be
smooth families with wall agreement. The intended application has
$K\le N$ at a fixed relative twist. `op c` uses the induced operator at
$\mathfrak a_K$ as weight and multiplies the integrated action by $c$.
`trace_op` follows by linearity of the trace on trace-class operators.
With the ambient cutoff for $c$, `integrable_trace` and `integral_trace`
give integrability and recovery of the value for $c=1$ by Fourier
inversion. For a splitting of the height, `inner_op` computes the matrix
elements by the full action in split coordinates using `integral_kernel`
and the quotient formula for `SectionAction.integrated`.

For $M\le K\le N$, `ChamberFactorization.InStages` requires a unitary
equivalence to the outside fixed space which identifies the local actions
and matches unweighted operators. For each vector, near zero, every
$K$-chamber must admit a finer $M$-chamber acting compatibly at the
extended parameter. `InStages.fixed` embeds via the chosen equivalence
and the fixed-space inclusion. The group action condition transports
`onFixed_localizes`. The chamber condition and smoothness give
`ModelsWeight` by the weak chamber limit. `InStages.proper` combines these
with `inner_op` and the split full action, for every ambient twist.

The construction takes the local action, trace class, chamber data and
comparison in stages as inputs. It does not prove them for any particular
family of automorphic representations or assert convergence in the
relative twist parameter.
