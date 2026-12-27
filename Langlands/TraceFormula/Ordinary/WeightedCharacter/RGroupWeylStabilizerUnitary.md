# A unitary operator for each stabilizing Weyl lift

Consider the semistandard Fourier transform over a nonarchimedean local
field. Use Weyl section comparison data, modular normalization for each
parabolic and inversion-invariant quotient Haar measures satisfying
`SourceMeasure.IntrinsicQuotientNormalization`. Fix an index $t$ and a
representative $A$ of its unitary orbit.

`RGroup.fiberInduction` is the smooth normalized induction $E$ of $A$.
For any invariant positive form $b$ on $A$, `RGroup.fiberInductionForm`
gives the compact probability form $B$ on $E$. The map
`RGroup.fiberTensors` identifies the Fourier fiber with
$E\otimes E^\vee$, using the smooth dual.

`RGroup.WeylStabilizerUnitaryStatement` asserts that $E$ is nonzero and
$A$ admits an invariant positive form. For every choice of $b$ and every
compact Weyl lift fixing the inducing class, there is a self-intertwining
equivalence $U$ of $E$ preserving $B$. In tensor coordinates the
corresponding `RGroup.stabilizerTerm` acts by
$$
v\otimes\ell\longmapsto Uv\otimes(\ell\circ U^{-1}).
$$
In particular, the tensor associated to $v$ and $B(y,\cdot)$ maps to the
operator $x\mapsto B(Uy,x)\,Uv$. Any other self-intertwining equivalence
implementing the same tensor action differs from $U$ by a nonzero complex
scalar.

This internal specialization of `RGroup.WeylConjugationStatement` uses
the transport laws of `RGroup.WeylStabilizerTensorStatement` and the
inverse formal degree comparison of the two tensor forms. It specifies
the operator up to scalar for each lift separately.
