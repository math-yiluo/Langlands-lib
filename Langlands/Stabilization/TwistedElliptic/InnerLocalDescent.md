# Local comparison charts by descent

`Enlargement.Inner.HasLocalModel` asks for a smooth closed subgroup over
the completion whose points realize the given local stabilizer and whose
differentials satisfy `CompatibleDifferentials`. This construction uses
the geometric adelic representative itself, so it applies separately at
each place of an admissible representative.

Fix the completion $V$ and take an algebraic closure $E$ of $V$. Choose
an embedding $\overline F\to E$ over $F$ and evaluate the representative
at this place to obtain $z\in H(E)$. Use `comparisonInclusion` to pull
$i_E:I_E\hookrightarrow H_E$ back through the geometric comparison of
ambient groups. By `mem_comparisonInclusion` its point image is exactly
the test subgroup after forgetting the intermediate base change. The
latter is stable by `testStabilizer_galois`, and this stability passes
through the base change equivalence by naturality.

The pullback is a closed inclusion with smooth source. Since $V$ has
characteristic zero, $E/V$ is Galois. Apply `exists_descent_of_pointImage`
to obtain a smooth affine closed model and its recovery isomorphism.
Its points over $V$ have the desired image by the membership criterion
of that descent theorem and `mem_localStabilizer_iff_test`.

The recovery equality gives one common comparison of Lie kernels by
`recovery_differential`. For each matched representation pair,
`intertwine_tangent` turns the resulting equality of ambient points on
dual numbers into conjugacy of the two matrix differentials. Thus the
model meets both requirements. `localChartsAt_of_model` now gives the
common comparison charts.

Finally `specialTransport_of_outsideMap` applies
`specialTransport_of_localCharts` with these charts. It is conditional
on the connected Tamagawa normalization and one adelic homeomorphism
satisfying `OutsideMap` for each admissible representative. Its local
corrections can vary with the place.
