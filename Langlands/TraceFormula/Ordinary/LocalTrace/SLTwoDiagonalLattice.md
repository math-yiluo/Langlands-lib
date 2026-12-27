# Height lattice of the split diagonal Levi

In the coordinate \(a\) of \(\operatorname{diag}(a,a^{-1})\), the
height in `SLTwoTruncation` is \(\log\|a\|\). This page derives the
normalization used in `SLTwoWeightComparison` and product coordinates
for the corresponding character integral. The calculation is internal
to the split rank one case of the ordinary local trace formula.

`mem_lattice_iff` proves that taking the additive subgroup generated
by the logarithmic norms adds no new points. The range is itself a
subgroup, by multiplication and inversion.

Suppose \(F\) is a nontrivially normed locally compact ultrametric
field. The open unit ball is closed by ultrametricity, and it lies
inside the compact closed unit ball. Thus the norm attains its maximum
there at some \(p\). This maximum is strictly positive by nontriviality.
Put \(\ell=-\log\|p\|>0\). For every positive lattice point \(t\),
its negative is \(\log\|x\|\) for some \(x\) in the open unit ball.
Maximality gives \(-t\le\log\|p\|\). By the least positive element
criterion for subgroups of the real line,
\[
 \operatorname{lattice}(F)=\mathbb Z\ell .
\]
This proves `nonempty_uniformizer`. The structure `Uniformizer F`
retains a field unit of norm less than one and the displayed equality.

For any such choice, `Uniformizer.log_norm` reads
\(\log\|x\|=-\operatorname{ord}(x)\ell\). Uniqueness gives additivity
of the order under multiplication and \(\operatorname{ord}(p^n)=n\).
The subgroup `normOne F` of units of norm one is compact by identifying
its image in the field with the unit sphere, and open by ultrametricity.
All nonzero spheres are open, so the order is locally constant.
`Uniformizer.split` is the topological group isomorphism
\[
 \mathbb Z\times\operatorname{normOne}(F)\longrightarrow F^\times,
 \quad(n,u)\longmapsto p^n u.
\]
Its inverse sends \(x\) to
\((\operatorname{ord}(x),p^{-\operatorname{ord}(x)}x)\). The discrete
topology on the first coordinate yields continuity in both directions.
