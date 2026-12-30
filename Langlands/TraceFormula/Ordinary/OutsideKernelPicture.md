# Compression of the scalar kernel to inducing sections

This calculation supplies a trace comparison for the induction from a torus
used with the outside coefficients in Arthur, *A stable trace formula I*,
§3, pp. 42–45. It is derived from the Iwasawa and operator results below.

For an Iwasawa chart $I$ with Levi $M$, radical $U$ and compact subgroup
$K$, let $w$ be a continuous complex scalar function on $M$.
`sections` consists of the continuous functions on $G$ satisfying
\[
 \phi(i(m)ug)=w(m)\phi(g).
\]
`picture` is the closure of their restrictions to $K$ in $L^2(K,dk)$.
For the kernel calculation, take second countable locally compact Hausdorff
groups with Borel measures, left Haar measures $dm,du$, a finite measure
$dk$, a continuous compactly supported test $f$ on $G$, and assume
$w(mn)=w(m)w(n)$.

## The range

For $l\in K$, `columnSection` extends the $l$-th column to
\[
 g\longmapsto \int_{M\times U} w(m)f(g^{-1}i(m)ul)\,dm\,du .
\]
On a compact neighborhood $S$ of any $g$, the integrand vanishes
outside the inverse image of $S\,\operatorname{tsupp}(f)\,K$ under
$(m,u)\mapsto i(m)u$. This set of pairs is compact by the closed
embedding property, giving continuity of the integral.

`column_covariant` transports the integral to $P=i(M)U$ by
`IwasawaChart.leviHomeomorph`. The measure there is left invariant by
`isMulLeftInvariant_levi`. Translating the integration variable by $i(m)u$
multiplies its Levi coordinate on the left by $m$, so multiplicativity
of $w$ gives the section law. The continuous functions on $K$ whose
$L^2$ classes belong to `picture` form a closed linear subspace containing
the columns. Applying `profile_mem` to this subspace proves `operator_mem`
for every input in $L^2(K,dk)$.

## Convolution and trace

`sectionOperator` is the orthogonal compression to `picture`.
By the range result, compression agrees with restriction.
If the product $du\otimes dk$ satisfies the Iwasawa formula for $dm$
and a left invariant $dg$, `operator_section` shows that on the dense
space of section restrictions the output is represented by
$k\mapsto\int_G f(g)\phi(kg)\,dg$.

If the full operator is trace class, `sectionOperator_trace` gives trace
class on `picture` and equality of the two traces. Indeed the compression
to the orthogonal complement is zero by the range result, and
`operatorTrace_orthogonalCompression_add` adds the two diagonal traces.
This comparison concerns the integrated operators. It does not assert
unitarity of right translation for arbitrary $w$.
