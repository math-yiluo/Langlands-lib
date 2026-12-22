# A second place in the product of distributions

`TwoPlaceProductStatement` is a linear algebra step for the factorizations in Arthur, *The endoscopic classification of representations*, §5.4, pp. 290–291 before (5.4.7), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §6.4, p. 183 before (6.4.17). The place selected by condition (c) on pp. 285 and 178 respectively is archimedean. An auxiliary finite place used to define the global form by `FinitePlaceProductStatement` can therefore be kept distinct from that place.

Let the symmetric adelic module admit products of slices at a finite place $p$ and at another place $q$. A `TwoPlaceForms` consists of linear functionals $a,b,c$ on functions on the groups at $p$, at $q$, and away from both, respectively. They are defined on the full function spaces so that all partial evaluations make sense. In an application by extension of local distributions one must identify their restrictions on the relevant functions.

Write $i_p,i_q$ for the local inclusions, and take $z$ in the kernel of both projections. The two complementary forms in the statement are

$$
 g\longmapsto c\bigl(z\mapsto b(y\mapsto g(i_q(y)z))\bigr),\qquad
 h\longmapsto c\bigl(z\mapsto a(x\mapsto h(i_p(x)z))\bigr).
$$

The Lean expressions use `awayPart` to type the arguments in their single-place kernels. The global linear form specified at $p$ by $a$ and the first complementary form takes on a $q$-product the value of $b$ on the local test times the second complementary form on its partner. This result uses neither a density theorem nor a spanning hypothesis at $q$. It makes no assertion about continuity or independence of the extensions on arbitrary tests.
