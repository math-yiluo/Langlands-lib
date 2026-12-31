# From pointwise kernel conditions to matrix entries

Let $X$ be any parameter type and $S$ any complex vector subspace of
functions on $X$. In an Iwasawa chart, fix a compactly supported continuous
test that is both `LeftFinite` and `RightFinite`. The latter means that
$k\mapsto f(gk)$, as $g$ varies, lies in a fixed finite-dimensional space
of functions on the chart compact subgroup. Use fixed Levi and unipotent
measures finite on compact sets and a finite measure on the compact subgroup.
For each $x\in X$ let $w_x$ be a continuous inducing weight.

Suppose every function $x\mapsto B_x(k,l)$ of the parameter given by a
pointwise entry of the inducing kernel belongs to $S$. Then
`operator_entry_mem` gives
$$
x\longmapsto \langle u,\operatorname{operator}(w_x)v\rangle\quad\in S
$$
for arbitrary fixed $L^2$ vectors $u,v$. No closure of $S$ under limits or
integration is needed.

The key observation `functional_mem` concerns a family of continuous profiles
in a finite-dimensional space. The linear functionals taking that family to
functions in $S$ form a subspace of its dual. When this subspace contains
the point evaluations its common kernel vanishes. Finite-dimensional duality
makes it the whole dual. Apply this first to the rows, with the functional
integrating the row against $v$, and then to the continuous output profiles,
with the functional pairing their $L^2$ classes with $u$. The finite spaces
come from pulling the translate spaces back to continuous functions. Closedness
of those finite spaces permits the kernel and output integrations.

`rightFinite_ordinary` verifies right finiteness for ordinary adelic Hecke
tests when the compact subgroup projects into the specified compact at
infinity. Its finite projection meets only finitely many right-level cosets.
Each representative uses the same finite space of archimedean coefficients.

This is an internal reduction for applying the estimates for the outside
factors of Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and Lemma 3.2,
pp. 42–45, to matrix entries in the compact picture.
