# Approach to the identity off the restricted root walls

The theorem `Langlands.TraceFormula.Local.arthurApproach` proves
[`ArthurApproachStatement`](ArthurApproachStatement.md). Every neighbourhood of
$1$ in the split torus $(F^\times)^T$ contains a point off all the restricted
root walls. This justifies using the neighbourhood filter within `offRootWalls`
for the perturbations in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.2(2), p. 186. The theorem establishes that the
filter is nontrivial. Convergence of the weighted integrals is a separate issue.

Let $F$ be a nonarchimedean local field, $R$ a finite set in a finite-dimensional
real inner product space, $a$ a subspace and $T$ a finite index type. Write
$S$ for `(restrictedRoots a R).erase 0`. The hypothesis on the supplied
characters is $\chi_\alpha\ne 0$ in $\mathbb Z^T$ for every $\alpha\in S$.
The proof finds a single one-parameter subgroup on which only finitely many
parameters can lie on any of the walls.

## A common integral direction

In `exists_integral_direction`, number the coordinates by a bijection
$e:T\simeq\{0,\ldots,|T|-1\}$. For each $\alpha\in S$ form

$$
p_\alpha(X)=\sum_{i\in T}\chi_\alpha(i)X^{e(i)}\in\mathbb Z[X].
$$

The coefficient at $e(i)$ is exactly $\chi_\alpha(i)$, so each polynomial is
nonzero. Their product is nonzero and has only finitely many roots. Choose an
integer $s$ where the product does not vanish and put $\mu(i)=s^{e(i)}$. Then

$$
k_\alpha=\sum_i\chi_\alpha(i)\mu(i)=p_\alpha(s)\ne0
\qquad(\alpha\in S).
$$

For $S=\varnothing$ the product is $1$ and there are no conditions on $s$.

## Restricting the wall equations

Define $\psi:F^\times\to(F^\times)^T$ by $\psi(x)_i=x^{\mu(i)}$. Integer powers
are continuous on units, so $\psi$ is continuous and $\psi(1)=1$. Combining the
powers in `LogGerm.eval` gives $\chi_\alpha(\psi(x))=x^{k_\alpha}$. The wall
condition in `perturbationBase` is $|y-y^{-1}|_F=0$ for $y=x^{k_\alpha}$.
It implies $y=y^{-1}$ and hence $x^{2k_\alpha}=1$. Thus $\psi$ maps

$$
G=\{x\in F^\times\mid \forall\alpha\in S,\ x^{2k_\alpha}\ne 1\}
$$

into `offRootWalls R a F χ`.

## Approaching the identity

The lemma `localField_nhdsNE_neBot` shows that $F$ has no isolated points.
If $\{0\}$ were open, the valuative neighbourhood basis would give a ball
$\{y\mid v(y)<v(b)\}$ contained in $\{0\}$, with $v(b)>0$. Nontriviality of
the valuation supplies $r$ with $0<v(r)<1$. Then $rb$ is a nonzero point of
this ball, a contradiction. Translation gives the result at every point.

Under the topological embedding `Units.isEmbedding_val₀` of $F^\times$ in $F$,
the image of $G$ contains the complement of

$$
D=\{0\}\cup\bigcup_{\alpha\in S}\{y\in F\mid y^{|2k_\alpha|}=1\}.
$$

Indeed, a negative exponent gives the same equation after taking inverses.
Each $|2k_\alpha|$ is a positive integer, so `Polynomial.nthRoots` gives a
finite set of solutions. This works even when the characteristic of $F$
divides the exponent, since repeated roots do not affect finiteness.

By `Dense.sdiff_finite`, the complement of $D$ is dense in $F$. The embedding
therefore gives $1\in\overline G$ in $F^\times$. Continuity of $\psi$ now puts
$1=\psi(1)$ in the closure of `offRootWalls R a F χ` by `map_mem_closure`.
Finally `mem_closure_iff_nhdsWithin_neBot` gives the required nontrivial filter.
