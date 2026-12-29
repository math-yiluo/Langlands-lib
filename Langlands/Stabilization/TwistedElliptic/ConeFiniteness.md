# Finiteness for a two-term complex

Let $D=[A\xrightarrow{f}B\to C]$ have degrees $-2,-1,0$, with $C$ trivial.
Use the multiplicative, locally constant cochains of `TotalZero` for a group
$\Gamma$ with a topology. The complexes `degreeOne` and `degreeTwo` place
a single group in degrees $-1$ and $-2$, respectively. Their total degree
zero groups are denoted by `H1` and `H2`.

The argument is the part of the cohomology sequence for a two-term complex
needed to bound its middle group. `fromDegreeOne` induces the inclusion of
$B$-cocycles and `toDegreeTwo` projects to the $A$-cocycle. Write a total
cycle as $(a,b)$, suppressing its trivial last coordinate. Its equations
are $\partial a=1$ and $\partial b=f(a)$.

* If $a=\partial u$, then $b/f(u)$ is a 1-cocycle. Its image represents the
  original class since their ratio is the total boundary of $(u,1)$.
  Thus `ker_toDegreeTwo_le` bounds the kernel by the image of $H^1(\Gamma,B)$.
* If an equivariant $g:B\to A$ satisfies $g(f(x))=x^n$, applying $g$ to
  $\partial b=f(a)$ gives $a^n=\partial(g\circ b)$. Hence
  `pow_toDegreeTwo_eq_one` places the image in $H^2(\Gamma,A)[n]$.

`finite_H0_of_quasiSection` concludes by finiteness of the kernel and image,
assuming the two bounding groups are finite. These computations use the
explicit boundary formula of `TotalZero` and require no comparison between
models of continuous cohomology.
