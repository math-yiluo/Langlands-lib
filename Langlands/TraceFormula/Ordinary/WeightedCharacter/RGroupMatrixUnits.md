# Matrix units of the lifted R-group action

The finite group calculation here is derived from the decomposition in
Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993), §2,
pp. 87–88, between (2.2) and (2.3). It explains the dual multiplicity
spaces by means of explicit matrix units. The identities hold in any
unital complex algebra $A$, including the bounded operators on the
induced Hilbert space.

## The finite sums

Let $E$ be a finite group with central subgroup $Z$ and character $\chi$
of $Z$. Suppose that $R:E\to A$ is multiplicative, preserves the identity
and sends $z$ to $\chi(z)^{-1}1$. For a label $a$ let $M_a(g)$ be the
matrix of the chosen irreducible representation of central character
$\chi$, in the basis used by `RGroupTrace`. Let $d_a$ be its dimension.
`unitOp R a i j` is
\[
  e^a_{ij}=\frac{d_a}{|E|}\sum_{g\in E}M_a(g)_{ij}R(g).
\]
The coefficient is evaluated at $g$ because the multiplicity action is
the dual. Its matrix at $r$ is $M_a(r^{-1})^{\mathsf T}$.

## Identities

`MatrixUnitsStatement` asserts
\[
 \sum_{a,i}e^a_{ii}=1,\qquad
 R(r)e^a_{ij}=\sum_k M_a(r^{-1})_{ik} e^a_{kj},\qquad
 e^a_{ij}e^a_{kl}=\delta_{jk} e^a_{il}.
\]
Products between distinct labels vanish. An element of $A$ commutes
with all $R(g)$ precisely when it commutes with all these matrix units.
Some entire blocks can vanish. The identities do not assert that the
operator span has dimension $|E/Z|$ or that every constituent occurs.
