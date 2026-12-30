# Detecting degree two by invariant linear forms

For representations \(A,X\) over a commutative ring \(R\) and an
equivariant linear form \(f:X\to R\) with trivial target action,
`invariantEvaluation` is the contraction
\[
 A\otimes X\longrightarrow A,\qquad a\otimes x\longmapsto f(x)a.
\]
Let \(G\) be finite, take integral coefficients, and suppose that \(A\)
carries a Tate class and \(X\) is finite free over the integers.
`two_zero_of_invariant_forms` proves that the resulting maps from
\(H^2(G,A\otimes X)\) to \(H^2(G,A)\) jointly detect zero. When the
first factor consists of units of a local splitting field, this reduces
vanishing with cocharacter coefficients to a family of scalar tests.

## Detecting norms

Write \(N\) for the norm and \(n=|G|\). Suppose \(x\in X^G\) and
\(f(x)\) is divisible by \(n\) for every invariant linear form. Choose
a basis of the image \(NX\), free as a submodule of a finite free module
over a principal ideal domain. Its coordinate forms composed with
\(N:X\to NX\) are invariant. The hypothesis shows that \(Nx=ny\)
for some \(y\in NX\). Since \(Nx=nx\), cancellation gives \(x=y\).
`norm_of_invariant_forms` proves this over a characteristic-zero
principal ideal domain. `zero_of_invariant_forms` uses the description
of Tate degree zero by invariants modulo norms and naturality of the
class map to apply it over the integral scalar ring.

## Passing to degree two

Under the natural comparison from ordinary cohomology to Tate
cohomology in degree two, write the class as the cup product of the
Tate class with a degree-zero class for \(X\), using `freeTensorCup`.
The hypothesis of zero contraction gives zero after applying
\(1\otimes f\), since the right unit map is an isomorphism. Naturality
of the cup product and injectivity of cup with the Tate class for the
trivial lattice show that every \(f\) kills the degree-zero class.
The preceding norm argument now gives the conclusion.

`tensor_two_zero_of_norms` records the direct vanishing result if every
invariant vector of \(X\) is a norm. In this case the proof only needs
freeness, since the degree-zero Tate group already vanishes.
