# Quadratic and cyclotomic data for the degree-four unitary test

`PairExpansionUnitaryArithmeticStatement` asks for a separable quadratic field
$E/\mathbb Q$ embedded by $j$ in the algebraic closure, and two nondegenerate
Hermitian forms in dimension four. Their inverse Gram matrices after applying
$j$ are
\[
 P=\operatorname{diag}(1,1,1,-1), \qquad i J=i\begin{pmatrix}
 0&0&0&1\\0&0&-1&0\\0&1&0&0\\-1&0&0&0
 \end{pmatrix},\qquad i^2=-1.
\]
A locally constant predicate $\varepsilon$ on the absolute Galois group
distinguishes automorphisms inducing the nontrivial conjugation on $E$ from
those fixing $j(E)$. The statement also requires an involution $\sigma$ with
$\varepsilon(\sigma)$ and a scalar $a$ satisfying $a^4=-1$ and
$\sigma(a)a=1$.

This is an internal arithmetic step in testing the special prenorm condition
for the elliptic pair expansion. The intended choice is the fourth cyclotomic
field and complex conjugation, with $a$ an eighth root of unity. Multiplication
by $i$ converts the alternating matrix into a Hermitian one. The scalar cancels
from the Galois equation in `PairExpansionUnitarySplittingStatement`, leaving
the alternating matrix itself in that equation. The assertion here concerns
the forms and Galois data only.
