# Simple factors of the multiplicity matrices

Arthur, *The Endoscopic Classification of Representations*, §4.6,
p. 215, Lemma 4.6.1, and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, §5.8, pp. 141–142,
Lemma 5.8.1, take the factors $\lambda_\kappa$ on the centralizer side
of the adjoint decomposition to be irreducible. `MultiplicitySplittingStatement`
is a finite-dimensional criterion for this step in matrix coordinates.
The adjoint-closure hypothesis and the choice of a Frobenius complement
are part of this derivation.

Let $I,J$ be finite sets and let $A_g,B_g$ be complex square matrices
on the respective index sets for each $g$ in a common type $G$. The
operator on the multiplicity matrix $X$ is
$$X\longmapsto A_g X B_g^t.$$
The hypothesis `Closed` requires for each $g$ a **single** $h$ such that
$A_h=A_g^*$ and $B_h=B_g^*$, where the star denotes conjugate transpose.
No multiplication on $G$ is required. In a group representation this
condition concerns the joint image of the two representations.

For every invariant subspace $S$ the statement gives an invariant direct
complement consisting exactly of the $X$ with
$\operatorname{tr}(Y^*X)=0$ for all $Y\in S$. It also gives a finite
family of nonzero invariant subspaces with no proper nonzero invariant
subspace. The sum map from their product into the matrices is injective
with range $S$. This is `Splits`, allowing an empty family for $S=0$.

For a square with $A=B$, closure of the image of $A$ under conjugate
transpose suffices to split the subspace $X^t=\eta X$ for every complex
$\eta$, including the symmetric and alternating cases. Application to a
particular centralizer requires verifying the closure condition in the
chosen bases. The statement makes no choice of dual partners for the
simple factors.
