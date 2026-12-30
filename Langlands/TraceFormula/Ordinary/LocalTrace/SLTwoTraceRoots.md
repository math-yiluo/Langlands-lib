# The two eigenvalues over a regular split trace

For a nontrivially normed field $F$, `fieldTrace` is the function
$u\mapsto u+u^{-1}$. The set `splitTraces` consists of $z$ for which
$X^2-zX+1$ has a root in $F$. Such a root is nonzero, and division by the
root identifies these traces with the image of $F^\times$ under `fieldTrace`.
For an element of $\mathrm{SL}_2(F)$ this condition on the trace is exactly
membership in the complement of `ellipticSet`.

`regularEigenvalues` removes zero and the elements equal to their inverse.
The excluded set is $\{0,1,-1\}$, so the remaining domain is open. Over the
trace of each regular $u$, the factorization

$$X^2-(u+u^{-1})X+1=(X-u)(X-u^{-1})$$

shows that the fiber on this domain consists of precisely the two distinct
points $u$ and $u^{-1}$. Removing the exceptional eigenvalues can only lose
split traces in $\{2,-2\}$, a null set for measures vanishing on singletons.
The strict derivative at any nonzero $u$ is $(u-u^{-1})u^{-1}$ by the sum
and inverse rules. These identities derive the multiplicity and derivative
used for changing from eigenvalue to trace in split integration.
