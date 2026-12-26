# Proof of the endoscopic sign comparison

`endoscopicSign` proves `EndoscopicSignStatement` (module `EndoscopicSign`)
by the reciprocal eigenvalue argument of Arthur, *The Endoscopic
Classification of Representations*, §4.6, pp. 225–227, which Mok, §5.8,
pp. 148–149, also uses.

## The matrix identity

`determinant` proves the first part, `Determinant`. Let $s$ preserve the
nonsingular form $J$, and let `D : Spectrum s` give an eigenbasis $B$ with
$sB=B\operatorname{diag}(d_i)$.

`paired` derives reciprocal eigenvalue pairing from the invariant form. In
the eigenbasis the form has matrix $K=B^tJB$, whose determinant is nonzero.
Invariance $s^tJs=J$ gives $\operatorname{diag}(d)\,K\,\operatorname{diag}(d)=K$,
so $d_{\pi(i)}K_{\pi(i),i}d_i=K_{\pi(i),i}$ for every permutation $\pi$ and
index $i$. Choose a nonzero term of the expansion of $\det K$ over
permutations (`Matrix.det_apply'`). Its permutation $\pi$ has
$K_{\pi(i),i}\ne0$ for every $i$, hence $d_id_{\pi(i)}=1$. No involution
on individual eigenvectors is chosen.

`product` turns the pairing into the sign. Put $f_i=1$ when $d_i=1$ and
$f_i=1-d_i$ otherwise, so every $f_i$ is nonzero. Since $d_i=1$ exactly
when $d_{\pi(i)}=1$,
$$
-d_i f_{\pi(i)}=\begin{cases}-f_i&d_i=1,\\ f_i&d_i\ne1.\end{cases}
$$
Multiplying over $i$, reindexing $\prod_i f_{\pi(i)}=\prod_i f_i$ along
$\pi$ and cancelling this nonzero product gives
$\prod_i(-d_i)=(-1)^{\#\{i:d_i=1\}}$. Finally $\det s=\prod_i d_i$ by the
determinant of $sB=B\operatorname{diag}(d)$ and $\det B\ne0$, so
$\det(-s)=\det(-\operatorname{diag}(d))=\prod_i(-d_i)$.

## The adjoint factors in the reduced product

Fix $k$ in `R.minus`, so $\nu_k(-I)=-I$ and $\mu_k$ is symplectic.

`distinguished` shows $\lambda_k(s_\psi)=-I$ for the distinguished
representative `ψ.distinguished`. Fix the first index $j$ of the
$\mu_k$-factor and the first index $b$ of the $\nu_k$-factor (both
dimensions are positive). Then `AdjointBasis.parameter_action` at $(1,-I)$
gives $-v_{i,j,b}$ for the conjugate of the basis vector $v_{i,j,b}$, while
`AdjointBasis.centralizer_action` gives $\sum_a\lambda_k(s_\psi)_{a,i}v_{a,j,b}$.
The vectors $v_{a,j,b}$ are linearly independent (`AdjointBasis.independent`),
so the coefficients agree entry by entry.

`orthogonal` extracts a nonsingular invariant form for $\lambda_k$ from
`AdjointFactor.forms`. Its first alternative requires $\nu_k(-I)=I$, which
contradicts $\nu_k(-I)=-I$ at a diagonal entry, since $1\ne-1$; the second
alternative supplies an invertible $J$ with
$\lambda_k(s)^tJ\lambda_k(s)=J$ for all $s$.

## The two characters

The second clause of `AdjointSignStatement` writes `R.value` as the product
of $\det\lambda_k$ over `R.minus`. Then

- `atDistinguished`: at `ψ.distinguished` each factor is
  $\det(-I)=(-1)^{\dim\lambda_k}$, so `R.value ψ.distinguished` is
  $-1$ to the power `Fintype.card (Coordinates R)`;
- `atTranslate`: at `ψ.distinguished * s` each factor is
  $\det(-\lambda_k(s))$, which by `determinant` and `orthogonal` is $-1$
  to the number of $+1$ eigenvalues in the chosen spectrum, so the total
  exponent is the cardinality of the disjoint union of the fixed indices.

`endoscopicSign` applies `atDistinguished` to `R'` and `atTranslate` to `R`
with the spectra of `Restriction.spectrum`. The equivalence
`Restriction.fixed` equates the two exponents (`Fintype.card_congr`), so
`R'.value ψ'.distinguished = R.value (ψ.distinguished * s)`. The first
clause of `AdjointSignStatement` rewrites each side as the chosen character
evaluated at the component of its argument. Since `ψ.s` is by definition
`ψ.proj ψ.distinguished`, `map_mul` splits the component of the product
into `ψ.s * ψ.proj s`, and injectivity of the cast from $\mathbb Z$ to
$\mathbb C$ gives equality of the two units of $\mathbb Z$.
