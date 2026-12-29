# Irreducibility and central sign of the Arthur symmetric powers

`Langlands.Stabilization.StandardModel.arthurPower` proves
[`ArthurPowerStatement`](ArthurPower.md) for every degree $m\geq 0$.
Write $A_m(b)$ for the matrix of `GlobalGL.arthurHom` in dimension $m+1$,
$e_i$ for the $i$-th coordinate vector, and $v_m(p,q)$ for `power m p q`.
In increasing order of degree, its coordinates are

$$
  v_m(p,q)_i=\binom mi p^{m-i}q^i,\qquad 0\leq i\leq m.
$$

## Spanning and the matrix action

The lemma `detect` uses `Polynomial.funext` over the infinite field $\mathbb C$.
If $\sum_i t^i x_i=0$ for every $t$, the polynomial $\sum_i x_i X^i$ is
zero, so taking coefficients gives $x_i=0$ for each $i$.

In `spans`, let $\varphi$ be a linear form annihilating the span of the
$v_m(1,t)$. Expanding these vectors in the $e_i$ gives

$$
  0=\varphi(v_m(1,t))=\sum_{i=0}^m t^i\binom mi\varphi(e_i).
$$

By `detect` each coefficient vanishes. Since $i\leq m$, the binomial
coefficient is positive and has nonzero image in $\mathbb C$. Thus
$\varphi$ vanishes on the basis and hence on every vector. The double
annihilator criterion now gives the whole space as the span.

By `GlobalGL.arthurEntry`, column zero of $A_m(a)$ consists of the
coefficients of $(a_{00}+a_{10}X)^m$. The binomial theorem gives
$A_m(a)e_0=v_m(a_{00},a_{10})$ in `first`. If $(p,q)\ne(0,0)$,
complete it to the first column of $a\in\mathrm{SL}_2(\mathbb C)$ by
choosing second column $(0,p^{-1})^t$ when $p\ne 0$ and $(-q^{-1},0)^t$
otherwise. The multiplication law of [the matrix representation](../../Endoscopy/Parameter/BlockRealization.md)
then gives

$$
 A_m(b)v_m(p,q)=A_m(ba)e_0
 =v_m(b_{00}p+b_{01}q,\ b_{10}p+b_{11}q).
$$

`plane` also checks the zero column. In positive degree its pure
power is zero. In degree zero `plane` computes the sole entry of $A_0(b)$
as $1$, so this matrix fixes $v_0(0,0)=e_0$.

## Invariant subspaces and the central element

In `simple`, choose $x\ne 0$ in a nonzero invariant subspace $U$. For
$u(t)=\left(\begin{smallmatrix}1&t\\0&1\end{smallmatrix}\right)$, the
constant coefficient of the column polynomial in position $i$ is $t^i$.
Thus `constant_term` gives $(A_m(u(t))x)_0=\sum_i t^i x_i$. By `detect`
some $t$ makes this nonzero. Put $y=A_m(u(t))x\in U$.

For $z\ne 0$, [the diagonal formula](../../Endoscopy/Parameter/ArthurBlocksProof.md)
`ArthurBlocks.arthurEntry_diag2` gives the identity proved in `diagonal`

$$
  \bigl(z^m A_m(\operatorname{diag}(z^{-1},z))y\bigr)_i
    =z^m(z^{-1})^{m-2i}y_i=z^{2i}y_i.
$$

The left side gives the coordinates of a vector in $U$. The right side
extends continuously to $z=0$ with value $y_0e_0$ as a vector. The
finite-dimensional subspace $U$ is closed, so this limit belongs to $U$.
Since $y_0\ne 0$, it follows that $e_0\in U$. The lower unipotent matrices
with first column $(1,t)^t$ send $e_0$ to $v_m(1,t)$ by `first`.
Their span is the whole space. This proves `SimpleFactor (rep m)`.

Finally, `central` applies the same diagonal formula to $-I$. All off-diagonal
entries vanish and the diagonal entries are $(-1)^{m-2i}=(-1)^m$, using
$(-1)^2=1$ and the integer power laws for negative as well as positive weights. Hence $A_m(-I)=(-1)^m I$.
