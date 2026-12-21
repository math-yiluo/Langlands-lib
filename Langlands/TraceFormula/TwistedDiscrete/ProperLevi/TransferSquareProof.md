# The transfer square for standard operators at zero

`transferSquare` proves `TransferSquareStatement`. For the two given realized
transfers $T,T'$ and standard changes of parabolic $A,B$ at zero, it proves
$$
T'(Ax)=B(Tx)
$$
on the completed source space. Both transports induce the same automorphism
$\tau(g)=d\theta(g)d^{-1}$ of the adelic group. The proof uses the hypotheses
on the characters exactly in the section coordinates of the realized actions.

## An auxiliary translate

Fix an inducing form $v$ for $X$. Write
$$
 \chi(g)=\frac{\xi(g)\omega(g)}{\xi(\tau(g))},\qquad
 W=(\chi v)\circ\tau^{-1}.
$$
`TransferSquareSection` checks the rational and split-component triviality
of $\chi$ and applies `inducingFormPullback` to obtain an inducing form $W$
for $Y$ with compact $L=\tau(K)$. The character is also trivial on the
unipotent radical of $X'$.

By `TransferSquareCompact`, there are a right translate $t$, inducing forms
$u_i$ for $Y$ with compact $K$, and linear functionals $\ell_i$ such that
$$
 W_{\lambda,L}(yt)=\sum_i e^{\ell_i(\lambda)}(u_i)_{\lambda,K}(y).
$$
Take $b=td$ in the section formula of `TransferSquareReduction`. The argument
$\theta^{-1}(d^{-1}yb)$ is then $\tau^{-1}(yt)$. Cancelling the character
factors gives `value`, namely $V(y)=\xi(t)W(yt)$ for the transferred
section $V$ at $b$. At parameter zero this is $\xi(t)\sum_i u_i(y)$, hence
$V$ belongs to the submodule of square-integrable inducing forms for $Y$.

## The two expansions

Fix $y$ and set $x=\tau^{-1}(yt)$. For $r$ in the radical of $X'$, the
transport of twists and the compact comparison at $\tau(r)y$ give
$$
 \chi(x)v_{\tau^*\lambda,K}(rx)=
 \sum_i e^{\ell_i(\lambda)}(u_i)_{\lambda,K}(\tau(r)y).
$$
Here $\tau^*$ is restriction along the parabolic isomorphism for $X$ and
$Y$. Choose a regular expansion for each $u_i$ using compatibility of $Y$
and $Y'$. Denote the values at zero of the chosen expansions of $v,V,u_i$
by $v_0',V_0',u_{i,0}'$, respectively.

`TransferSquareComparison.compare_zero` turns the last identity into
$\chi(x)v_0'(x)=\sum_i u_{i,0}'(y)$. It uses the quotient change of variables
of `TransferSquareTransport` where the integrals converge and the meromorphic
identity of `TransferSquareContinuation` to reach zero. Applying `sum_zero`
to $\xi(t)^{-1}V=\sum_i u_i$ identifies the same sum with
$\xi(t)^{-1}V_0'(y)$. Thus $V_0'$ is the transfer at $b$ of $v_0'$, by
`value` again. This proves `ExpansionComparison` without evaluating a
potentially divergent integral at zero.

Finally `transferSquare_of_expansionComparison` passes to the Hilbert
classes. The auxiliary translate is cancelled by equivariance of the target
standard operator and norm preservation. Equality on the represented forms
extends by density, giving the asserted identity for the original moving
element $a$.
