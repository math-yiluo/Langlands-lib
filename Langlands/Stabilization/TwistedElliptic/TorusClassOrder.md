# Orders in the class cohomology sequence of three tori

For a torus $T$ put $C_T=T(\mathbb A_{\overline F})/T(\overline F)$,
with `GeomAdeles F` used for the geometric adelic algebra. Write
$C_T^i=H^i(F,C_T)$ for continuous Galois cohomology with discrete
coefficients. For an exact sequence $K\xrightarrow{k} B\xrightarrow{\pi} H$
of tori, `TorusClassOrder.card` proves

$$
  |C_K^1|\,|C_H^1|=N\,|C_B^1|\,L,\qquad
  N=[C_H^0:\pi C_B^0]>0,\quad L=[X_F(K):k^*X_F(B)]
$$

given $L>0$. Here $X_F$ denotes rational characters. This is a consequence
of the order formula for a [shifted pair](CentralPairSequence.md) and the
[degree-two kernel calculation](TorusClassTwoKernelProof.md).

## From the pair to the quotient

`pair k` has $C_K$ in degree $-2$ and $C_B$ in degree $-1$.
`AdelicCoefficient.isLocallyConstant_classes` supplies continuity of the
actions. By [`classes_exact`](SplitClassQuotient.md) the maps on classes
are injective at the first term, exact in the middle and surjective at
the last term. The projection to $C_H$ in degree $-1$ thus induces a
bijection on total degree zero by
[`project_bijective`](CocenterComplex.md). This gives `quotient_card`.

## The two kernels

For the kernel on first cohomology apply `first_kernel_card` to the
preimage $M$ of $C_H^0$ in $C_B$. An element $b$ belongs to $M$ exactly
when every $\sigma b/b$ is in the image of $k$. The projection $p$ from
$M$ to $C_H^0$ is onto. The subgroup $p^{-1}(\pi C_B^0)$ consists of the
$b$ for which $b/k(a)$ is fixed for some $a\in C_K$. Indeed a fixed
lift $b'$ of $p(b)$ gives $b/b'=k(a)$ by exactness, and conversely such
a quotient gives the lift. Taking the index along $p$ therefore gives
$N$. Its positivity follows from finiteness of $C_K^1$ by
[`torusClassH1Finite`](AmbientClassFiniteProof.md).

The map on second cohomology is `classTwoMap k` on total degree zero.
Its kernel has order $L$ by `torusClassTwoKernel`. Substitution of both
kernel orders and `quotient_card` in `pair_card` proves the formula.
