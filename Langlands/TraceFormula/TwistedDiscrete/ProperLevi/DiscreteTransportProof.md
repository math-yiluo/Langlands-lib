# Rational transport on the full discrete inducing spaces

Write $X,Y$ for the data of the two parabolics $P,Q$ with common Levi
$M$, and $K$ for the given maximal compact. For the rational transport
$\tau$ and character $\chi$ of `DiscreteTransportStatement`, put
$$
  Tv(g)=\chi(\tau^{-1}g)v(\tau^{-1}g).
$$
The theorem `discreteTransport_of` derives the equivalence of continuous
section conditions at any prescribed norm from `InducingFormPullbackStatement`,
`InducedRealizationStatement` and `InducedTransportNormStatement`.
The theorem `discreteTransport` applies this argument with
`inducingFormPullback`, `inducedRealization` and `inducedTransportNorm`,
proving the change of variables described in
[DiscreteTransportStatement](DiscreteTransportStatement.md).

## Images of the generators

For a square-integrable inducing form $v$ for $X$, first use the compact
$L=\tau K$ on the target. The rational isomorphism on parabolics carries
the Iwasawa decomposition to one for $Q$ and $L$. Maximal compactness is
preserved by the adelic topological isomorphism. Choose compatible Iwasawa
measure data for $L$ by `wavePacketIwasawaCompatibleMeasureExistence`.
The form pullback comparison now applies with the inverse maps on the
parabolic, Levi and radical. It gives an inducing form $w=Tv$ for $L$.

To return to $K$, choose an element $b$ conjugating the infinite part
of $L$ to that of $K$, and let $s$ be its image in the adelic group.
For the two Iwasawa heights of $Q$, the difference
$$
  d(g)=H_L(gs)-H_K(g)
$$
takes only finitely many values $u_i$. By `exists_cutoff_family` the
functions $f_i(g)=\mathbf{1}_{d(g)=u_i}w(gs)$ satisfy the automorphic
conditions for $K$. Each is a square-integrable inducing form for $K$
by `squareIntegrable_cutoff`, which compares the weights on the fibre
where the shift in height is fixed. The required nonvanishing of the
target weight follows from its unit integral. For each $g$ exactly one
index has $d(g)=u_i$, so the sum of the $f_i$ is $g\mapsto w(gs)$.
Closure of the forms under finite sums proves `change_compact` without
any conjugacy condition at finite places.

Realize this translated form as a vector of `Y.Space` and apply the
right action of $s^{-1}$ from `InducedRealizationStatement`. Its
translation formula gives a vector represented by $w$ (`generator_image`).

## Weighted approximation

Let $R_X,R_Y$ denote induced restrictions with their respective weights.
For a continuous $v$ with the left invariance and split equivariance of
$X$, the character is trivial on both relevant subgroups, so $\chi v$
satisfies the same conditions. The weighted transport comparison applied
to $\chi v$ gives the target conditions for $Tv$ and
$$
  \|R_Y Tv\|_2=\|R_X(\chi v)\|_2=\|R_Xv\|_2.
$$
The last equality uses measurability of the restrictions and $|\chi|=1$.
The comparison in `transport_norm` uses extended norms, so it also gives
finiteness on the target when $v$ represents a vector on the source.

Suppose $v$ represents $h\in X.\mathrm{Space}$. The classes represented
by inducing forms constitute a submodule because the forms themselves do.
Hence $h$ can be approximated arbitrarily closely by the class of a single
form $v_0$ (`approx_form`). By the generator argument $Tv_0$ represents
a vector in the target discrete space. Applying the norm comparison to
$v-v_0$ gives exactly the same approximation error for $Tv$ by $Tv_0$,
since $T(v-v_0)=Tv-Tv_0$. Closedness puts the class of $R_Y Tv$ in the
target discrete space. Its norm is $\|h\|$ (`section_image`).

## Inverse transport

Invert the four rational isomorphisms. For chart compatibility, the
reverse linear change of parameter coordinates is measurable and composes
with the given change to the identity by the Levi retraction identities.
Pushing volume forward along this composition proves the reverse measure
comparison. The character $\psi=(\chi\circ\tau^{-1})^{-1}$ is continuous.
Its three triviality conditions follow respectively from functoriality of
the canonical rational subgroup, the transport of the parabolic quotient
subgroup and functoriality of the canonical split subgroup under the
inverse Levi isomorphism. Applying `section_image` with $\tau^{-1},\psi$
recovers $v$ pointwise and preserves the prescribed norm in reverse.
