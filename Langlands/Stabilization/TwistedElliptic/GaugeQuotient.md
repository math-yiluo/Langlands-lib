# Quotient integration and finite products of gauge measures

Consider an exact sequence of connected reductive groups
$K\xrightarrow{i}B\xrightarrow{\pi}H$ over a number field $F$. Here $i$
is a closed subgroup and $\pi$ is an fppf quotient by its range.
`QuotientIntegrates` compares three adelic measures $dk,db,dh$. For any
measurable functions $f,g$ with values in $[0,\infty]$ such that

$$
g(\pi b)=\int_{K(\mathbb A_F)} f(i(t)b)\,dk(t),\qquad
g|_{H(\mathbb A_F)\setminus\pi B(\mathbb A_F)}=0,
$$

the required equality is $\int g\,dh=\int f\,db$. This extends the
formula of `CentralSequence.Integrates` to a possibly noncommutative
kernel. There is no assumption that $\pi$ is onto on adelic points.

## The cocenter

`CocenterIntegrationStatement` asks for `QuotientIntegrates` when $K$
is the simply connected derived subgroup of $B$, $H$ is the quotient
torus, $db,dh$ satisfy `IsConnectedTamagawa`, and $dk$ has strip
covolume one. Connected reductivity of $B$ is part of the normalization.
This specifies the scale on $K$ directly by `IsCovolume`. It makes no
comparison on $K$ between a strip covolume and a product of local measures.

Here is the motivation. Pullback along $\pi$ identifies the rational
characters, so one expects the same logarithmic strip on taking inverse
image. For integration over rational fundamental domains the relevant
equalities are

$$
H(\mathbb A_F)=H(F)\pi B(\mathbb A_F),\qquad
H(F)\cap\pi B(\mathbb A_F)=\pi B(F).
$$

The first is adelic cocenter factorization. The second is the Hasse
principle applied to a fibre of $\pi$. With these equalities the fibre
above a rational orbit in the strip contributes the covolume of $K$.
The predicted ratio of the strip covolumes of $B$ and $H$ is one.
In the cohomological description of `ConnectedTamagawa` this requires
comparing both the ambient class groups and the localization kernels.
For the former, a maximal torus complex with simply connected derived
group reduces to the quotient torus. For the latter the relevant map is
that of `cocenterHasseEquiv` in `InnerCocenterOrder`. That equivalence
and `Global.adelicCocenterFactorization` are formulated for $F$ in
`Type`, whereas this statement quantifies over $F$ in `Type u`.

## Local gauge products

Write $V_A(s)$ for `GaugeLevel.volume` on a group $A$ with a supplied
level in dimension $d_A$, and let $b_p(d)$ be `gaugeBall p d 1`, the mass
of the open unit ball in the additive parameters. For a positive strip
covolume $v_A$, `GaugeLevel.logFactor` computes

$$
L_A(s)=\log V_A(s)-\log v_A-\sum_{p\in s}\log b_p(d_A).
$$

`GaugeQuotientStatement` assumes `QuotientIntegrates` for measures with
strip covolumes $v_K,v_B,v_H$. For **any** levels on the three groups
it asks for $d_B=d_K+d_H$ and

$$
L_B(s)=L_K(s)+L_H(s)
$$

for all finite sets of places containing a sufficiently large finite set.
The measures in the levels can have arbitrary positive strip covolumes.
Each level already includes connected reductivity. There is no
cohomological hypothesis in this statement.

The assertion comes from comparing Haar measures on rectangles. For
a fixed level on $A$, rescale its global measure to strip covolume
$v_A$. Uniqueness at that scale identifies the result with the given
measure $da$. Thus the exponential of $L_A(s)$ compares the product of
the local masses divided by $b_p(d_A)$ with the $da$-mass of the
rectangle. Dividing by $b_p(d)$ makes the additive measures compatible
with a splitting of the parameter space, since the sup norm unit ball
is a product. In an adapted rational tangent basis the expected local
measure formula is integration over the kernel followed by integration
over the image. Changing to the three given bases introduces the local
moduli of a fixed rational determinant, whose product is one as soon
as the finite set contains all the exceptional places. Outside a
sufficiently large finite set one expects the integral subgroups to
form an exact sequence by good reduction and connectedness of the
kernel. These are the local and adelic comparisons behind the proposed
eventual equality. This module states the two assertions without
proving them.
