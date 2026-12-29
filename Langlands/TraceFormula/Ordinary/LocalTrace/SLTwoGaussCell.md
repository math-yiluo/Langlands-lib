# Gauss coordinates on a conull subset of SL₂

For a nontrivially normed field $F$, write $L(x)$ and $U(y)$ for the lower and
upper unitriangular matrices with off-diagonal entry $x$ and $y$, respectively.
`gaussCell` uses the root subgroup `lowerShear` from `SLTwoWidthVolume` and its
upper analogue `upperShear`. These coordinates are adapted to the orbits $gM$
of the right action of the diagonal torus $M$ in the split orbital integral.
For $t=\operatorname{diag}(a,a^{-1})$ the map is

$$
(t,x,y)\longmapsto L(x)U(y)t=
\begin{pmatrix} a & y/a \\ ax & (1+xy)/a\end{pmatrix}.
$$

For $g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ with
$a\ne 0$, `gaussCoords` recovers $t,x=c/a,y=ab$. The identity $ad-bc=1$
recovers $d$. The auxiliary `torusParameter` sends zero to the identity so that
the inverse coordinates are defined everywhere. The forward map is continuous
and the inverse coordinates are Borel measurable for locally compact $F$.

The translation rules follow by matrix multiplication. Left multiplication by
$L(u)$ adds $u$ to $x$. Right multiplication by a diagonal element multiplies
$t$ by that element, and right multiplication by $U(v)$ adds $a^2v$ to $y$.

For locally compact $F$, `ae_gaussCell` proves that the coordinates reconstruct
almost every matrix for any Haar measure on the group. The first entry of
$U(u)g$ is $a+uc$. Since $a$ and $c$ cannot both vanish, at most one $u$ gives
zero. This exception has additive Haar measure zero. Interchanging the two
almost-everywhere quantifiers gives a fixed $u$ for which the first entry is
nonzero for almost every $g$. Left invariance removes the translation.
