# Decay of a difference of parabolic kernels

`Adelic.RadicalDecayStatement` assumes `SiegelSupportStatement` and
`KernelGrowthStatement`. Take a connected reductive group over a
number field, a maximal split torus, a generic cocharacter and a based
automorphism $\theta$ preserving the minimal pair and transporting the
standard subgroups. Fix an Iwasawa compact, the bijective restriction
for the minimal height $H_0$, compact Siegel factors with that subgroup,
a closed matrix embedding $\rho$ of positive size, a test $f$ satisfying
`IsAdelicTestFunction` and a real number $r$.

The assertion gives $c>0$ and an integer $e\ge 0$ such that for each
integer $m\ge 0$ there is $B_m\ge 0$ with
$$
\left|K_{S,s}(x,x)-K_{R,s}(x,x)\right|
\le B_m H_\rho(x)^e \exp(-mt).
$$
Here $H_\rho$ is the adelic matrix height. The bound applies under
the following conditions.

* $R\subseteq S$ are unions of simple-root orbits. The two kernels use
  the corresponding twisted standard parabolics, the same circle
  character and the same set $s$ restricting the rational sum.
  For $d\in P_R(F)$ and $u\in N_R(F)$ require
  $d\theta(u)\in s\iff d\in s$.
* $x$ is norm one and belongs to the product of the compact prefix,
  positive real torus and compact subgroup. For every $\alpha\in S$
  require $\alpha(H_0(x))\ge-r$. For $\alpha\in S\setminus R$
  require also $\alpha(H_0(x))\ge t$ with $t\ge c$.

The constant $B_m$ is uniform in all these choices. This formulation
allows one to use the estimate when $S\setminus R$ is one whole orbit.
In that case the two kernels have opposite signs in the modified sum.
The fixed exponent $e$ makes the estimate effective when the minimum
height on that orbit grows proportionally to $\log H_\rho(x)$.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9592–9639 on support and the alternating sum in Proposition
9.1.1, 9764–9802 and 9833–9862 on cancellation and decay, and the
erratum at 17375–17376 on the radical of $P$. The displayed estimate
is an intermediate bound motivated by the common restricted rational
sum in §9.1. It measures cancellation by a difference of normalized
radical averages, with one gain for each order of differentiation
available in the unipotent decay estimate.
