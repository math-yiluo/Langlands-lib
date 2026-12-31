# Spherical powers in the simple trace comparison

`KottwitzHeckePowersReductionStatement` is an internal reduction of the
[paired test statement](TamagawaTraceTests.md). Its motivation is the use of
the spherical Hecke algebra at an auxiliary finite place where the group
is unramified in R. Kottwitz, *Tamagawa numbers*, Ann. of Math. 127 (1988),
§4, pp. 642–643. There the compact subgroup is hyperspecial. The formulation
with a single positive contraction and a Laurent polynomial coordinate is a
sufficient condition designed for the polynomial tests `tracePeak`. This
module states the implication and its hypothesis. It does not prove either.

## The power comparison

`KottwitzHeckePowersStatement` uses the same number field Hasse principle,
simply connected non-quasi-split group, lower-dimensional volume hypothesis,
quasi-split inner form and two product-normalized levels as the paired test
statement. For any pair of rational fundamental domains, it asks for common
real sequences \(m_k,r_k\) and the following data.

* `HasLaurentMoments` realizes \(m_k\) as the moments of a measurable
  \(h:Y\times S^1\to[0,1]\) under a probability \(P\) absolutely continuous
  with respect to a product of finite measures, the circle measure vanishing
  on singletons. For each \(y\), clearing a power \(z^d\) in \(h(y,z)\)
  gives a complex polynomial \(p\) with degree strictly greater than \(d\).
  The top term therefore survives in \(p-cX^d\) for every scalar \(c\).
  This condition allows the other coordinates and the density to vary.
* `GaugeLevel.HasPowerTrace` on **each** side uses the full adelic measure
  of its level restricted to its fundamental domain \(D\), denoted by
  \(\mu\). On \(L^2(\mu;\mathbb C)\) it asks for a trace-class \(T\) commuting
  with a symmetric positive contraction \(H\). For each \(k\ge 0\) a complex
  continuous compactly supported adelic test \(g_k\) must represent \(TH^k\)
  by the integral kernel
  \[
  K_k(x,y)=\sum_{\gamma\in G(F)}g_k(x^{-1}\gamma y).
  \]
  The representation is almost everywhere for each input vector. The real
  parts obey
  \[
    \Re g_k(1)=m_k,\qquad \Re\operatorname{Tr}(TH^k)=t\,m_k+r_k .
  \]
  Here \(t\) is the strip volume of that level. The measure retains the scale
  specified by `ProductNormalized`, with no division by the mass of \(D\).
  Only the two scalar sequences are shared between the groups.

## Why this formulation

The circle condition is intended to exclude atoms by finite polynomial
fibers and Fubini. Compactness of \(T^*T\) suggests diagonalizing \(H\) on
each of its nonzero eigenspaces. The kernel of \(T^*T\) contributes zero to
the traces, so a fixed summable expansion can suffice even in the presence of
continuous spectrum. Identifying the operator traces with diagonal integrals
and taking finite linear combinations for \((1-(X-b)^2)^n\) would then give
the desired real tests. In a semisimple group \(t\) is the mass of \(D\),
so removing the identity term would leave the same linear combination of
the \(r_k\) on both sides. The power comparison includes the arithmetic
matching of these terms as an explicit requirement.
