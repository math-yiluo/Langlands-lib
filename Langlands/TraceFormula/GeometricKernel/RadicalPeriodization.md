# The regular twisted row on the unipotent quotient

Let $N$ be the radical of a standard twisted parabolic and let $m$ be a
rational Levi element. Write $a$ for its principal image, $\Lambda$ for
the principal lattice of $N$, and $\theta$ for the adelic twist. For a
complex function $f$ on the adelic group, `conjugationRow` at $[x]$ is

$$\sum_{r\in\Lambda} f((rx)^{-1}a\theta(rx)).$$

Assume the rational radical centralizer of the quasi-semisimple part of
$m$ is trivial. If $n\mapsto f(na)$ is integrable on $N(\mathbb A_F)$,
`Adelic.integral_regular_conjugationRow` proves absolute convergence for
every representative of almost every coset, integrability on the quotient,
and the identity

$$\int_{\Lambda\backslash N(\mathbb A_F)}\!\!\!\!
  \sum_{r\in\Lambda} f((rx)^{-1}a\theta(rx))\,d[x]
  =\int_{N(\mathbb A_F)} f(na)\,dn.$$

The quotient has mass one and the ambient Haar measure gives the lattice
covolume one. These are the normalizations in `AdelicSubgroupHaarMeasure`.

The proof first establishes `integral_periodization` for a discrete
subgroup and compatible measures. `orbitKernel_comp` expresses the ambient
measure as the integral of translated counting measures. Integrability on
almost every fibre follows by disintegration. Each orbit map is a closed
embedding, so pullback identifies the fibre integral with the absolutely
convergent series. Then `integral_conjugationRow` uses a measure-preserving
map $D$ with $D(x)a=x^{-1}a\theta(x)$ to transfer both integrability and
the integral. `RadicalDefect` supplies this map for the given $m$.
