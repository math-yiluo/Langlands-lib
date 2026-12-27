# The coset of factorizations of a geometric adelic point

`wideCoverTorus_of_geomAdelicTorsor` deduces `WideCoverTorusStatement` from
`GeomAdelicTorsorStatement`. The construction comes from rewriting the desired
factorization as a membership condition in the maximal torus.

Write $\rho:C\to H$ for the simply connected cover followed by the derived
inclusion and $t:T\to H$ for the maximal torus. Given a geometric adelic point
$x$ of $H$, `coverTorusCoset` takes as sections over a test scheme $U$ over
the geometric adeles those $k\in C(U)$ for which $\rho(k)x_U\in t(T(U))$.
This condition pulls back and descends along fppf covers by
`SubgroupFunctor.isFppfLocal_range` for the monomorphism $t$. The multiplication
map from $C\times T$ is smooth by `derivedCoverTorusProductSmooth` and
surjective by `derivedMaximalTorusProductSurjectivity` and surjectivity of
the cover. Pulling it back along $x$ thus gives an fppf cover on which the
inverse of the first coordinate is a section.

Given one section $k$, another point $l$ is a section exactly when
$\rho(lk^{-1})$ is in the torus, by taking the quotient of
$\rho(l)x_U$ and $\rho(k)x_U$. Thus the acting subgroup is the first projection
of $C\times_H T$. This projection is closed and the fiber product is a torus
by `derivedCoverMaximalTorusPreimage`, hence connected reductive. The assumed
torsor theorem gives a global $k$ and an $s$ with $\rho(k)x=t(s)$.
Multiplication on the left yields $x=\rho(k^{-1})t(s)$.
