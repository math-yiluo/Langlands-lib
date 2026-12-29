# Stable classes in one geometric orbit

`SpecialOrbitRefinementStatement` isolates the passage from geometric to
stable classes in `SpecialFinitenessStatement`. The latter is the finiteness
input for summability in the setting of Labesse, *Stable twisted trace
formula, elliptic terms* (2004), Theorem V.3.2. The single-orbit assertion
is an internal intermediate statement.

Fix a number field $F$, a connected reductive group $G$, its twist, a
quasi-split chart $L$ and a twisted inner form $D$. Fix any geometric point
$q$ of the chart and a compact subset $\Omega$ of $G(\mathbb A_F)$. There
is a finite set $Q$ of geometric points such that every point $r$ satisfying
both conditions below is stably conjugate as a special point to some element
of $Q$.

* There is a geometric $y$ with $y^{-1}q\theta^*(y)=r$.
* For a stable model at $r$, a torus resolution and an enlargement $P$,
  there is a $\delta\in\Omega$ with `P.LocallyEverywhere D δ`.

The same $Q$ works for all of these models, resolutions and enlargements.
The second condition includes specialness and an adelic transporter. No
rational preimage or ellipticity is assumed. Compactness here applies to
$\delta$ itself. Handling a translate by the positive split centre is a
separate step in the full finiteness assertion.
