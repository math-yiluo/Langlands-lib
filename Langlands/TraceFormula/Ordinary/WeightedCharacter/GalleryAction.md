# Unitary induction in real coordinates

Fix `GalleryModels` over a nonarchimedean local field and a gallery vertex $x$. Write $K$ for the compact open Iwasawa subgroup and $H$ for the Hilbert completion of the normed compact picture at $x$. For a real parameter $t$, `unitaryAt` applies the imaginary twist in the coordinates of `GalleryParameters` to the base character. An `Action` consists of the representations $\rho_t$ on $H$ agreeing with normalized induction at those twists as in `GalleryInduction`, with continuous orbit maps. For a compactly supported continuous complex function $f$, `Action.integrate` is the operator
$$
v\longmapsto\int_{G(F)} f(g)\rho_t(g)v\,d\mathrm{vol}(g).
$$
The measure may be any Borel measure finite on compact sets. Taking Haar measure recovers the ordinary integrated action.

`GalleryActionStatement` asserts that there is exactly one such family. It agrees at parameters over the same unitary twist, and agrees on $K$ at all parameters. For each vector $v$ in the original compact picture, the function $g\mapsto(t\mapsto \rho_t(g)v)$ is locally constant. For each $g$ its value is real analytic in $t$ as an $H$-valued function, as is the integrated action on $v$ for every such $f$. The assertion concerns individual smooth vectors and gives no operator-norm analyticity on the full completion.

This is an auxiliary result for the variable induction operator in Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2. Its ingredients are the fixed compact action, `isPolynomialOperatorOn_compactTranslate`, and the real analytic evaluation of regular functions in `GalleryParametersStatement`. Uniform local constancy on a compact support reduces integration to a finite linear combination of translates even for continuous tests.
