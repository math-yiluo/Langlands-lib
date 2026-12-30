# Rationalizing the embedding by a strongly regular power

`geometricTorusTransfer` proves `GeometricTorusTransferStatement` by
applying `TorusTransfer.exists_fixed_power` to the quasi-split target
$H$. Take the positive integer $N$ given there.

For the geometric embedding $j:T_{\bar F}\to H_{\bar F}$, the theorem
`algClosedStronglyRegularTorusPoint` gives a nonempty open subset of
$T_{\bar F}$ on which the centralizer of the image lies in the embedded
torus on all test schemes. The inverse image of this open set under
the $N$-th power map is open and nonempty by surjectivity of that map.
Density of the ground-field points of $T$ supplies $s\in T(F)$ in this
inverse image. In particular the required centralizer test holds for
$w^N$ with $w=j(s)$.

The assumed Galois formula gives $w=u_\sigma\sigma(w)u_\sigma^{-1}$,
so the conjugacy class of $w$ is Galois stable. The fixed power theorem
now provides $x$ such that $xw^Nx^{-1}$ is Galois fixed. Comparing its
Galois conjugate with the $N$-th power of the formula for $w$ shows
that $u_\sigma\sigma(x)^{-1}x$ commutes with $w^N$. The centralizer test
at the geometric base point places it in $j(T(\bar F))$ for every
$\sigma$, as required.
