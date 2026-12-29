# Real coordinates on the full space of unitary twists

Let $H$ be connected reductive over a nonarchimedean local field, with
valuation image lattice $L$ of rank $d$. Fix a unitary unramified character
$z$. In the chosen basis of $L$, a point $x$ of `GalleryParameter` is a
list of $d$ real coordinates defining a real linear functional on the
lattice. Multiplying this functional by $i$ gives `galleryDirection`.
For $k\in L$, `galleryCoordinate` gives a continuous real linear form
$\ell_k$ in $x$.

`GalleryParametersStatement` asserts that $\ell_k(x)$ is the imaginary
part of the direction evaluated at $k$. The family `galleryUnitary` twists
$z$ by the character corresponding to that direction. It sends $0$ to
$z$ and is a continuous, open quotient map onto the unitary character
torus. On forgetting unitarity, every character evaluation and every
regular function on the unramified character variety pulls back to a
real analytic function on $\mathbb R^d$. For each nonzero regular
function, the nonzero locus of its pullback is dense and open.

This is a coordinate form of the imaginary parameter quotient and the
density of the regular locus on the unitary torus. It allows several
intertwining operators along a gallery of parabolics to be studied on
one real vector space, using distinct linear forms for the walls.
