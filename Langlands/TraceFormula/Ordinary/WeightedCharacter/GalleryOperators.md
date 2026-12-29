# Real normalized intertwining operators for a gallery of parabolics

Let $G$ be connected reductive over a nonarchimedean local field. Fix a
cocharacter $\chi$ with centralizer $L$. Vertices are cocharacters with
this same centralizer and specify parabolics with Levi $L$.
`GalleryIwasawa` requires $G(F)=P_x(F)K$ for each vertex $x$.

`GalleryModels` fixes $K$ compact open with these decompositions, a
smooth complex representation of the Levi with `LeviNormalization`
(in particular irreducible and square integrable modulo the specified
split center), an invariant positive form, and a unitary unramified
base character. The parameter map `twist` takes real lattice coordinates
to unramified characters via `galleryUnitary`. Each `model` is the
normed compact induction picture with this positive form. A `Pair`
from $x$ to $y$ is a `ContinuedPair` for the common Levi. Its `operator`
is the continued integral operator transported to the normed models,
with the measures of that continuation.

`GalleryOperatorsStatement` first gives `GalleryIwasawa` from
`GalleryCompact` and existence of an invariant positive form from
`LeviNormalization`. For any `GalleryModels`, every model is nonzero,
there exists a continuation for every ordered pair, and the regular
region of each such continuation pulls back to a dense open set.

Fix any continuations $p,q$ in opposite directions. There exist a weight
$w$, a multiplier $c$ and a family of linear isometric equivalences $N$
with the following properties.

* `WeightFormula` gives a product $Q$ of unitary basis pole factors and
  regular functions $m,d$ with `TorusNormalization`. The rational function
  $Q^2m/d$ equals the inverse scalar extracted from the composite in
  either order, for every vector and linear form pairing to one. Its
  evaluation on the parameter map is $w$ everywhere.
* `Normalized` is `RealNormalization` in these coordinates. The real
  multiplier $c$ is real analytic and $c^2=w$. Both $N$ and its inverse
  are real analytic on each vector. On their respective regular regions
  they equal $c$ times the transported operators of $p$ and $q$.

These are the common Levi and real normalization formulas in a single
family of compact pictures. The coordinates allow comparison of several
pairs without choosing a global square root on the torus.
