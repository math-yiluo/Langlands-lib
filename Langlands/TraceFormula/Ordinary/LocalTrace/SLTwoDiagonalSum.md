# Finite sums of paired Schwartz tests on the diagonal Levi

For a complex vector space $T$, `TensorSum T` presents a finite sum
$\sum_i f_i\otimes\overline{g_i}$ with $f_i,g_i\in T$. Each presentation has
its own size. This allows the proper Levi correction in `SplitSLTwo` to use a
sum even for a single ambient pair. The construction concerns finite sums only.

For a linear map $A:T\to\mathbb C^X$, `eval` gives the function
\[
    (x,y)\longmapsto\sum_i A(f_i)(x)\overline{A(g_i)(y)}.
\]
`TensorSum.eval_congr` proves that if $A$ is injective, equality of this function
for two presentations implies equality after replacing $A$ by any linear map
$B:T\to\mathbb C^Y$. First fix $x$ and apply injectivity to the two vectors
$\sum_i\overline{A(f_i)(x)}g_i$. Their images at $y$ are the conjugates of
the given functions at $(x,y)$. Apply $B$ to these equal vectors and evaluate
at $z\in Y$. After conjugation this gives equality of the images under $A$ of
$\sum_i\overline{B(g_i)(z)}f_i$ for each $z$. Apply injectivity again, then
apply $B$ to get the result.

For the diagonal subgroup $D$ of split SL₂ over a locally compact nontrivially
normed ultrametric field, take the central Schwartz space of `SLTwoDiagonalSchwartz`.
`sumOrbital` evaluates a presentation on the group diagonal. `sumSpectral` uses
the diagonal in the character coordinates of `SLTwoDiagonalCharacters`, with the
second value conjugated. `sumDistribution` adds the truncated torus distributions
from `SLTwoDiagonalDistribution`.

* `sumOrbital_congr` applies the algebraic result with $A$ the character transform
  and $B$ the underlying-function map. It requires equality of the full two-variable
  transform. `transform_injective` applies for a closed subgroup of norm-one units,
  a continuous central character on its image and the invariant probabilities
  of `SLTwoDiagonalDescent`, with the compact quotient measure weakly regular.
* Under those hypotheses and the Borel structure on the parameter product,
  `sumDistribution_spectral` proves integrability for the orbit measure and equality
  of the integral with `sumDistribution`. It interchanges the sum and integral
  using the individual integrability assertions of `distribution_spectral`.
* For trivial central subgroup, `sumDistribution_regular` integrates `sumOrbital`
  over the ambient regular set against any Haar measure of mass one on the compact
  units. It uses `integrable_pair` and `distribution_regular` from `SLTwoDiagonalHaar`
  on each summand, with invariant probability on the compact unit quotient.
