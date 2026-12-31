# Density of central Hecke tensors on two copies of SL₂

Let $G=\mathrm{SL}_2(F)$ in the nonarchimedean Cartan model, $Z$ its
group center and $\omega$ a smooth unitary character of $Z$. The map
`productHeckeInclusion` continuously includes the central product Hecke
space for $\omega\times\omega^{-1}$ into `ProductSchwartz` for the
underlying character. It leaves test values unchanged.

The product weight and summed length are continuous and unchanged by
central translation, since the center lies in the integral subgroup.
The product of two integral subgroups is compact open and preserves the
length on both sides. Each sublevel at $N$ lies in the product of the
Cartan balls at $\lceil N\rceil_+$, since both lengths are nonnegative.
These facts give `productHecke_dense` by the truncation criterion in
`Nonarchimedean`.

For single-copy central Hecke tests $f,g$, `heckePair` has value
$f(x)\overline{g(y)}$ at $(x,y)$. Pulling a submodule containing these
tests back to the product Hecke space and applying
`mem_of_heckeTensorConj_mem` shows that it contains the entire image of
`productHeckeInclusion`. In particular, `dense_span_heckePair` gives
density of their complex linear span. The kernel of the difference of two
continuous linear functionals is closed, so agreement on these pairs
determines the functional on every product test.

`existsUnique_productDistribution` applies this to the corrected volume
formula, with the normalized Weil measures and the height measure of
`SLTwoProductVolume`. Existence follows from the tensor evaluation of
`productDistribution` and the corresponding signed geometric formula.
For the preliminary expression, `productConstant_of_heckePair` identifies
any continuous linear functional agreeing on Hecke pairs with the selected
kernel constant for $0<\delta\le 2$. This last identification uses
uniqueness of the constant on the lattice for regularity parameter one.
