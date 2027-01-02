# Absolute convergence of compact matrix entries

Use the field, torus, measures and admissible weight $b$ of `SLTwoRootMatrix`. For a Cartan-weight Schwartz test $f$ with central character on $G=\mathrm{SL}_2(F)$, `Uniformizer.exists_rootEntry_bound` gives a single integrable function of the torus and root variables bounding

$$
 |\mathrm{rootEntry}(b,f,\chi,x,y,t,v)|
$$

for all $x,y$ in the integral subgroup $K$ and all unitary characters $\chi$ of the diagonal subgroup. `integrable_rootEntry` gives absolute convergence at each pair, including the representatives used for the matrix entries. For a first-countable parameter space and a family of characters continuous at each fixed torus element, `continuous_rootKernel` gives continuity in the parameter by dominated convergence.

The proof derives the bound from the joint diagonal integral in `SLTwoRootFourier` and the coordinate permutation in `SLTwoRootMatrix`. Write $m$ for the Cartan level. The level of $g$ is a closed fiber of the continuous function $m$, contained in the compact Cartan ball of radius index $m(g)$. The test is continuous. Consequently

$$
 M(g)=\max_{m(h)=m(g)}|f(h)|
$$

exists. `cartanMax` is this real function and `cartanMajorant` is its complexification. It is bi-invariant under $K$, which contains the center. Its Schwartz seminorms are bounded by the corresponding seminorms of $f$, since both weight and length agree at $g$ and at a maximizing point. Thus the majorant itself is a Schwartz test with trivial central character.

Apply `integrable_rootDensity` to this majorant and the trivial torus character. By `rootDensity_diagonal` and Fubini the diagonal section at almost every $k\in K$ is integrable. The subgroup has positive Haar measure, so choose one such $k$. For each $t,v$ the two elements $x t n(v)y^{-1}$ and $k t n(v)k^{-1}$ have the same Cartan level. Since characters have modulus one, the norm of the chosen section bounds every entry. Measurability follows by translating the test and evaluating the measurable root density at compact argument one.
