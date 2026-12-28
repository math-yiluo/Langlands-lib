# Reduction of the expansions to matrix structure and folding

`RegularComparison.comparison` proves the signed comparison of regular averages assuming the matrix realization, root comparison, subtorus centralizer, Weyl action and folding statements. It supplies the comparison used in `RegularComparison.reduce` for the argument of Arthur, *Unipotent Automorphic Representations: Global Motivation*, §8, Lemmas 8.3–8.6.

Choose a torsion representative $s$ in the component and a maximal torus $P$ in the connected centralizer. `RegularSlice.ambient` supplies an $s$-stable ambient maximal torus $Q$ containing $P$. By `full_centralizer` this is the entire centralizer of $P$ in the identity component. Hence `exists_ordered` can choose the chamber on $Q$ by restriction to $P$.

Use `ChartWeyl.exists_data` for $Q$ and `Pinning.translate` to find $t\in Q$ so that $st$ still has finite order and every simple root restricts to a root of the new centralizer. Multiplication by $t$ preserves both the component and normalization of $Q$. `Pinning.shift` retains $P$ and its chart, and `Pinning.pinned` gives positivity of the restricted simple roots. Now the Weyl data for the connected centralizer of $st$ give the required lifts by `RegularSlice.lifts`. `Pinning.ordered_fibre` supplies an enumeration of the slice normalizer with the compatible chart. These are precisely the data used by `RegularSlice.compare` to equate the signed averages.

`sigmaReduction` combines this comparison with `torusComparison` through `RegularComparison.reduce`. Its conclusion is the full `SigmaStatement` under the five stated hypotheses.
