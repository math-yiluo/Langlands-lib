# The torus chart after translation

Write $P$ for the maximal torus of the connected centralizer of $s$ and $Q$ for its full centralizer in the ambient identity component. Assume that $Q$ is a torus. `Pinning.shift` keeps the chart of $P$ when passing from $s$ to $st$ with $t\in Q$. Indeed $P$ commutes with both factors. Any larger torus in the connected centralizer of $st$ commutes with $P$, so lies in $Q$. It thus commutes with $t$ and hence with $s$. Connectedness places it in the connected centralizer of $s$, where maximality applies.

The chamber on $P$ uses a vector regular for the ambient roots on that chart. Under `RegularSlice.Ordered`, each ambient simple root has strictly positive restriction on this vector. If these restrictions are roots for the translated centralizer, as in `Pinning.translate`, `Pinning.pinned` therefore places them in its positive system.

For the slice normalizer, `SliceNormalizer.identity` identifies the entire identity component with $P$. This gives `sliceBase` with exactly the same coordinates on $P$. `ordered_fibre` uses `ChartWeyl.rebase` to keep these coordinates on a finite enumeration, preserving the order comparison because it only uses the chart on $P$.
