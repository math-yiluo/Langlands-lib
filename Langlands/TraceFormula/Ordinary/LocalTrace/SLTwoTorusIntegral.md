# Haar integral of the translated cutoff on the split torus

For $x,y\in\mathrm{SL}_2(F)$ and real $T$, `torusWindow x y T` is the
preimage of the Cartan cutoff set under $t\mapsto x^{-1}ty$ on the diagonal
torus. This is the measurable set whose indicator is the translated cutoff.
The calculation integrates the entrywise criterion of `SLTwoTorusCutoff`
with the normalization used to count lattice points in `SLTwoWeightComparison`.

Assume $F$ has an ultrametric norm, the diagonal torus has its Borel
measurable structure and $dt$ is left invariant with mass one on the
norm-one units. Translation by a diagonal element shifts logarithmic height
by its height. Hence every height fiber over the lattice has mass one by
`measure_height_eq`. For a lattice $\ell\mathbb Z$ with $\ell>0$,
`measure_height_segment` sums these masses over the integer interval
$[a,b]$ to compute the mass of the heights in $[a\ell,b\ell]$.

* Suppose the lattice is $\ell\mathbb Z$, $\ell>0$, and $T$ belongs to it.
  When `pointLower` is at most `pointUpper`, the window is the disjoint
  union of the height fibers over the closed lattice segment between them.
  Both endpoints lie in the lattice. The number of fibers equals the sum
  of the signed weight by `sigma_lattice_sum`. Thus `integral_torusCutoff_eq`
  gives integrability and equality of the cutoff integral with `truncatedWeight`.
* For crossed endpoints and any real $T$, `height_eq_midpoint_of_mem` puts
  every element of the window at the same height. Taking one element when
  the window is nonempty proves `measure_torusWindow_le_one`.

For fixed $x,y$, the endpoints are eventually ordered as $|T|$ tends to
infinity. Over the lattice along `regionFilter (lattice F) root 1`, the
integral therefore has the same constant term as `truncatedWeight`, namely
$1-v(x,y)$ with the volume on the height line scaled by $\ell^{-1}$.
This last argument is pointwise in $x,y$. It involves no interchange of
limits with orbital integration.
