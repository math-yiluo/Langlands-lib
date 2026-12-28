# Compactness for upper bounds on flag heights

Fix truncation data $D$, a regular rational twisted point $s$ and its
centralizer $C$ in the norm-one adelic group. Write $\Delta$ for the
rational centralizer in $C$. In `Ordinary.Truncation.Data`, the closed
set `flagHeightRegion` at a real number $B$ consists of the $a\in C$
such that
$$
  \lambda_{I,q}(a)_o\le B
$$
for every stable standard type $I$, every incident rational flag $q$
of that type and every simple-root orbit $o$ outside $I$.
The shifts $\lambda$ are those of [FlagHeight](FlagHeight.md), restricted
to $C$. The bound is one-sided.

`exists_compact_flagHeightRegion_representatives` gives a compact subset
of this region meeting every $\Delta$-orbit in it.
`isCompact_flagHeightRegion` gives compactness of the image in
$\Delta\backslash C$. In particular, `compactSpace_flagHeightKernel`
proves that the quotient of the [common kernel](FlagAnnihilator.md) by
its rational points is compact.

These are consequences of the compact support theorem for the
[centralizer density](RegularFlagOrbital.md). The key is to force that
density to equal one on the region for a suitable parameter.

* `exists_orbitWeight_height_le` starts from the upper bounds of
  [CutoffBoundsProof](CutoffBoundsProof.md) for full fundamental weights
  on all rational translates of a compact set. Move along the positive
  chamber direction until the fundamental weights dominate these
  bounds plus $B$. For every sufficiently deep parameter $p$ the
  difference from that point has positive simple roots and hence positive
  full fundamental weights. Taking orbit means shows that all orbit
  weights of $H(rx)-p$ are at most $-B$ uniformly in rational $r$ and
  in $x$ in the compact set.
* `flagWeight_eq_one_of_mem_region` applies this estimate to the rational
  Levi lifts. After adding the shifts, no proper type passes the strict
  cutoff. The full type has a single coset and contributes one.
* Take the compact set to be the singleton of the identity and the
  character to be trivial. Choose a parameter deep enough for the last
  calculation and for compact support on $\Delta\backslash C$. Lift the
  compact support to a compact set in $C$, then intersect with the closed
  region. Rational invariance preserves the bounds. For the kernel,
  restrict representatives at $B=0$ to the closed subgroup on which
  all the shifts vanish.
