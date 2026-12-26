# The main term on fixed vectors at height zero

`SliceFixedTraceStatement` concerns the class $M=G$ of the normalized
discrete expansion in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.5.1, pp. 1204–1206. It is a consequence of
the selected compression formalism and Fourier inversion. It describes
this term separately from the proper-Levi sum.

Let the automorphism of the datum $B$ preserve the positive split centre
and let $S$ be a normalized slice. Write $K$ for the outside level
`CanonicalSelectedTrace.outside L.L V`. Left multiplication by each
$k\in K$ preserves `S.measure`. For an integrable restricted tensor $f$,
the function

$$
  g\longmapsto \xi(g)\,|\det(1-\theta\mid
  \mathcal A_G/\mathcal A_{\tilde G})|^{-1} f(g)
$$

is integrable on this slice. Integrate the canonical right action against
this function with `S.measure` and compose on the right with `B.U`. The
resulting operator $T$ takes values in the $K$-fixed vectors.

For a label $s$, use `canonicalLabel` to undo the split character when
forming the set $W$ of selected isotypic parts. The compression of $T$ to
their closed span is trace class. The integral over height frequencies
of the trace of `mainOp` at $s$ equals the trace of $T$ compressed to the
$K$-fixed vectors in this span. It also equals the unordered sum of the
corresponding fixed traces on the individual parts. In particular, for a
single isotypic part of multiplicity one, this is precisely the trace on
the fixed vectors of that copy, including when the copy is cuspidal.
The formula uses compression even when the twist moves a summand.
