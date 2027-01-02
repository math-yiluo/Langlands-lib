# A weight for each regular Levi cell

Fix a regular class, a model of its centralizer and a torus section.
The finite set `leviPatterns` consists of those subsets $J$ of the Levi
walls for which the total signed coefficient $w(J)$ of `LeviCells` is
nonzero. The walls include all the rational twisted Levi classes of each
parabolic type. A pattern specifies exactly which strict inequalities
hold, including equality on the nonpositive side. Its cell can be empty.

At parameter $p$ and norm-one argument $x$, `FlagMeasures.leviCellWeight`
is the integral of $w(J)$ times the indicator of this cell for the
centralizer parameter measure. For $J$ in `leviPatterns`, `leviCell_subset`
applied to the singleton $\{x\}$ bounds the cell by a compact set. The
indicator integral equals the signed volume, with zero contribution for
a zero coefficient. Independence of the section follows from independence
of both the affine cuts and the parameter measure.

For $a$ in the norm-one centralizer, the pattern at $(ax,v)$ equals that
at $(x,v+\log a)$. Indeed `flagHeight_translate` shifts each cutoff by its
flag height, and `flagLinear_log` computes the same shift on the linear
side of the inequality. Additive Haar invariance thus gives invariance of
each weight under $x\mapsto ax$. The levels are continuous in $x$ by the
orbit weight height formula. A finite intersection of measurable comparisons
gives joint measurability of the indicator in $(v,x)$, so its integral is
measurable in $x$.

`sum_leviCellWeight` and `sum_norm_leviCellWeight` apply the signed and
absolute volume identities of `RegularLeviMass`. The sum of the weights
is the height weight for the trivial character. The sum of their norms is
exactly `leviMass`, with the cancellations inside each pattern already
accounted for.
