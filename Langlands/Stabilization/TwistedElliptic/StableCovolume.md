# Strip covolumes for the stable centralizer

`stableCovolume` proves `StableCovolumeStatement` of `QuasiTamagawaInputs`.
For the stable centralizer \(I\) of a rational quasi-semisimple twisted point,
each Haar measure \(m\) on \(I(\mathbb A_F)\) has a positive real covolume \(t\)
in the sense of `IsCovolume`. In particular, for every basis \(\chi\) of the
rational characters modulo torsion and every rational fundamental domain \(s\),
\[
 t = |X^*(I)_{F,\mathrm{tors}}|\,
     m\bigl(s\cap\operatorname{logStrip}(\chi)\bigr).
\]
This is the split convention of Labesse (2001), §§1.1–1.2, pp. 409 and 411.

The proof applies `stableCovolumeReduction` with both its algebraic hypotheses
discharged. `stableIdentityReductive` supplies connected reductivity of
\(I^\circ\), the input to the finite-volume argument on the norm-one
subgroup. `stableSplitComponent` supplies finite generation of \(X^*(I)_F\)
and the torsion-kernel and finite-index assertions on a split component.
These give the real character coordinates needed for the strip computation
and allow the reduction to retain the finite character torsion factor.
