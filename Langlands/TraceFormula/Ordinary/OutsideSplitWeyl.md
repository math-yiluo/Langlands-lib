# Weyl reflection of the split rank-one coefficient

This is a derived symmetry of the specialization of Arthur, *A stable trace
formula I. General expansions*, §3, (3.7)–(3.8) in `OutsideSplitChamber`.
The split torus is the diagonal Levi of \(\mathrm{SL}_2\). Its nontrivial
Weyl element acts by inversion.

`reflection` transports inversion on \(\mathbb C^\times\) to the Frobenius
classes. For each class `reflection_lift` verifies conjugation on its canonical
representative using `weyl_conj_torus`. Inverting a Hecke character preserves
its set of ramified finite places, since its restriction to the local units
is trivial exactly when its inverse is trivial. At each place outside the
fixed finite set, `family_inv` follows by evaluating the inverse character
on the uniformizer.

For a unitary character \(\chi\), `conjugateFactors` compares the two
**upper** root factors. `upper_line` reduces them to the corresponding
Tate factors. `Hecke.opposite` gives the complex conjugation identity with
opposite root scale, and `Hecke.factor_zero` removes the scale at zero
twist. Thus `Satake.r_reverse` gives `coefficient_inv`

\[
 r^L(\chi^{-1},x)=r^L(\chi,-x)
\]

for every \(x\) in the real model of the imaginary Levi quotient, including
singular parameters. Only the coefficient identity and its local conjugation
input require unitarity.
