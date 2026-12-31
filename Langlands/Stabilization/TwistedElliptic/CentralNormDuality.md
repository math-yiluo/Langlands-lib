# Integral duality for the norm lattice

Let \(M\) be a finite free integral lattice with an action of a finite
group \(\Gamma\). Write \(N=\sum_{g\in\Gamma}g\).
`CentralNorm.forms` consists of the invariant linear forms on \(M\).
This module supplies the lattice calculation for the degree-two
Tate–Nakayama comparison.

`exists_eval` extends a functional on the invariant forms to the whole
dual lattice. The invariant forms are the kernel of the map sending
\(\chi\) to the family \((\chi\circ g-\chi)_g\). Its image is finitely
generated and torsion-free, hence free over \(\mathbb Z\). A section of
the map onto its image gives a retraction onto the kernel. Composing
with the retraction and applying integral biduality produces \(x\in M\)
realizing the functional by evaluation.

For invariant \(y\), `norm_iff` proves
\[
 y\in NM\quad\Longleftrightarrow\quad
 |\Gamma|\mid\chi(y)\quad\text{for every invariant }\chi .
\]
Indeed \(\chi(Nx)=|\Gamma|\chi(x)\). Conversely, divide all the
evaluations by \(|\Gamma|\) and realize the resulting integral functional
by \(x\). Then \(Nx\) and \(y\) coincide on invariant forms. Testing on
\(\lambda\circ N\) for arbitrary \(\lambda\) and cancelling
\(|\Gamma|\) proves equality. `fraction_eq_zero_iff` expresses the same
criterion by reduction modulo integers.

Finally `lift_fraction` chooses rational lifts on a finite basis and
clears their denominators. Applied to invariant forms, this gives a
functional represented by \(x/d\). Replacing it by \(Nx/(|\Gamma|d)\)
gives the invariant numerator in `fraction_surjective`.
