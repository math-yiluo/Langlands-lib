# A conjugacy criterion for comparing torus resolutions

`ResolutionConjugacyStatement` is a sufficient condition for equality of
the degree-one cokernel orders in the elliptic comparison of Labesse,
*Stable twisted trace formula: elliptic terms* (2004), Lemma IV.1.3. It
separates the comparison from the choice of resolutions.

For a resolution and an automorphism of the ambient group,
`TorusResolution.HasFixedData` requires a preserved geometric Borel pair
with the chosen maximal torus, equality of the toral centralizer with the
fixed subgroup on that torus, and anisotropy of every closed subtorus of
the covering torus mapping into the toral centralizer.

Consider two resolutions for subgroups of the same group over a number
field. Suppose each has these properties for its respective automorphism
and both tori $S_{sc}$ are anisotropic. The remaining hypotheses specify a
geometric conjugation $g$ identifying the two chosen maximal tori and
intertwining the two automorphisms on those tori. The conclusion is
$R.d=S.d$ for these particular resolutions. The criterion permits distinct
automorphisms, and the conjugating element need only be defined over the
algebraic closure.
