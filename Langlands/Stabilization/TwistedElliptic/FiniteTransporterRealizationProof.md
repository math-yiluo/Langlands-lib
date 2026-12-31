# Finite-place realization on special transporters

The statement in [SpecialObstructionInputs](SpecialObstructionInputs.md)
expresses the finite-place modification used for the special transporter
space in Labesse, *Stable twisted trace formula, elliptic terms* (2004),
Lemma IV.1.4, p. 512, and the proof of Proposition V.3.1, p. 527.
The argument starts at the given transporter and requires no rational
base point.

`finiteTransporterRealization` applies
`finiteTransporterRealization_of_neutralization` with the degree-two theorem
[`adelicToralNeutralization`](AdelicToralNeutralizationProof.md). On the
stable cover this theorem neutralizes the modified toral defect while
retaining the original cochain at every infinite place.

The semispecial condition and the enlargement results used in
[TransporterClassProof](TransporterClassProof.md) supply the concrete frame.
The descent assertion of `specialSpaceStatement` gives admissibility of the
initial transporter. On the ambient simply connected cover the cochain $U$
projects to the twist up to the central cochain $z$. This gives the
hypotheses for `TwistedInnerForm.inner_finite_coboundary` in
[FiniteAmbientCocycle](FiniteAmbientCocycle.md).

Applying `realize_finite_cycle` from
[FiniteTransporterAssembly](FiniteTransporterAssembly.md) now produces
an admissible point with the original infinite components and a
factorization computing the product triple. The output cycle can be taken
to be the input cycle itself. More explicitly, write the input triple as
$(d,w,v_0)$ and the cycle as $(e,u,v)$. The changed stable cochain realizes
$de$, the changed ambient equation realizes $wu$, and the torus point
projects to $v_0v$. Thus the required equality of adelic classes follows
by reflexivity.
