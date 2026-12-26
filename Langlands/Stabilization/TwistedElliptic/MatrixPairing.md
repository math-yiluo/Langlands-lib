# The global coefficient lattices from matrix realizations

This is the change of split coordinates needed to compare Labesse (2004), V.1
p. 521 and V.4 pp. 528–529, with Mœglin–Waldspurger, vol. 2, VI.5.1 p. 693
and VI.6.2 p. 706. The matrix comparison uses the determinant conventions of
`Coefficient.Global` and `CoefficientConversion`.

## Models for the two extensions

`MatrixRealization` adapts the outer-action condition of
`Elliptic.GaloisEllipticTriple` to a projection $p:W\to\Gamma_F$. It requires
a Galois `DualModel` with the same matrix kernel as the given extension over
$W$. Each lift over $w$ must induce on the kernel the same conjugation as
some Galois lift over $p(w)$. One can absorb an inner automorphism into the
choice of this second lift by multiplying it by a kernel element.

`central` identifies the centre of the kernel with the image under the dual
torus embedding of points trivial on the cocharacters of the simply connected
cover. This follows from `GaloisTransfer.mem_center_iff` and equality of the
kernels. For `coordinates` we apply `dualCentreModel` on the Galois side.
The required action follows by comparing a lift with a lift normalizing the
dual torus. Their quotient belongs to the kernel, so acts trivially on the
centre. We then use the outer-action condition on each element of the original
extension. Evaluation, its topology and the Galois module are unchanged in
this step. The module is $X_*(T)/X_*(T_{\rm sc})$ for the specified choice
of maximal torus and cover. `embed_eval` recovers each central matrix by
lifting its character along this quotient and applying the torus embedding.

## The twisted coset and the Jacobian

`MatrixPairing` uses these realizations for the ambient quasi-split group and
for the group $H$ of an elliptic matrix datum. It requires a representative
$r\in\widehat G\widehat\theta$ acting on the marked dual torus by
precomposition with the given cocharacter twist. The projection is continuous
with dense image and the specified character cocycle is required to be a
cocycle. These conditions concern the input models. No existence of such
models or classification of corresponding data is asserted here.

In `twist`, precompose the evaluation character of a central matrix $z$ with
`centrePull` and let $y$ be the central matrix given by inverse evaluation.
On the cocharacter lattice, lifting this character gives precisely the twist
of the lift of the original character. Thus `embed_eval` and conjugation by
$r$ give $rzr^{-1}=y$. Since $r\widehat\theta^{-1}$ belongs to the dual
group, it commutes with $y$, proving
$\widehat\theta z\widehat\theta^{-1}=y$.

`globalData` uses this identity and the descent to torsion-free Galois
coinvariants of `CentreTwist`. Semisimplicity at one follows from the
finite-order argument of `MatrixTwist`. For an inner form, `pairing` uses the
transported integral pairing of `CentreTwist` and assumes extension of the
rational torus characters annihilating the coroots (`MarkedCharacters.Extends`)
for the ambient marked torus. Under this hypothesis `pairing.coordinates`
identifies the real split spaces. `jacobian_eq` applies the moving quotient
determinant comparison to give $J(L)=j(\widetilde G)$.
