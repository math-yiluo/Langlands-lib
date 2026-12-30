# Correcting the Galois discrepancy of an endoscopic lift

The theorem `correction` proves `CorrectionStatement` from `EndoscopicTransportReduction`. Over a number field, let $I,J$ be good pre-endoscopic indices and $w$ a related geometric comparison. Every lift $A$ of $w$ admits a correction in the sense of `PreIndex.Lift.Correction`. The construction gives the two locally constant families that split the displacement of the lift, together with a locally constant family on pairs of Galois elements that relates their second differences.

The motivation is J.-P. Labesse, *Stable twisted trace formula: elliptic terms* (2004), §IV.3, p. 517, discussion preceding Definition IV.3.1 and that definition, `labesse-2004-stable-twisted-elliptic-terms`, PDF SHA-256 `e129df3620e371648920cf948198ee0afdf1dcb806edac2c51be28359f15668f`. The proof below constructs the correction at the level of torus maps for the Library’s model of the complexes. The induced transport on classes is a separate statement.

## Decomposing a Weyl displacement

In `WeylCorrection`, the map `t` acts on the geometric maximal torus by conjugation and induces an endoscopic Weyl element on the coinvariant torus. The conclusion of `decompose` expresses the difference between `t` and the identity as the sum of two contributions, followed by the map from the simply connected cover. The first contribution factors through the pre-endoscopic torus and kills the ambient centre. The other factors through the quotient by the fixed subgroup.

The argument lifts the ambient Weyl displacement through the simply connected cover one absolute reflection at a time. Each root takes the value one on points with central image, so the lift kills those points. For an endoscopic reflection, use the absolute root and lift the norm coroot into the pre-endoscopic lattice. When the restriction is long, choose a root with half that restriction and lift the doubled norm coroot. The two factors of two cancel on the fixed covering torus. The construction is compatible with composition, since one can precompose the second displacement by the endomorphism obtained by adding the first projected displacement to the identity.

For a fixed cocharacter the ambient lift of its displacement is again fixed, by equivariance with respect to the twist and injectivity of the cocharacter map of the cover. Its image in the coinvariant lattice agrees with the displacement constructed using the endoscopic reflection formula. Injectivity of `MarkedIndex.push` gives equality on the fixed covering torus. Together with triviality on the centre, `fixedTorusGeneration` gives equality on the full geometric kernel of the quotient. In `EndoscopicCorrectionHelpers`, `factor_v` uses Cartier smoothness to make that kernel reduced, so the pointwise equality suffices for faithfully flat descent. Finally `lc_conjugate` obtains local constancy of conjugation on geometric torus maps from local constancy of the two Galois actions on cocharacters.

## Galois conjugation and the second difference

Write $a$ for the full torus isomorphism of the lift, $c$ for the quotient isomorphism and ${}^\sigma a$ for its Galois conjugate. The endomorphism ${}^\sigma a\circ a^{-1}$ of the target torus comes from conjugation by $\sigma(A.x)(A.x)^{-1}$. On coinvariants it acts by the inverse of `I.discrepancy J w σ`. This belongs to the endoscopic Weyl group by `Related` and closure under inverses. Apply `decompose` on the target and precompose its two terms with $a$ and $c$ respectively. The quotient square commutes by `A.quotient`, and $a$ preserves centrality since it acts by conjugation. Choosing the decomposition as a function of the endomorphism gives locally constant maps $Z_\sigma,V_\sigma$ by `choose_lc`.

Use additive notation for morphisms, let $s$ denote `step J`, let $r$ be the projection from the target covering torus, and let $v$ be the source quotient. We have
$$
D_\sigma=s\circ Z_\sigma+V_\sigma\circ v,\qquad
r\circ D_\sigma={}^\sigma a-a.
$$
The right hand side satisfies the cocycle identity by cancellation. Postcomposition with $r$ is injective on maps out of a torus, as follows by checking cocharacters, so the identity holds for $D$ as well. The lemma `balance` rearranges it as
$$
s\circ (Z_{\sigma\tau}-{}^\sigma Z_\tau-Z_\sigma)
=({}^\sigma V_\tau+V_\sigma-V_{\sigma\tau})\circ v.
$$
The parenthesized map on the left kills the centre by Galois stability. Its restriction to the fixed covering torus vanishes because $v$ kills that torus and $s$ is injective on cocharacters. Apply `fixed_zero` and `factor_v` again to write this map as $W_{\sigma,\tau}\circ v$. Surjectivity of $v$ on geometric points now gives the required identity after postcomposing $W$ with $s$. Local constancy follows by choosing $W$ as a function of the left-hand residual before composition with $s$. Evaluation at the Galois translates of the input points gives both pointwise formulas in `Correction`.
