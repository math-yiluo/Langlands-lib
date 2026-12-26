# Inner forms and rational characters

Let $d:G_{\bar F}\to G^*_{\bar F}$ be the isomorphism of the groups in a
twisted inner form. `MarkedCharacters.innerEquiv` is the additive
equivalence $X_F(G)\simeq X_F(G^*)$ characterized by
$$
 b\bigl(\operatorname{innerEquiv}(\chi)\bigr)=(d^{-1})^*(b\chi),
$$
where $b$ denotes base change to the algebraic closure. It is defined for
a connected reductive $G$ over a field of characteristic zero. The theorem
`innerEquiv_twist` establishes compatibility with the automorphisms of the
two charts, and `fixedEquiv` restricts the equivalence to the invariant
integral lattices.

This construction is derived from the inner descent condition of Labesse
(2004), III.2, as expressed in `TwistedInnerForm.group_descent`. It
isolates the change of inner form in comparing the characters of the
marked tori of IV.3, pp. 516–519. The twist in the chart enters the
comparison of split centres in V.4, pp. 528–529.

## Descent argument

The proof uses the method of `InnerFormPinning` with different source
and target groups. First `conjugate_on_points` compares the action of a
base-changed morphism on sections with the map on the original sections.
The two descent isomorphisms identify the two actions after scalar
extension. For coefficient conjugation the required comparison on sections
follows by projecting to the original group scheme. The descent condition
on the points of the inner form gives the corresponding identity on
sections by `PinnedTwist.group_descent_on_points`.

The source over the algebraic closure is smooth, hence reduced, and the
target is separated. Thus equality on all geometric points proves
`conjugate_groupIso` as an identity of morphisms. For a Galois element
$\sigma$, the conjugate of $d$ is $d$ followed by conjugation by
$u_\sigma^{-1}$. The inverse occurs because the given descent law has
$d(\sigma x)$ on the left. A character kills this inner discrepancy.

For descent, use the actual base change of the ground-field multiplicative
group as target. `descends_iff` applies `Descent.GaloisHom.exists_hom` to
recover a ground-field character from invariance of this morphism. Since
$d$ is an isomorphism, a geometric character of $G^*$ is invariant if and
only if its composite with $d$ is invariant. Returning to the canonical
multiplicative group via `Gm.baseChangeIso` proves `innerDescent`.
The two embeddings into geometric characters now have equal images.
Their injectivity gives `innerEquiv`, and `transferred_twist` gives the
twist compatibility after faithful scalar extension.

For a number field `ambient_le` places the ambient range inside the
invariant rational characters of the marked torus after base change.
`comparison_of_extensions` deduces equality with the endoscopic range
assuming extension of the invariant characters to $G^*$ and of the
coinvariant torus characters to $H$. It does not prove either extension.
