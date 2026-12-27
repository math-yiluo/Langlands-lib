# Additivity with the identity-component denominator

`SigmaUnionReduction.sigmaUnion_of_component` deduces `SigmaUnion` from
`SigmaComponent` and `TorusConjugacy`. The normalization comes from
Arthur, *Unipotent automorphic representations. Global motivation*,
§8, equation (8.1), p. 54, and Theorem 8.1, p. 55. The extra geometric
input `TorusConjugacy` asks that a translate of one maximal torus by
any element of the full group be conjugate to a second maximal torus
under the identity component. The intermediate `union_of_component`
needs the component comparisons only for components meeting the given
union. This permits its use inside induction on connected centralizers.

## Comparing the fibre sizes

Let \(H=G^\circ\), let \(T\) underlie the Weyl system on the component
\(Hg\) and let \(T_0\) underlie an independently chosen system on
\(H\). The conjugacy hypothesis gives \(a\in H\) and \(b\in Hg\)
both carrying \(T\) onto \(T_0\). Then
\[
   x\longmapsto axb^{-1}
\]
carries the normalizer of \(T\) in \(Hg\) to the normalizer of \(T_0\)
in \(H\). If two images lie in the same right-\(T_0\) orbit, then
\(b x_1^{-1}x_2 b^{-1}\in T_0\), hence \(x_1^{-1}x_2\in T\).
Completeness and uniqueness of the Weyl representatives therefore
give an injection of indexing sets. Applying the same argument with
the inverse transports proves equality of cardinalities.

## Summing over components

The relation \(x y^{-1}\in H\) says that \(x,y\) label the same
component. Normality of \(H\) implies that right multiplication by a
torus element and conjugation by an element of \(H\) preserve this
label. Thus restricting the Weyl representatives and the elliptic
transversal to one component gives complete systems there. Restriction
preserves the torus, positive roots and character action of the Weyl
system.

The proof groups each sum by the finite set of labels occurring in
either system. A label absent from both contributes nothing. Each
restricted Weyl sum has the same denominator, the size of the Weyl
group of \(H\), by the transport argument. After clearing the overall
Weyl average in `unionWeight`, this is exactly the common factor
outside the sum. The argument treats an empty Weyl indexing set
separately to avoid cancelling zero. The single-component identity
now identifies the two sums on every label, proving the formula for
the union.
