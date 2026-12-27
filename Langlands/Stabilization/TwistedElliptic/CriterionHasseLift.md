# Geometric comparison of the simply connected derived covers

`HasseChart.lift_iso` lifts an isomorphism of connected reductive groups
over $\overline F$ to an isomorphism of their chosen simply connected
derived covers over $\overline F$. The comparison commutes with the
composite of the covering isogeny and the derived inclusion on each
side. [`InnerComparison.square`](InnerComparisonSubgroup.md) gives this
compatibility on geometric points in the coordinates of `InnerForm`.

The inner Hasse argument of `CriterionInnerHasse` uses both facts. The homomorphism construction follows the
method of `DerivedCoverLiftProof`, applied after scalar extension.
`IsDerivedSubgroup.baseChange_algebra` identifies the derived
subgroups after that extension. The source cover stays simply connected
by `isSimplyConnectedFieldExtension`. The target covering isogeny stays
central and its source remains connected reductive. Thus
`SimplyConnectedHomLift.liftHom` lifts the induced map of derived groups
precomposed with the source isogeny.

Apply the construction to the inverse too. Each composite projects to
the original covering map followed by the derived inclusion. Cancel
the inclusion by monicity and then the isogeny by uniqueness on a
connected reductive source. This proves both inverse identities. The
comparison on points follows from naturality of `geomEquiv` and the
equality of the two composite morphisms.
