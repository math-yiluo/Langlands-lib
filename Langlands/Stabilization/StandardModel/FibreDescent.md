# Descent on the regular and elliptic fibres

`FibreDescentStatement` gives a criterion for `FibreComparison.Descends` in the ordinary critical comparison. It combines two separate arguments of Arthur, *The endoscopic classification of representations* (2013), §4.5, pp. 202–203 and 208. The corresponding points in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, are Lemma 5.3.1, pp. 110–111, and the calculation on pp. 134–135. Both arguments use the two products of Arthur (4.2.4) and (4.2.5), p. 174, evaluated here with one finite place separated from its complement.

## Regular terms

`Choice` concerns a barred group with finite component group. If its identity component admits torus coordinates, or it has a `RankOneBlock`, each component admits a choice of Weyl fibre with at most one regular element. In rank one this leaves room for a second, singular element. The assertion is about the choice of representatives only.

For the chosen fibres `Operator` requires this uniqueness and, if the regular set is nonempty, a linear form giving the operator value at one regular element. Its values on products of a local and an away test must be the product of the corresponding operator factors. The assertion makes no demand on the singular elements. In particular this argument needs no identity claiming that all connected Weyl operators are trivial.

## Endoscopic terms

`Endoscopic` is required on components with a nonempty set of elliptic representatives. Write $z$ for the barred image of the distinguished element of the parameter. The data provide a representative $s$ normalizing a torus $A$ and acting with finite order on $A$. Each chosen elliptic representative is assumed conjugate under the identity component to some $ts$ for $t\in A$. Linear forms $b$ are invariant under these conjugations, as for isomorphic endoscopic data. Their values at $zr$ give the translated endoscopic terms for the representatives $r$.

`Levi` records hypotheses on transfer and induction at the points $zvs$ with $v\in(A^s)^0$. For each symmetric source test one has a matching test at an intermediate Hecke stage depending on $v$. The evaluation there is induced from one stable linear form on a common Levi stage via a constant term map. Compatibility requires the resulting constant term to match the original source test for a single direct transfer. These hypotheses model the passage to the centralizer of the connected fixed torus. They leave the construction of those groups, of the based conjugacies and of the transfer and induction identities to the application.

Only the value of $b$ at $zs$ is prescribed on product tests, by the endoscopic factors for $s_\psi x$. `Descent` proves the formula for every chosen elliptic representative and on the full symmetric test space. Its other conclusion identifies the regular terms with the operator form there. The proof has no hypothesis equating the two resulting component forms and does not assert the local intertwining relation at the ambient degree.
