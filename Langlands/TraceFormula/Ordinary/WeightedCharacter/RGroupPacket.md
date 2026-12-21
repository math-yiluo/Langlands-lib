# Irreducible constituents of the lifted action

Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993), §2,
pp. 85–88, uses the self-intertwining algebra of the induced representation
to index its irreducible constituents by representations of a central
extension. `PacketStatement` derives this part of the correspondence from
the intertwining algebra hypotheses. It applies to a unitary action $\rho$
of a group $G$ with continuous orbit maps on a complex Hilbert space $H$.

## The algebra hypotheses

For a finite group $E$, a central subgroup $Z$ and a character $\chi$ of
$Z$, `IntertwiningBasis` asks for a representation $R$ on $H$ by bounded
operators with the following properties.

* On $Z$ it is the scalar $\chi^{-1}$.
* Its operators commute with $\rho(G)$ and span the algebra of all bounded
  operators commuting with $\rho(G)$.
* The identity is outside the linear span of the $R(r)$ with $r\notin Z$.

The last condition expresses independence modulo the central scalars.
Indeed a dependence using distinct cosets can be multiplied by the inverse
of a term with nonzero coefficient to express the identity in the excluded
span. Conversely, collecting by cosets in any such expression gives a
dependence among representatives. For an induced representation the
spanning and independence conditions are substantive hypotheses about
normalized self-intertwiners.

## Passage to the unitary dual

For every label $a$ with central character $\chi$, take the closed space
$V_a$ of `RGroupResolution`. A `Packet` records that these subspaces are
nonzero irreducible subrepresentations of $\rho$, together with unit
vectors in them and the isometry and continuity properties of $\rho$.
`Packet.model` uses this data for `Ordinary.UnitaryModel` on the ambient
space $H$. `Packet.classes` passes to `Ordinary.UnitaryClass`.

Under the algebra hypotheses a packet exists for which this class map is
injective. If a subgroup $C$ of $G$ acts on $H$ by a character $\zeta$
with values in the unit circle, every one of the resulting classes has
that character on $C$. The subgroup $C$ here belongs to the acting group
$G$, whereas $Z$ belongs to the finite cover of the R-group.
