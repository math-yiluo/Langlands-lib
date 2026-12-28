# Restriction to the proper centralizer terms

This module prepares the application of the counting argument of
Arthur, *Unipotent Automorphic Representations: Global Motivation*,
§8, Lemma 8.2, pp. 56–57, to the matrix-group recurrence.

For a connected group $A$, `Proper s` means that $s$ is elliptic and its
centralizer in $A$ is proper. `subset` removes the full-centralizer
terms of the chosen transversal. Coercing its members into $A$ gives
representatives of the corresponding conjugacy classes inside the
group. A conjugate of a noncentral element cannot be central, so the
existence and uniqueness in `EllReps` give the same properties for the
restricted transversal. `sum_rep` writes the off-diagonal sum in these
indices.

The centralizer $C$ and its neutral subgroup $L$ can be taken inside
$A$ or inside the ambient general linear group. The injective inclusion
preserves their relative index, which is exactly the component order.
For a central quotient $q$ of connected reductive groups with finite
centres the kernel is finite. Centrality is detected after projection
by `lift_central`. Therefore preservation and reflection of ellipticity
also give preservation and reflection of `Proper`.

If $qL$ is the target neutral centralizer, the restriction from $L$ to
this subgroup is a regular central quotient with kernel of order
$|L\cap\ker q|$. Postcomposing $q$ by an inner automorphism leaves both
the kernel and the preimage of the target centralizer unchanged. Its
regularity follows by polynomial substitution for matrix conjugation.
This lets the induction use the actual chosen target representative.
