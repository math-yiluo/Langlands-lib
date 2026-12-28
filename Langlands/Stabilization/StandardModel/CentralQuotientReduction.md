# Central quotients by induction on proper centralizers

`CentralQuotientReduction.finite_input` implements the counting and
induction of Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8, Lemma 8.2, pp. 56–57, for the connected comparison.
It derives the `FiniteCenterInput` used by `SigmaConnected` from the
geometric hypotheses of `Geometry`.

For a finite central quotient $q:A\to B$ and a proper elliptic
representative $s$, put $L=C_A(s)^\circ$. The geometric image hypothesis
permits restriction to a central quotient of $L$ onto
$C_B(qs)^\circ$. The centralizers are reductive by hypothesis, connected
after taking the neutral subgroup, and have finite centre by ellipticity.
The complex span of the matrices of $L$ has strictly smaller dimension
than the span for $A$. The induction hypothesis thus gives the quotient
law for this restricted map. Applying `CentralFibres.weighted_index`
proves the individual term relation for $s$ and $qs$. When the target
representative is only conjugate to $qs$, first postcompose $q$ with
the required conjugation. This avoids using a quotient law in the
dimension currently under consideration.

`off` chooses one lift of each proper target representative. Preservation
and reflection of ellipticity, together with centrality detection,
give both class correspondences in `CentralFibres.sum_classes`. This
gives equality of the proper-centralizer sums. The assumed equality
of the Weyl numbers and `SigmaReductions.quotient_step` supply the
quotient law for use at the next dimension.

`reduce` passes the result to `SigmaConnected.reduce`. The remaining
finite-centre geometric hypotheses are equality of Weyl numbers under
central isogeny, preservation and reflection of ellipticity, surjectivity
on the neutral centralizers of proper elliptic elements, and reductivity
of these connected centralizers. The other inputs of the connected
reduction, including the comparisons on disconnected groups, are still
required.
