# Jacquet evaluation and scalar returns

`RGroup.WeylEvaluationStatement` uses a locally compact nonarchimedean
group $G$, a semidirect decomposition $P=MN$ with continuous projection
to $M$ and a closed unimodular subgroup $N$. Let $A$ be a smooth
irreducible admissible complex representation of $M$. Write $I$ for
normalized induction and $E=I(A)$. Take any family of smooth irreducible
$M$-representations $D_i$ with $G$-equivalences $V_i:E\to I(D_i)$.

Write $q$ for passage to the ordinary $N$-coinvariants of $E$, equipped
with the inverse half modulus twist on the $M$-action. The statement
asks for nonzero surjective $M$-maps $f_i$ out of these normalized
coinvariants with
\[
 f_i(qx)=(V_i x)(1).
\]
For every equivalence $e:D_i\to D_j$ it requires
\[
 f_j=e f_i\quad\Longleftrightarrow\quad V_j=I(e)V_i.
\]
Thus evaluation detects whether a change of inducing representation
identifies the two induced operators.

Let $B$ consist of the indices for which some equivalence $e:D_i\to A$
makes $I(e)V_i$ a nonzero scalar operator. The statement also says that
for $i\in B$ every such equivalence gives a scalar operator. For
$i\in B$ and $j\notin B$ no target equivalence identifies $f_i$ and $f_j$.

This internal formulation of normalized Frobenius descent isolates the
pair condition in `WeylOrbitCompressionStatement`. The intended family
comes from Weyl intertwining operators. The criterion for a pair uses
only the given equivalences $V_i$ and the resulting scalar locus.
