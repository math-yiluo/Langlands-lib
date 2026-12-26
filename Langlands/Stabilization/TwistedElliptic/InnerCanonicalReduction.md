# Constructing the canonical comparison from induced transports

`innerCanonicalReduction` proves `InnerCanonicalReductionStatement`.
Fix an inner comparison and resolutions \(T,R\). Use the alignment,
correction and transport existence hypotheses in turn to obtain
\(A,B,\varphi\). The bijectivity and topology hypotheses apply to this
same transport. The auxiliary lemma `exists_equiv` equips the bijective
homomorphism \(\varphi_* \) on degree-zero classes with the structure of
a topological group isomorphism \(C\). Continuity of the inverse follows
from openness. Its forward map is definitionally the original map.

To check `T.Canonical`, retain the chosen alignment as an existence
witness. Apply correction existence to every alignment and transport
existence to each correction. For any resulting induced transport
\(\varphi'\), the homotopy hypothesis compares \(\varphi\) with
\(\varphi'\). By `Homotopy.onH0_eq` the two homomorphisms agree.
Evaluation at an arbitrary class gives \(\varphi'_*(z)=C(z)\), as
required. The theorem is conditional on the six inputs in
`InnerCanonicalReductionStatement`.
