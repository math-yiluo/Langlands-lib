# Identifications and the existence of canonical comparisons

`TwistedInnerForm.Identifies.trans` composes two specified conjugators
\(y,z\). Write \(A,B\) for the special witnesses to the first
identification and \(B',C\) for the witnesses to the second. Fix
\(\sigma\), and suppress its subscript on the cochains. If
\[
 d_y=yB\sigma(y)^{-1}A^{-1},\qquad
 d_z=zC\sigma(z)^{-1}(B')^{-1},
\]
then the discrepancy for \(yz\) with witnesses \(A,C\) is
\[
 y(d_z B'B^{-1})y^{-1}d_y .
\]
Assume the ratio \(B'B^{-1}\) lies in the middle stable subgroup.
The product inside the parentheses then lies in that subgroup, and
`PrenormTransport.I_conj` takes it into the initial stable subgroup.
The point equation follows from associativity of the twisted action.

`specialIdentifies_of_centre` applies this calculation with the ratio
lemma `LPair.cochain_ratio_mem_I_of_special` under `SpecialCentreStatement`.
Inversion is `TwistedInnerForm.Identifies.symm` from `SpecialInnerComparison`.

`specialCanonical_of_inner` assumes `InnerCanonicalStatement` and uses
the inner comparison constructed in `SpecialInnerComparison` between the
two stable models. The ambient map of this comparison acts on geometric
points by \(g\mapsto y^{-1}gy\), which gives exactly the canonical
comparison in `SpecialCanonicalStatement`.
