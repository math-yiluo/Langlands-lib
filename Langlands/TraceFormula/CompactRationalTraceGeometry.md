# Rational classes and centralizers on a compact left quotient

Fix a discrete subgroup \(\Gamma\) of a Hausdorff locally compact group
\(H\) with compact quotient \(\Gamma\backslash H\).
`LeftCosetSpace.exists_isCompact_representatives` gives a compact set
\(K\) meeting every left coset.

For a compactly supported function \(f\), the rational elements with
\(f(k^{-1}\gamma k)\ne0\) for some \(k\in K\) lie in
\(K\operatorname{supp}(f)K^{-1}\), with the closed support of \(f\).
Its intersection with \(\Gamma\) is finite. Every contributing rational
class meets this set, by translating a conjugating element into \(K\).
`exists_finite_rationalOrbitRepresentatives` takes one representative
per class.

For \(r\in\Gamma\) and \(c\in C_H(r)\), pick \(\gamma\in\Gamma\)
such that \(k=\gamma c\in K\). Then
\(\gamma r\gamma^{-1}=krk^{-1}\). There are finitely many values of
this expression in \(\Gamma\). For each such value
choose \(z\in\Gamma\) conjugating \(r\) to it by \(z^{-1}rz\).
Then \(z\gamma\in\Gamma\cap C_H(r)\) and \(zk\) lies in the
union of the finitely many compact translates \(zK\).
`compactSpace_rationalCentralizer_of_compact` uses the intersection of
that union with \(C_H(r)\) to cover the centralizer quotient.
