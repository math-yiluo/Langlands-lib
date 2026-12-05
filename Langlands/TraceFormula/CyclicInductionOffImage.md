# Detecting the rational induction image

`exists_restrictionEmbedding_intertwiner` shows that a regular elliptic
rational class belongs to the rational induction image up to conjugacy if
the determinant twist is trivial on its norm-one adelic centralizer.

The proof takes \(E=K[X]/(\operatorname{charpoly}(q'))\), a field by
ellipticity. Multiplication by the generating root in a power basis has
the same characteristic polynomial as \(q'\), so the two matrices are
rationally conjugate. For an idele of \(E\), rank-one adelic restriction
gives an element commuting with multiplication by the root and with
determinant equal to the idele norm. Conjugation yields a point in the
centralizer of \(q'\). Removing a suitable positive real idele makes this
point norm one. The norm of the positive idele lies in the positive scalar
group, on which the finite-order character is trivial.

The resulting triviality on all idele class norms from \(E\) supplies a
\(K\)-embedding \(L\to E\) by `exists_algHom_of_trivial_on_norm`. In a basis
of \(E/L\), multiplication by the root gives the required upper matrix.
Restricting this action to \(K\) preserves the characteristic polynomial,
and the rational conjugacy theorem supplies the intertwiner.

This proves the field-containment and conjugacy step in the proof of
Henniart–Herb, §7.3, printed p. 165.
