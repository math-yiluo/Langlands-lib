# Detecting degree-two classes by principal idèles

`IdeleLatticeInjectionStatement` and `ideleLatticeInjection` state and
prove the following consequence of global class field theory. For a
finite Galois extension \(E/F\) of number fields, write
\(G=\operatorname{Gal}(E/F)\). Let \(q\mid v\) be finite places of
\(E,F\), and \(X\) a free integral representation of \(G\). Suppose
that the only vector fixed by every automorphism from
\(\operatorname{Gal}(E_q/F_v)\) is zero. The principal embedding then
induces an injection
\[
 H^2(G,E^\times\otimes X)\longrightarrow H^2(G,J_E\otimes X),
\]
where \(J_E\) is the idèle group. The tensor products carry the diagonal
action. This form of detection is useful when \(X\) is the cocharacter
lattice of a torus split by \(E\) and anisotropic at \(v\).

The proof applies `tensor_injective_two_of_tate_lift` to the exact
sequence of units, idèles and idèle classes. `fundamentalTate` supplies
the Tate class on the quotient. It remains to lift its restriction to
the decomposition subgroup \(D\) through the idèles.

`finite_fundamental_lift` carries out the finite-place construction of
`Langlands.Stabilization.Elliptic.TorusShaLift` with the fields in an
arbitrary common universe. Choose a normalized cocycle for the local
fundamental class and insert its values at \(q\), with unit components
elsewhere. Equivariance of this insertion gives the cocycle equation.
Use the inverse of the completion group's isomorphism onto \(D\) to
obtain an idèle cocycle on \(D\). Compatibility of the local and global
fundamental classes supplies a one-cochain of idèle classes. Transporting
it by the same inverse, its coboundary is the quotient of the projected
idèle cocycle by the restricted global cocycle. Hence the two classes
agree in \(H^2(D,C_E)\), as needed.
