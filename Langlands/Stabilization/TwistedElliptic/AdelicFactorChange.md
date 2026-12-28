# Changing the base point in the defect equations

`FactorChange.change` is a group calculation derived from the shape of the
two cover equations in `AdelicAbelianization` and `ObstructionClass`.
Write \(A,U,B\) for the actions of three toral factors, with
\(AU=\operatorname{Int}(D)B\). The action of the translated factor on
the base point's cover factor \(K\) has the form \(U(K)=Km\).
When \(A(m)=m\) we obtain
\[
D B(KW)=A(K(m\,U(W)m^{-1}))\,mD.
\]
Substitute this into \(pB(KWe)\), where \(p=aA(KJK^{-1})D\).
Using \(B(e)=e\) and commutation of \(m\) with \(D\) gives the product
with new defect \(Dme\).

`LiftedConjugation.IsAction.push` changes coordinates by a group
isomorphism \(E\). `push_comp` uses composition of lifted conjugations
and the formula for an inner action to verify the relation between
\(A,U,B\). In `IsAction.change` the Galois action in these coordinates
is \(\operatorname{Int}(K)\Phi\). Its compatibility with the original
action gives the conjugation by \(m\) in the preceding formula.

`Adelic.proj_mul_diagonal` removes a geometric factor after projection.
`Alignment.Induces.exists_toralExtension` gives a sufficient condition
for a correction on the enlarged torus to define the homomorphisms
in `ToralFactorTransfer`. A geometric morphism preserves the diagonal
subgroup, so it acts on classes. The local constancy follows by fixing
both the morphism and the Galois translate of an adelic representative
on a neighborhood. The restriction and second identities are checked
on representatives using `Alignment.Induces`.
