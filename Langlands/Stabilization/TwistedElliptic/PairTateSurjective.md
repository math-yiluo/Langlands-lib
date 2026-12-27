# Surjectivity onto torsion coinvariants

Let \(f:S\to T\) be a morphism of tori over a number field \(F\), and
let \(q:X_*(T)\to M\) present \(M\) as the integral Galois module
cokernel of \(f_*\) on geometric cocharacters.
`LatticePresentation.toTorsion_surjective` proves surjectivity of
\[
 (\mathrm{pair}\ f).H^0 \longrightarrow (M_\Gamma)_{\mathrm{tors}}.
\]
When \(f_*\) is injective, `torsionEquiv` combines this with
`toTorsion_injective` from `PairTateKernel` to give a group isomorphism.

## Proof

Choose a common finite Galois splitting level \(E\). Surjectivity of
\(q\) and the splitting isomorphism let us write the desired coordinate
as \([q(jx)]\), with \(x\) a cocharacter over \(E\) and \(j\) geometric
extension. Choose a positive integer \(n\) annihilating that coordinate.

`larger_degree` generalizes the degree argument of
`GaloisCohomology.exists_le_dvd_finrank`. Choose a finite place of \(F\)
and apply `exists_le_localDegreesDvd` to obtain a finite Galois extension
\(L/F\) containing \(E\), with local degrees above this place divisible
by \([E:F]n\). A local degree divides \([L:F]\). The tower formula gives
\(n\mid [L:E]\).

Put \(d=[L:E]\). The coordinate of \(dx\) vanishes. By
`value_eq_zero_iff` there is a cocharacter \(u\) of \(S\) with
\([dx]=[f_*u]\) in the coinvariants at \(E\). Taking norms gives
\(dN_E x=f_* N_E u\), since the norm factors through coinvariants.
`norm_lat` identifies the extension of \(dN_E x\) with the norm at
\(L\) of the extended \(x\). Thus the extensions of \(N_Eu\) and
\(x\) form an admissible pair at \(L\). Transitivity of extension
preserves the coordinate. Evaluating `toTorsion_total` on this pair
with an arithmetic fundamental cocycle at \(L\) proves surjectivity.
