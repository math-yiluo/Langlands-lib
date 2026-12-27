# The class of one geometric adelic representative

In `Langlands.Stabilization.TwistedElliptic.RepresentativeClass`, the relation
`AdelicPair.RepresentativeClass P x z` means that a factorization of \(x\) in the connected
enlargement \(P\) represents \(z\) in `R.AdelicH0`. It retains the last existential in
`TorusResolution.HasAb` from `AdelicAbelianization`, with \(P\) and \(x\) fixed. This
separates the ambiguity of the factors and defects from the choice of a representative or
an enlargement in the connected construction of Labesse (2004), IV.2.

`existsUnique_representativeClass` assumes a factorization exists. It also assumes
`LiftedConjugationStatement`, the preimage identity \(\ell^{-1}(T_{\rm sc})=S_{\rm sc}\)
for \(\ell=R.\mathrm{lift}\), triviality of the two toral actions on their respective
covering tori, and compatibility of the lifts along \(\ell\). Under these hypotheses exactly
one class is represented. Here are the two parts of the proof.

## Constructing defects

Write \(\pi=P.\mathrm{ambientCover}\), \(\rho=\pi\ell\) and \(b_\sigma=B.\mathrm{toral}(\sigma)\),
suppressing torus inclusions where unambiguous. `ambient_preimage` uses `P.restrictT` to
pull membership in the enlarged torus back to the original torus, then `R.preimage` to lift
to \(T_{\rm sc}\). `stable_preimage` applies this to \(\ell(Y)\) and then uses the assumed
preimage identity to lift \(Y\) to \(S_{\rm sc}\).

For `exists_stable_defect`, choose the lifted conjugate \(y\) of \({}^\sigma k_\tau\) by
\(b_\sigma\). Project and use the multiplication law of the discrepancy to obtain
\[
 \rho((k_\sigma y)^{-1}k_{\sigma\tau})
   = b_\sigma\,{}^\sigma b_\tau\, b_{\sigma\tau}^{-1}.
\]
The right side is toral. The stable preimage calculation now gives \(d_{\sigma,\tau}\).
For `exists_ambient_defect`, take instead the lifted conjugate \(y\) of \({}^\sigma X\).
Substitute \(x=\pi(X)t\) in the discrepancy equation. Projection yields
\[
 \pi((\ell(k_\sigma)y)^{-1}X)=b_\sigma\,{}^\sigma t\,t^{-1},
\]
so the ambient preimage calculation gives \(w_\sigma\). `exists_defects` chooses these
solutions pointwise. The result `Factors.triple_mem_cycles` of `FactorsCycle` supplies
local constancy and all three cycle equations for any such choices. Taking the class gives
`Factors.exists_represents`.

## Comparing two choices

Use `LiftedCocycle.cover_change` to write \(X=X'v\) with \(v\in T_{\rm sc}\) projecting
to \(t't^{-1}\). By `LiftedCocycle.stable_change`, \(k_\sigma=k'_\sigma u_\sigma\) for
\(u_\sigma\in S_{\rm sc}\). The injectivity of the stable torus embedding makes this
choice locally constant wherever both \(k\) and \(k'\) are constant (`change_cochain`).
The comparison identities of `LiftedCocycle` specialized in `change_stable` and
`change_ambient` show that the first two components of the ratio of triples are
\(\partial u\) and \(f(u)\partial v\). Applying the quotient map to \(t't^{-1}\) yields
\((R.v\circ R.r)(v)\) by `P.v_spec`. Thus the ratio is exactly the total boundary of
\((u,v)\). `RepresentativeClass.unique` uses `QuotientGroup.eq` with this witness.
This comparison concerns the same \(P\) and the same \(x\) throughout.
