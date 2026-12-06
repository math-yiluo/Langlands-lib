# Character-weighted trace on a fixed cuspidal summand

`RestrictedCuspidalCharacterTraceFactorization` expresses the weighted spectral contribution of an irreducible closed summand preserved by the character multiplier. For a factored test with finite set \(S\), write \(R\) for the full cuspidal integrated operator, \(J\) for the unitary multiplier and \(P\) for the summand. The compression of \(RJ\) to \(P\) is trace class under the stated integrability and archimedean trace class conditions. Its trace is

\[
  c\,\operatorname{tr}\sigma(f_\infty)
    \prod_{p\in S}\operatorname{tr}\bigl(\rho_p(f_p)A_p\bigr).
\]

The representations \(\sigma\) and \(\rho_p\) are the chosen archimedean and local factors of \(P\). The coefficient \(c\) is nonzero. It and the local intertwiners \(A_p\) serve for all tests whose finite set contains the exceptional set. The \(A_p\) fix the integral fixed lines off that set and satisfy \(\rho_p(g)A_p=\omega_p(g)A_p\rho_p(g)\), where \(\omega_p\) is the pullback of the adelic character to the \(p\)-component. This is the fixed-summand factorization used for the weighted spectral expansion in Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*, §8.10.

The proof restricts \(J\) to a unitary on \(P\) and uses the open kernel to find a compact tail on which the character is trivial. `restrictedCuspidalCharacterIntertwiners` gives the \(A_p\) on the chosen local representations. Occurrence separation and an enlargement with nonzero tail projection give the irreducible unit-space model. `unitCharacterTraceFactorization` then supplies the trace and the nonzero coefficient for a character trivial at infinity. The archimedean intertwining isometry from `unitAction_isotypy` conjugates the integrated archimedean actions, so their traces agree. Finally, compression of the integrated action to \(P\) gives the integrated restricted action, and preservation of \(P\) identifies the compressed weighted operator with its composite with \(J|_P\).
