# Local character intertwiners on a fixed cuspidal summand

Suppose a character multiplier preserves a closed cuspidal summand, and
write \(J\) for the corresponding isometry on the cuspidal space. At a
finite place \(p\), write \(\eta_p\) for its character and assume that
\(\pi(g)J=\eta_p(g)J\pi(g)\) for \(g\) in the local group. Composing a
local occurrence \(j_p\) with \(J\) exhibits \(\eta_p\otimes\rho_p\) in the
same summand. An open character kernel ensures smoothness, and scalar
twisting preserves irreducibility. Local uniqueness gives an equivalence
\(A_p\) from \(\eta_p\otimes\rho_p\) to \(\rho_p\), in the direction
\(\rho_p(g)A_p=\eta_p(g)A_p\rho_p(g)\).

`RestrictedCuspidalCharacterIntertwinersStatement` chooses these
equivalences at all finite places. Outside a finite set containing the
exceptional places of the local factors, the input character kills each
integral subgroup. Then \(A_p\) preserves the one-dimensional space of
integral fixed vectors. Its scalar on that space is nonzero, and dividing
by the scalar makes \(A_p\) the identity there.

The determinant weight in Henniart–Herb, *Automorphic induction for GL(n)
(over local non-archimedean fields)*, §8.10, has the intertwining direction
used here. This local normalization allows the fixed lines outside a
finite set to have trace factor \(1\).
