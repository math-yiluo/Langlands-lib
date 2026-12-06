# Spherical corner trace ratios for character intertwiners

Let \(U\) be a compact open subgroup of a locally profinite group \(G\),
and let \(\rho\) be an admissible complex representation. Suppose the
endomorphism \(A\) satisfies \(\rho(g)A=\omega(g)A\rho(g)\), with
\(\omega|_U=1\). If the fixed space \(\rho^U\) is a line, then for every
element \(f\) of the Hecke corner of \(U\),
\[
  \operatorname{tr}(\rho(f)A)
  =\chi_{\rho^U}(f)\operatorname{tr}(\rho(e_U)A).
\]
Here \(e_U\) is the Haar-normalized corner unit and \(\chi_{\rho^U}\) is
the character of the action on the fixed line. The traces are finite-rank
traces of the integrated actions composed with \(A\).

`CharacterTwistedSphericalTraceRatioStatement` states this consequence of
the fixed-space corner trace formula. In `characterTwistedSphericalTraceRatio`,
`mem_fixedVectors_of_character_twisted` puts the image of the fixed line
under \(A\) in the same line. The corner trace formula then applies to
both tests, and `cornerAction_eq_cornerCharacter_smul` gives the scalar
which factors out of the trace.
