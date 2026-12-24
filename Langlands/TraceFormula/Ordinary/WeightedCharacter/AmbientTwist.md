# Invariance of compact intertwining operators under ambient twists

Let \(G\) be an affine connected reductive group locally of finite type
over a nonarchimedean local field. Fix a cocharacter with Levi \(M\)
and two cocharacters with the same centralizer, defining parabolics
\(P,P'\) with radicals \(U,U'\). Assume the squared modulus
compatibility of `StandardIntertwining` and take a compact open
subgroup \(K\) with \(G(F)=P(F)K=P'(F)K\). Use the quotient measure
`pairQuotientMeasure` attached to \(K\).

For any smooth complex representation \(A\) of \(M(F)\), let
\(\Omega\) be `pairFullDomainRegion`, the set of unramified twists
where the standard integral is defined on the entire source induction.
Write \(J(z)\) for `compactFamily` at \(z\in\Omega\), between the
fixed compact pictures for \(A\).

Suppose \(\tau\) is an unramified character of the Levi whose
transport to \(M(F)\) agrees with the restriction of a smooth
character of \(G(F)\) trivial on \(U(F),U'(F)\) and \(K\).
`AmbientTwistStatement` gives
\[
  \tau z\in\Omega\ \Longleftrightarrow\ z\in\Omega,\qquad
  J(\tau z)=J(z)\quad(z\in\Omega).
\]
If \(\Omega\) contains a nonempty open subset and \(p,q\) are any
two rational continuation data for \(J\), then \(J_p(\tau z)=J_q(z)\)
whenever the respective denominators at \(\tau z,z\) are nonzero.

This is a consequence of character transport for the standard
integral and uniqueness of rational continuation. It isolates
the directions invisible in a compact picture, as needed for the
rank-one dependence of normalization in Arthur, *Intertwining
operators and residues I. Weighted characters* (1989), §2, pp. 28–29.
