# The integrated action of a central Schwartz test

`SchwartzOperatorStatement` concerns the test operator entering the
weighted trace of Arthur, *Canonical normalization of weighted characters
and a transfer conjecture* (1998), §2, pp. 4–8, (2.3)–(2.4). It gives a
construction on the nonarchimedean central Schwartz space from finite
levels and matrix coefficient estimates.

Let \(G\) be second countable, totally disconnected and locally compact
Hausdorff. Fix a strongly continuous unitary representation \(\rho\) on
\(H\), a closed central subgroup \(Z\) and smooth unitary character
\(\zeta\) acting as the central character of \(\rho\). Use compatible Haar
and quotient measures \(\mu,\mu_Z,\nu\) with both Haar measures right
invariant and \(\mu_Z\) regular. Use Borel measures on the group and
quotient. Assume `RGroup.SchwartzData` for these data and functions
\(\Xi>0,\sigma\ge 0\). In particular \(\sigma\) is continuous, invariant
under \(Z\), bi-invariant at some compact open level and has compact
sublevels modulo \(Z\). Each compact open \(J\) has finite-dimensional
fixed space \(H^J\), and coefficients between vectors in that space are
bounded in absolute value by a constant times \(\Xi\). On the chosen
quotient representatives, \(\Xi^2(1+\sigma)^{-s}\) is integrable for
some real \(s\).

There is a unique continuous complex linear map \(I\) from
`CentralSchwartz` into the bounded operators on \(H\) with their operator
norm satisfying `RealizesLifts`. This means
\[
 I(f)y=\int_G F(g)\rho(g)y\,d\mu(g)
\]
whenever \(F\) is continuous of compact support and its central projection
with weight \(\zeta\) equals \(f\). For **every** central Schwartz test
\(f\), the operator \(I(f)\) is trace class. For any \(J\) and
\(x,y\in H^J\), the integral below is absolutely convergent and
\[
 \langle x,I(f)y\rangle = \int_{Z\backslash G}
 f(g)\langle x,\rho(g)y\rangle\,d\nu(Zg).
\]
The inner product is linear in the second variable. If \(f\) and \(\sigma\)
are both bi-invariant at level \(J\), then \(P_J I(f)=I(f)=I(f)P_J\)
where \(P_J\) is orthogonal projection onto \(H^J\).
