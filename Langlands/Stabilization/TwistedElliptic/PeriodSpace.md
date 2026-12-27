# Partial periods of a complex dual torus

Let \(v:M\to N\) be an integral linear map of abelian groups. Write
\(H(A)=\operatorname{Hom}(A,\mathbb C)\) and
\(P(A)=\operatorname{Hom}(A,\mathbb C^\times)\). In `Points`, the
units of \(\mathbb C\) are written additively. `Space v` is
\[
    H(M) / v^*\operatorname{Hom}(N,\mathbb Z).
\]
The map `exp` on this quotient has values in \(P(M)\). It is induced
by the coordinate exponential \(z\mapsto \exp(2\pi i z)\).

This construction provides the underlying coordinates for the
exponential argument of Kottwitz–Shelstad, *Foundations of twisted
endoscopy*, §6.4, pp. 99–100. For the cocharacter map of a torus
quotient, taking only the displayed periods retains the full
quotient of integral character groups inside the kernel of `exp`,
including possible torsion.

## Proof

`expUnit_eq_zero` computes the kernel in one complex coordinate.
For a logarithm with trivial exponential, the integers obtained in
each coordinate form an additive map by injectivity of the integer
embedding. This proves `exponential_eq_zero`, which descends to
`exp_eq_zero` on the partial quotient.

If \(N\) is free, projectivity lifts any element of \(P(N)\) to an
additive logarithm. Pulling the logarithm back along \(v\) and taking
its class defines `move`. Changes of logarithm give precisely the
periods divided out above. `exp_move` identifies its exponential with
pullback on points. If \(v^*:H(N)\to H(M)\) is injective,
`move_injective` follows by cancelling this pullback in the equation
that a representative is a partial period.
