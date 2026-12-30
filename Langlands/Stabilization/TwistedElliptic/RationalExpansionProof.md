# Well-definedness of the rational elliptic expansion

`Langlands.Stabilization.TwistedElliptic.rationalExpansion` proves
`RationalExpansionStatement` for a connected reductive group over a number
field and a twist `θ` with quasi-semisimple origin and `SplitRegular θ`.
It concerns the rational sum in J.-P. Labesse, *Stable twisted trace formula:
elliptic terms*, §V.1, Proposition V.1.2. The comparison with the integral of
the diagonal kernel is a separate assertion.

The proof supplies the seven fields of `RationalExpansion.Inputs` to
`RationalExpansion.of_inputs`. Here is how the reduction uses them.

* `connectedTamagawa`, `splitMeasureStatement`, `quasiTamagawa` and
  `orbitMeasure` give the measures on the adelic group, the positive
  twisted centre, each stable centralizer and each orbit quotient,
  respectively. Their existence gives an `EllipticMeasures` family.
  Choosing one elliptic point in each rational twisted conjugacy class
  gives a representative set `Γ`.
* For a test function `f` and a character `ω` trivial on rational points,
  `orbitalConvergence` gives integrability of the central average at every
  adelic point. It also gives descent and integrability on the orbit
  quotient whenever `ω` is trivial on the adelic stable centralizer.
* Apply `ellipticFiniteness` to the compact topological support of `f`.
  Only finitely many `p ∈ Γ` can have `z x⁻¹ p θ(x)` in this support for
  some positive central `z` and adelic `x`. For every other `p` the
  central average vanishes along the entire orbit, so the corresponding
  term is zero. Finite support gives summability.
* At each elliptic point the uniqueness results for the four measures
  identify the terms computed with any two normalized families. The point
  itself supplies the existence hypothesis for uniqueness on the positive
  twisted centre. For two representative sets, match each point with the
  unique representative of its class in the other set. By
  `conjugationInvariance` the covolume, rational index and orbital integral
  agree on matched points. Reindexing the sum along this bijection gives
  the same `ellipticTrace` for both choices.
