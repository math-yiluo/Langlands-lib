# Continuity of induced action coefficients in the imaginary parameter

Let \(X\) be a `HeightModel` with height \(H\), compact measure \(dk\) and
unitaries \(U_\eta\) from the untwisted Hilbert space. For sections \(x,y\)
in that space and a norm-one group element \(g\), `action_eq` gives
\[
  \langle U_\eta x,\rho_\eta(g)U_\eta y\rangle
  = \int \eta(H(sg))\,\langle x(s), y(sg)\rangle\,dk(s).
\]
Indeed the section norm formula computes the inner product by restriction
to compact points. The twist on the first section is trivial there. Right
translation on the second section evaluates its twist at \(sg\). The
untwisted inner product in the integrand is integrable by the same section
norm law applied to \(x\) and the translate of \(y\).

`continuous_action` first varies the phase in the compact-open space of
continuous circle-valued functions on the norm-one group. This space is
second countable by local compactness and second countability of the
group. Evaluation at each point is continuous, and the integrable norm
of the untwisted amplitude dominates the integrands. Dominated convergence
therefore gives continuity. Precomposition by \(s\mapsto H(sg)\) is
continuous for the compact-open topologies, so the result pulls back to
the full space of characters.

This is an internal step in analyzing induced actions in the weighted
characters of J. Arthur, *A stable trace formula I. General expansions*,
§3, pp. 47–49, (3.14)–(3.15). For a spherical label `bounds` combines this
continuity with the separability and identification from `HeightModel` to
produce `PictureBounds`, assuming measurability and polynomial growth of
the transported weight entries on untwisted sections.
