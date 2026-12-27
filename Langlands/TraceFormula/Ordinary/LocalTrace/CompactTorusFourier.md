# The diagonal spectral integral on a compact abelian quotient

The diagonal of the tempered parameters in Arthur, *A stable trace formula
III*, §6, (6.2) and (6.4), pairs a character with its contragredient.
For a torus with compact quotient by the prescribed central subgroup, one may
fix an extension of the central character and work on the quotient. The
remaining characters are the continuous unitary characters of that compact
abelian group. This page treats the Fourier calculation on the quotient
itself. It uses no assertion about the existence of a central extension of a
given character or the classification of representations.

Let \(Q\) be a compact Hausdorff abelian topological group with its Borel
space and a weakly regular left invariant probability measure \(\mu\).
For \(f,g\in C(Q,\mathbb C)\) and \(\chi\in\widehat Q\), put

\[
  \operatorname{trace}_\mu(f,\chi)=\int_Q f(x)\chi(x)\,d\mu(x),\qquad
  \operatorname{diagonal}_\mu(f,g,\chi)
    =\operatorname{trace}_\mu(f,\chi)
       \overline{\operatorname{trace}_\mu(g,\chi)}.
\]

`hasSum_diagonal` proves that the sum of the diagonal over the dual equals
\(\int_Q f(x)\overline{g(x)}\,d\mu(x)\). With any measurable structure
on the dual having measurable singletons, `integrable_diagonal` proves
absolute integrability for counting measure, and `integral_diagonal`
gives the same equality for the Bochner integral. No countability assumption
on the dual is needed.

The vector `vector μ χ` in \(L^2(\mu)\) represents the function
\(\chi^{-1}\). Thus its inner product with \(f\), linear in \(f\), gives
the trace in the displayed convention. Orthogonality follows by integrating
the quotient of two characters. The integral vanishes off the diagonal by
translation invariance and equals one on it by normalization.

`CompactExtension.separates` applied to \(x/y\) gives separation of
distinct points. The Stone–Weierstrass result
`CompactCharacterCompleteness.span_topologicalClosure_eq_top` therefore
gives density of the character span in the uniform norm. The map from
continuous functions to \(L^2(\mu)\) is continuous with dense range.
Passing the span through this map and reindexing by inversion proves
`dense_span`. The resulting Hilbert basis gives the series identity by
expanding the inner product of \(g\) with \(f\). Absolute summability
follows in \(\mathbb C\), and the sum of Dirac measures gives the integral
against counting measure.
