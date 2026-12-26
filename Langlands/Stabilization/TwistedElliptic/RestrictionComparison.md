# Split measures and the character restriction diagram

The calculation after (6.4.14) in Kottwitz and Shelstad, *Foundations
of twisted endoscopy*, Astérisque 255 (1999), pp. 100–101, compares
indices for restriction of characters. `restriction_comparison` applies
that calculation to the split Haar ratio in `EndoscopicMeasure` and the
degree-one index in `Prestabilization`. These are the measures and the
index entering Labesse's elliptic coefficient in §V.4.

Fix an elliptic point \(p\) with stable centralizer \(I\) and a torus
resolution \(R\) of \(I\to G\). Put \(X=X_F^*(G)\), \(Y=X_F^*(I)\)
and \(\sigma=\theta^*\). The diagram uses the actual maps
\[
 X^\sigma \xrightarrow{b} X_\sigma \xrightarrow{r} Y
\]
of `ProjectionIndex` and `CentralizerCharacters`. For a matrix datum
\(U\), write \(C_0=\pi_0(\mathrm{centralQuotient}(U))\) and
\(P_0=\pi_0(\mathrm{overlap}(U))\). The notation `CentralComponents`
uses additive notation on the quotient by the identity component.
Conjugation preserves that component by continuity, as proved in
`connectedComponent_normal`.

## Hypotheses and conclusion

Let \(m,M,N\) be the endoscopic, ambient elliptic and stable measure
systems, and \(C\) the `Coefficient.GlobalData` for \(U\) over the same
number field. Besides `SplitCentreStatement`, `SplitMeasureStatement`,
`EllipticIndexStatement` and positivity of the order of \(C_0\), the
theorem uses the following inputs.

* An integral identification of \(X\) with the dual of `C.G.splitLattice`
  intertwines \(\sigma\) with the transpose of `C.θ`.
* `ConormIdentification m` identifies \(X_F^*(H)\) with \(X^\sigma\)
  for the endoscopic group \(H\). A character and its image must have
  equal logarithms on \(m.n(z)\) and \(z\) for each point \(z\) of
  the twisted positive centre.
* `RestrictionIndices p R U T` specializes `CoefficientIndices`.
  It requires \(rb\) injective and a sequence
  \(0\to Y/r(X_\sigma)\to C_0\to T\) exact at its first two groups.
  The image in the additive group \(T\) is in bijection with
  `R.DegreeOneCokernel`, and \(\ker r\) is in bijection with \(P_0\).

With these hypotheses the result in \(\mathbb R\) is
\[
 j(C)\,|C_0|=N.\mathrm{index}\;(m.\mathrm{ratio}\ M)\,|P_0|.
\]
The character and component comparisons are inputs to this reduction.
The formula uses the determinant on the split lattice. Replacing it by
the Jacobian of the adelic split space requires a separate comparison.
Identifications of Tamagawa and automorphism factors are also separate.

## Proof

`invariantProjection_transpose` computes \([X_\sigma:b(X^\sigma)]\)
as \(j(C)\). Its positivity and that of \(|C_0|\) imply finite index
of \(rb\) by `CoefficientIndices.order_eq`. Thus the finiteness needed
for the Haar ratio follows from the diagram.

Take a normalized Haar measure on the positive centre of \(I\) from
`SplitMeasureStatement`. `CompatibleSplitHaar.mem` shows that the
centralizer inclusion sends its points into the twisted positive
centre. Otherwise the open complement of that closed subgroup would
have a nonempty open preimage, giving positive mass against one of
the two equal pushforwards and zero against the other.

`EllipticEndoscopy.Measures.ratio_eq_restriction` composes the
identification of endoscopic characters with \(rb\). Its evaluation
on this positive centre follows from the conorm logarithm hypothesis
and functoriality of `characterLog`. The source is torsion-free by its
inclusion in the free lattice \(X\). `ConormCharacters.ofFiniteIndex`
supplies integral coordinates, and `ratio_eq_character_index` gives
\(m.\mathrm{ratio}\ M=[Y:rb(X^\sigma)]\), including torsion.
Finally `StableMeasures.index_eq` identifies \(N.\mathrm{index}\)
with the order of the chosen degree-one cokernel. Substitution into
`coefficient_indices` proves the formula.
