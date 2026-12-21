# Barred presentations for finite parameter centralizers

`ParameterImage.barredOfFinite` constructs the quotient of a **finite**
parameter centralizer by the fixed dual centre. This is the barred group
used in Arthur, *The Endoscopic Classification of Representations*,
§1.4, p. 32 and §4.1, pp. 168–169, (4.1.10)–(4.1.11), and in Mok,
*Classification of Endoscopic Representations of Unitary Groups*,
§5.1, pp. 101–103, (5.1.7)–(5.1.9) and (5.1.13). The matrix construction
here is an elementary realization in this special case.

## Constructing the quotient

For a finite matrix group \(G\) and a normal subgroup \(Z\),
`finiteProjection` represents \(G/Z\) by permutation matrices via its
action on itself by left translation. The action is faithful by
evaluation at the identity. The permutation matrix recovers the
permutation, so the kernel of the composite from \(G\) is exactly
\(Z\).

Every complex function on \(G\) is polynomial in the matrix entries.
For fixed \(x\in G\) and each \(y\ne x\), choose an entry \(i,j\)
where the two differ. At \(z\in G\) the factor
\[
  \frac{z_{ij}-y_{ij}}{x_{ij}-y_{ij}}
\]
is 1 at \(x\) and 0 at \(y\). Multiplying over \(y\ne x\) gives the
indicator of \(x\), including the empty product for the trivial group.
`matrixRegular_of_finite` takes linear combinations of these indicators.

When \(Z\) is central, `finiteBarred` takes the range of this projection.
It is finite, hence reductive by `reductive_of_finite`. The identity
components on both sides are trivial. For \(G=S_\psi\), the subgroup of
scalars maps onto the fixed centre in the ambient matrix group, giving
the specified kernel. This construction requires no general assertion
about existence of algebraic quotients.

## Values on the components

The coefficients are those of Arthur §4.3, p. 191 (4.3.9), §4.4,
p. 198 (4.4.11), and §4.5, p. 200 (4.5.2)–(4.5.3), and Mok §5.5,
p. 121 (5.5.21), §5.6, p. 129 (5.6.30), and §5.7, p. 130.
The computation works for **any** `Barred` presentation of a finite
group since surjectivity gives finiteness of the image.

In any based torus of a finite group, the torus is trivial. Its chart
has no coordinates, since otherwise the constant tuples \(1\) and
\(-1\) would have the same image under an injective map. The positive
system is empty and the determinant of the empty matrix is 1.
`finiteRepEquiv` identifies the Weyl representatives with the elements
of the underlying subset. `finite_iWeight` therefore gives 1 on every
nonempty subset.

Each component is a singleton. Its element is elliptic by
`finite_elliptic`, so the elliptic transversal consists of this element
alone. For any `SigmaEnumerations`, `Barred.iPsi_of_finite` gives
\(i_\psi(x)=1\) and `Barred.ePsi_of_finite` gives
\(e_\psi(x)=\sigma(1)\). `Barred.sigmaPsi_of_finite` gives the same
\(\sigma(1)\) for the neutral factor. The single-component comparison
at the trivial group supplies the normalization by `SigmaComponent.bot`.
