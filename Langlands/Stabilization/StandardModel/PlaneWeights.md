# Both coefficients for planes

Arthur, *The Endoscopic Classification of Representations*, §5.2,
pp. 263–266, (5.2.4) and its application, and p. 268, (5.2.14),
uses the component inverting every rotation. See also Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, arXiv:1206.0882v5, §6.2, pp. 160–163, (6.2.1), (6.2.6)–(6.2.8)
and (6.2.11). In the single plane case this gives the positive
coefficient $1/2$ before division by the component group order.

`PlaneWeightsStatement` combines `CriticalComponentsStatement` and its
premises with `SigmaStatement` (Arthur, §4.1, pp. 167–169, Proposition
4.1.1 and (4.1.11), and Mok, §5.1, pp. 100–101, Proposition 5.1.1).
The inputs `Determinants` and `Rotations` describe the unbarred
centralizer and the action on its planes. They are the types of data
provided by `PlaneBlocksStatement` for the split plane matrices.
The elliptic condition on the barred group is exactly determinant bit
one on each plane. For $q$ planes the rational Weyl coefficient is
$1/2^q$ on that set and zero elsewhere. It agrees in $\mathbf R$ with
the elliptic sum using the constants of the comparison theorem.

With the unitary labels of `MokSignsStatement` and the Weyl computation
`WeylWeightsStatement`, the formulation also identifies the actual
coefficient with `torusWeight` of the first $q$ signs, and its product
with the reciprocal component order with `unitaryWeight`. The equality
of elliptic sets uses the same labeling as the coefficient. This is the
factor to which `CriticalCoefficientsStatement` applies the global
twisted endoscopic coefficient in Mok (6.2.2).
