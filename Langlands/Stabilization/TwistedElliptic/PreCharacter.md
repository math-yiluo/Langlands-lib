# Descent of the endoscopic character

In Labesse, *Stable twisted trace formula: elliptic terms* (2004),
§IV.3 (pp. 516–517), the character of an elliptic pair descends to
\(H^0(\mathbb A_F/F,K^*_{\rm ab}\to G^*_{\rm ab})\). We use the
three-term model of `PreTorus` for this group. Its topology
`preTopology` is the group topology coinduced by the edge from
\(V(\mathbb A_F)\), and `PreDual` is its Pontryagin dual.

## Further duality properties

`PreCharacterStatement` asks for two properties for anisotropic tori
over number fields. The second continuous cohomology group with
adelic class coefficients vanishes, in the explicit cochain sense of
`VanishesTwo`. Also, for a morphism \(f:U\to V\) between such tori,
the graph `TateImage` is carried to the graph for \(V\) by postcomposition
on geometric cocharacters and change of coefficients on continuous first
cohomology. The graph uses the arithmetic fundamental class as in
`GeometricCharacter`. These are the vanishing and naturality inputs to
the exact sequence argument of §IV.3.

## Factorization

For a given elliptic pair `E`, its induced dual point and a realization
`P` of the pre-endoscopic torus, `E.Descends P ψ` means
\(\psi\circ\mathrm{toPre}=\kappa^*\). The following steps prove
`descend_exists` when the realized torus is anisotropic.

1. By `GeometricCharacterStatement` and surjectivity of the quotient to
   coinvariants, every first cohomology class for the pre-endoscopic
   torus comes from a cocharacter.
2. Apply naturality in `PreCharacterStatement` to `P.i`. By the defining
   equation `Induces`, the value of the original character on the image
   of this class is determined by \(\bar\kappa\) on the resulting
   cocharacter. `pre_value` makes this value one. This proves `pre_trivial`.
3. By `toPre_exact` the original character therefore kills the kernel.
   By `AdelicCoefficientStatement` and the vanishing clause of
   `PreCharacterStatement`, `toPre_surjective` applies. The two edge maps
   agree after applying `toPre`, so `descendCharacter` gives a unique
   continuous factorization.

`E.Descent` records such a realization and character. `descent_exists`
also uses `EndoscopicRootsStatement` and `PreTorusStatement` to supply
an anisotropic realization for the induced dual point of an elliptic pair.
