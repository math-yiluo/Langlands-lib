# Approximation on archimedean rational components and pairs

We specialize the approximation results of `ArchDensity` and
`ArchProductDensityProof` to the models of `ComponentArch` and
`ComponentArchProduct`. The central character and compact types follow
Arthur, *A stable trace formula I*, §1, pp. 13–14 of the retained PDF.
The conjugate tensor application uses the two-copy convention of
*A stable trace formula III*, §6, p. 74 of the retained PDF.

Take a multiple group with a common central torus over a characteristic
zero topological field, with real reductive structures on each rational
component group and its quotient by the central image.
`RationalTest.toSchwartzArch` applies `archHeckeToSchwartz` on every
component. The product topology gives continuity and evaluation at
each tagged point recovers the input value, proving injectivity.

Suppose the field is Hausdorff and the character is continuous.
Then the transported component characters are continuous, so the local
dense range theorem applies to every quotient projection. Density in the
product topology gives `denseRange_toSchwartzArch` and `heckeArch_dense`.
On two copies, `heckeArchPair_dense` uses `archProductDensity`
on every pair of components. This gives continuous dense inclusion for
the full two-factor test spaces.

The inclusion of the Hecke tensor $a\otimes\overline b$ agrees with the
Schwartz tensor of the included factors, by evaluation on any two tagged
points. The image of the product of the two single-copy Hecke spaces is
dense in the product of the two single-copy Schwartz spaces.
Joint continuity therefore places every $f\otimes\overline g$ in the
closure of these Hecke tensors for the full product Schwartz topology.
`eq_on_schwartzArchTensorConj` uses the closed equalizer of two
continuous distributions to transfer equality on Hecke conjugate
tensors to equality on Schwartz conjugate tensors. Equality on the
entire product Hecke space determines the two distributions on the
entire product Schwartz space by `DenseInclusion.restrictDistribution_injective`.
