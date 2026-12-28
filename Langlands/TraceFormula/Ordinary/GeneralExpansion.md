# The fixed-radius expansion in general position

This construction combines the general-position description following (3.12) with the section comparison for (3.13)–(3.16) in James Arthur, *A stable trace formula I. General expansions*, §3, pp. 45–49.

## The coefficient

`InductionParameters` gives each target Levi radial affine charts. The squared norm on a chart is $t^2+\|x\|^2$. Choose once and for all the measurable domains supplied by `AffineParameters.exists_regularDomain`. The function `coefficient` is `spectralCoefficient` computed with these domains. Only retained occurrences enter the transpose. Its support lies in the original inducing spectrum. For finite-dimensional Borel parameter spaces and measurable equality of representation classes, `measurable_coefficient` uses the lists constructed on the regular domains. With normalized axes, `ae_coefficient` shows that different radial charts give the same coefficient almost everywhere for (3.11).

`Separated` requires Weyl conjugations with their identifications of the outside fibres, and separation on aligned charts. One sufficient condition is `separated_of_fourier`, using the Fourier representations and identification of entire tested families from `InducedFourier`. With normalized axes, `Separated.regular` gives the occurrence bijection almost everywhere on every branch. Cancellation of the Weyl quotient against the weight gives `Separated.ae_weight`. On the diagonal the measure has mass one and the constituent is the original discrete class. Taking a point where both branch equalities hold proves `Separated.discrete` at **every** discrete class. This argument uses the diagonal measure itself.

## Expansion

`Separated.radius` uses the occurrence bijection, the measurable lists and `SectionFormula.restrictedRadius`. Under the section formula, relative trace assumptions and compatibility of level measures, `Separated.expansion` obtains
$$
 I_t(f)=\sum_M \frac{|W_0^M|}{|W_0^G|}
     \int a^M(\pi) I_M(\pi,f)\,d\pi
$$
with the coefficient just defined. Each product of absolute values is integrable. The local terms use the same height extension and descent on every Levi. This is a fixed-radius result.

`Separated.split` applies `IntertwiningComparison.invariant_split` to the same comparisons. It separates the discrete distribution, the proper inductions contributing to the unitary term (3.16), and the invariant weighted terms of the proper Levis. It additionally assumes the discrete estimate on the lifted test and agreement of the spherical global characters with their local labels. The existence of the radial charts and separated Weyl data, and the global and local analytic inputs in the section comparison, remain hypotheses.
