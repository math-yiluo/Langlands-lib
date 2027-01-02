# Central projection and splitting on the original sections

For one ambient Levi $N$, one test $f$ and one radius $t$, `CanonicalSections`
collects inputs for the passage from (3.14) to (3.15) of Arthur,
*A stable trace formula I. General expansions*, §3, pp. 47–49. The radius
formula on every central translate of the lift uses the original global
weights. The inputs also include the forward model for the normalization,
a local realization with compatible measures, agreement on the test image
along the full axes and measurability on the spectrum. The construction is
conditional on these data. The finite profile condition is separate.

`blocks` restricts the normalized local operators to the common regular
domain and applies the canonical ray estimates to the test blocks. This
leaves the global operators in the radius formula unchanged.

`fibre` works directly with the original local weights. For $M\le K\le N$,
integrate the local trace over the complementary axis for $K\le N$.
The realization gives the local integral, and generic regularity puts the
branch in the spectrum of $K$. Compatibility with the full axes then
identifies the result with the weighted character on that branch for
almost every parameter of $M\le K$.

Under finite profiles, `projected` obtains summability on all unrestricted
labels from the compact picture estimates and applies central averaging.
`splitSum` uses the absolutely convergent splitting of the forward model
and the fibre identity. The inducing Levi remains the outer index. For an
index outside $N$ every term vanishes since there can be no intermediate
$K$.

`mass` sums the integrals of the norms of the original full terms over
spherical labels for a fixed pair of inclusions. For `induced_bound`, assume
finite profiles at the chosen radius on every Levi, measurable equality of
representation classes, and separated induction parameters with values in
finite-dimensional real normed spaces equipped with their Borel
σ-algebras. Under these hypotheses `induced_bound`
bounds the integral of the absolute coefficient times the absolute
weighted character for the induced measure by this mass. The branch
comparison first bounds the cost of collecting equal constituents. The
triangle inequality on the complementary axis and absolute disintegration
then give the bound label by label, and summability permits the final
comparison of series. This is a fixed-radius estimate.
