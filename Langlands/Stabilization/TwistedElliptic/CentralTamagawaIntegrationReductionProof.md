# The analytic reduction of central Tamagawa integration

`centralTamagawaIntegrationReduction` proves
`CentralTamagawaIntegrationReductionStatement`. It assumes the order and
index formula `CentralTamagawaIndexStatement`. Write $x,y,z$ for the
connected covolumes of $K,B,H$, $L$ for the character index, $E$ for the
rational lifting index and $D$ for the adelic index. All three indices
are positive by the assumed arithmetic statement.

The proof applies `centralStripIntegration` to the actual adelic groups
and their embedded rational subgroups. The point exactness, centrality
and normality hypotheses follow from `CentralExactness`. The groups are
connected reductive, so their fixed Haar measures are right invariant
by `AdelicGroupPoints.adelicHaarUnimodularity`. Uniqueness up to scale
transfers right invariance to the given measures.

Use the measurable rational fundamental domains and the bases from
`CentralSequence.adapted_strips`. The logarithms vanish on rational
points, so both strips are rationally invariant. The adapted bases give
strip-preserving coset representatives and the kernel strip mass $x/L$
on the target strip. By `StripChart.mass_logStrip`, the source and
target strips on the respective rational domains have masses $y$ and
$z$. In particular the source test set has finite positive mass.

The arithmetic equality $xzE=yLD$ gives $Dy=E(x/L)z$ in the extended
nonnegative reals by positivity and cancellation of $L$. This is exactly
the mass comparison in the abstract criterion. Its conclusion applies
to every measurable nonnegative source function and every average
satisfying the given support and fibre conditions.
