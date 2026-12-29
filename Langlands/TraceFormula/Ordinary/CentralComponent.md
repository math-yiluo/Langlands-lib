# A central torus in the ordinary trace family

The projection here follows Arthur, *A stable trace formula I. General expansions*, §§1 and 3, pp. 13–14 and 39–40. It combines the quotient change of variables in `CentralTorusAverage` with the proper Levi terms of `DiscreteData`.

Fix a connected reductive group $G$ over a number field $F$, its ordinary discrete data $B$, a central closed immersion $j:T\to G$ of a torus and a continuous circle character $\zeta$ of $T(\mathbb A)$ trivial on $T(F)$. Fix the compact subgroups for the tests and a Haar measure on $T(\mathbb A)^1$.

`CentralTorus.rational_in_levi` uses the description of each rational Levi as the centralizer of its split component. By `center_le_torusCentralizer`, a central point belongs to this centralizer on every test scheme. Apply the result on rational points and use naturality of the principal map. `principal_in_levi` passes to the image of the norm-one torus by `kernelEquiv` and `principal_iff`. Consequently every rational point of the embedded norm-one torus acts trivially on each inducing space, by the argument of `DiscreteComponent.trivialOn`.

`CentralTorus.component` equips $B$ with the transported character and measure of `CentralTorus.datum`, the split height-fibre Haar measure determined by `B.coordinates`, the invariant probability on the principal quotient and the compatible ambient quotient measure of `CentralQuotientMeasures`. The Borel structures come from the quotient topologies. In these coordinates `component_fibreFactor` is one by the Haar scalar formula.

Write $J_t(g)$ for the unprojected trace `B.trace` at radius $t$ in this measure and $g_z(x)=g(j(z)x)$ for a norm-one test. `component_projected` gives the identity

$$
 \operatorname{projected}_t(g)=
 \int_{T(F)\backslash T(\mathbb A)^1} J_t(g_z)\,\zeta(z)\,d\bar z
$$

with the intrinsic Haar probability `CentralTorus.probability`. The trace is invariant under changing the representative by a principal point, by `TraceTerm.trace_principal` applied in the finite sum. This permits `CentralTorus.average` to change the quotient. Under the component estimate on $g$, `component_integrable` pulls back integrability from `DiscreteComponent.projected_expansion` by the measure-preserving quotient homeomorphism. Principal invariance of the trace and triviality of the character on rational points identify the two integrands for any choices of representatives.
