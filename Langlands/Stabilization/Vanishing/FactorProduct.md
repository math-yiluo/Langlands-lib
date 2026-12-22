# Changing the global base pair

`FactorProductStatement` gives the product calculation of Arthur,
*A stable trace formula I. General expansions*, §9, pp. 119–125,
for a matching pair on a common extension. It uses the convention of
§4, pp. 59–62. `I` indexes the places in $V$. `O` indexes a common finite
set of exceptional places outside $V$, large enough for both base pairs.
All factors in the calculation are units. This is the finite calculation
after dropping factors equal to one almost everywhere.

For each of the original and translated data, take a rational endoscopic
base point and its adelic match. In `FactorProduct` the three entries of
`base` and `outside` are the factors I, II and $\mathrm{III}_2$ at this
base pair for the global splitting. `Rational` gives the three product
formulas of Langlands and Shelstad, *On the definition of transfer factors*,
proof of Theorem 6.4.A(ii), applied to the rational point.
The factor $\mathrm{III}_1$ occurs as a relative value `relative` on $V$
and an absolute value `absolute` outside $V$. `compactI` replaces I for
the hyperspecial splitting. The canonical value is the product of the
relative factors (9.6) and the preassigned value (9.5), including the
inverse of the single-torus adelic pairing `d`. As in Arthur, the
discriminants are absorbed into the orbital integrals. The three
numerators `N` are common inputs, as obtained on restricting to the same
local endoscopic Levis with the same auxiliary embeddings.

`OutsideComparison` uses the constancy of the change of splitting on
admissible local base pairs (Langlands–Shelstad, Lemma 3.2.A). A regular
pair on the common endoscopic Levi gives an alternative local base pair
on each side. Both factors of type I there restrict to the same Levi
values. `LocalComparison` uses the three tori and the frame of
`RelativeComparisonStatement` at each place in $V$ and identifies the
character with the Kottwitz character of the projected frame.

For the comparison of the two global base pairs, write $R_i$ for the
relative pairing on $V$ and $\alpha_{j,o}$ for the absolute pairing
outside $V$ for base pair $j=1,2$. The outside relative pairing is
$\alpha_{1,o}/\alpha_{2,o}$ by the quasi-split formula of
Langlands–Shelstad §3.4. `AdelicComparison` supplies the two single
classes, the maps to the relative cohomology group, the evaluations
at the fixed dual points, naturality and the local-global law (6.3.1).
The relative class uses the inverse of the first class. The conclusion
for (9.13) is
$$
 \left(\prod_i R_i\right)\left(\prod_o\alpha_{2,o}\right)^{-1}d_2^{-1}
 =\left(\prod_o\alpha_{1,o}\right)^{-1}d_1^{-1}.
$$
This uses the outside of $V$ throughout and a single inverse on the
right-hand absolute product, as follows by multiplying the identities
immediately before the final display on p. 124.

The other conclusions compare (9.8) and the canonical values. The
multiplier is $\prod_i\chi_i(z_i)^{-1}$ with the forward shift and the
ordering of (9.9), as detailed in [RelativeComparison](RelativeComparison.md).
Translating by the inverse parameter gives the positive exponent.
