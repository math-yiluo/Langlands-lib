# Proof of supplementary vanishing for the selected traces

`familyVanishing` proves [FamilyVanishingStatement](FamilyVanishing.md)
under the hypotheses collected there. At the chosen label the resolutions
and spectral bounds give trace class and boundedness. Apply the ordinary
trace presentation in `FamilyVanishingLemmas` to obtain models of the
discrete characters and, by lifting, surjectivity onto the distinguished
member. Fix any such model.

The induction series gives the local inducing blocks, and cofinal
comparison converts `FactorPlaces` to the row hypothesis of the family
Hecke argument. This supplies `FamilyProbes` for every model. On the
enlarged side first choose companion models on the actual summands, then
apply the same implications with the independent place hypothesis for the
enlarged expansion. The probes then apply to every pair of models.

The ordinary presentation identifies the finite total with the sum of
`J.traced` over all data on every compatible family. For the enlarged
sum, `FamilyCompanionStatement` uses the product formulas to identify the
operator form with the trace twisted by $R$ on every companion test $f$.
Thus the extra piece is exactly
$\tfrac18(\operatorname{tr} I(f)-\operatorname{tr}(R I(f)))$.

In either case apply `FamilyProbes.supplementary` and `FamilyProbes.weights`
with the constant relative character $1$ to the given identity on products.
The first gives $d(\tau,g)=0$ for every selected label and every away
test. The second makes each expansion weight zero. Any element of a fibre
at a simple datum would give an ordinary index of strictly positive weight
by finite multiplicity. This proves emptiness of every such fibre, also
in the enlarged expansion where the ordinary weights are unchanged.
For any test at that datum, `HeckeMultiplicityStatement` gives the
compressed trace as the sum over this empty fibre. Uniqueness of the sum
gives trace zero.

Each extra summand would have weight $1/4$, so the companion index type is
empty. In `emptyNegative` the Hilbert sum isometry therefore sends every
vector of the negative space to zero. Its injectivity makes the space
zero. Since $(R+1)(Rx-x)=0$ for every $x$, we get $R=1$. The untwisted
and twisted traces coincide, hence so do the two component forms by the
same product identifications.
