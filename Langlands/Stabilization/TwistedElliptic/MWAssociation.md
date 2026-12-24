# From special points to the MW parameter

Mœglin and Waldspurger, vol. 2, VII.1.1–2, pp. 749–756, attach a Weyl
cocycle and a twisted torus coordinate to a rational semisimple element.
The proposition of VII.1.2, especially (iv) on p. 752, identifies equality
in the parameter quotient with stable conjugacy. `MWAssociationStatement`
formulates a geometric extension to the quasi-semisimple `LPair`s of
Labesse (2004), III.3.2–6, pp. 501–502. This extension also treats special
points for which a rational element of the given inner form has not been
chosen. It is a separate assertion in this module.

## The association

Fix a frame `A` and a twisted inner form `D`. For an `LPair` with point
$d$ and cochain $a$, `MW.Associated` uses a single $x$ taking $d$ to a
torus representative $q=x d\theta^*(x)^{-1}$ of the specified
coinvariant $\mu$. In these coordinates put
$$
 b_\sigma=x a_\sigma\sigma(x)^{-1}.
$$
For each $\sigma$ a lift $n_\sigma$ of the parameter's Weyl element
must satisfy $n_\sigma b_\sigma^{-1}\in G_q^\circ$. It carries
$\sigma(q)$ to $z_\sigma q$ by twisted conjugation, and its composite
with $\sigma$ preserves the Borel cut out by the frame in $G_q^\circ$.
The sign of the translation follows from
$\sigma(d)=z_\sigma a_\sigma^{-1}d\theta^*(a_\sigma)$ in `D.Descent`.
The connected correction implements the Borel choice of VII.1.2,
pp. 751–753. The comparison of two `LPair`s still uses Labesse's full
$I_d$ in `LPair.Equivalent`, including the fixed centre, as in the last
part of the argument on p. 755.

The statement asks for an associated positive parameter for every such
pair, and for equivalence of two pairs exactly when any associated
parameters are conjugate in the sense of `MWParameters`.

## Descent and fibres

Given this statement, `MW.parameter` chooses an associated parameter
and passes to the quotient. `parameter_eq` applies the two equivalence
criteria. Applying it at the same pair, with identity conjugator, gives
`parameter_of_associated` for an arbitrary associated representative.

`MW.Inputs` adds `PrenormStatement` and `SpecialPrenormStatement`.
The latter supplies a prenorm for each rational quasi-semisimple point
by Labesse III.4.9, p. 509. The former compares any two such choices by
III.3.6. Thus `onPoint_eq` both permits descent to `MW.chi` and proves
injectivity by induction on the quotient. `chi_prenorm` gives its value
using any prenorm.

For a special point, III.4.4, p. 504, identifies any two special pairs
above it. `ofSpecial_eq_parameter` uses this to replace the chosen
cochain. Consequently two values of `ofSpecial` agree precisely for
stably conjugate special points. `ofPair` sends
$(\delta^*,\kappa^*)$ to the parameter of $\delta^*$ and forgets
$\kappa^*$. It is invariant under simultaneous transport by
`AdmissiblePair.stable`. `chi_pair` gives its agreement with `chi`
on special prenorms. Finally `above_iff` applies the quotient equality
criterion for `PairExpansion.Classes`, identifying the fibres of
`PairExpansion.project` with equality of these parameters. Distinct
characters above the same special point can therefore have the same
parameter.
