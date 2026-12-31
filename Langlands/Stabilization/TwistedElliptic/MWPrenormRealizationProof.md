# Constructing the stable-class map

`mwPrenormRealization` proves `MWPrenormRealizationStatement`. Use
`prenorm`, `prenormExistence` and `mwAssociation` for the three input
assertions, and the first part of `mwParameters` for existence of a frame.
Fix the chart, inner form and frame.

For each rational quasi-semisimple point $r$, choose an ordinary prenorm
$X_r$ by `prenormExistence` and put $f(r)$ equal to its parameter class.
`MW.parameter_eq` identifies equality of $f(r)$ and $f(s)$ with
equivalence of $X_r$ and $X_s$. The stable comparison in `prenorm`
identifies this in turn with stable conjugacy of $r$ and $s$. The two
directions give descent to the quotient and injectivity there.

Applying the same comparison at $r$ twice gives the formula for any
prenorm $X$ of $r$. To see uniqueness of the descended map, evaluate
another map satisfying this formula at a representative of each class,
using $X_r$. In particular `MW.chi_prenorm` gives equality with `MW.chi`
whenever its inputs are supplied.

For an admissible pair whose base point is a special prenorm of $r$,
choose a special pair $X$ there witnessing the prenorm condition. The
formula for $X$ applies. `LPair.equivalent_of_special specialCentre`
compares $X$ with the special pair chosen at the same point in the
admissible pair, so `MW.parameter_eq` gives the required equality.

Finally suppose the group is quasi-split and the twist geometrically
inner. For a representative $p$ of a parameter class,
`mwRationalRealization` produces a point $r$ realizing $p$. Choose an
ordinary prenorm of $r$. By `MW.Realizes.associated` it is associated
with $p$, hence `MW.parameter_of_associated` identifies its parameter
with the given class. This proves surjectivity, completing bijectivity.
