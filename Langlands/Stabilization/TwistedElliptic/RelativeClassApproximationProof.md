# Relative approximation for a geometric special point

`Langlands.Stabilization.TwistedElliptic.relativeClassApproximation` proves
`RelativeClassApproximationStatement` from `SpecialObstructionInputs`.
This is the formulation there of the approximation step in J.-P. Labesse,
*Stable twisted trace formula: elliptic terms*, J. Inst. Math. Jussieu **3**
(2004), 473–530, IV.1.1–2, pp. 510–511. The proof here works directly with
the supplied resolution. It uses the torus complex of the stable model, so
it needs neither a rational representative of the geometric point nor an
additional application of the specialness hypothesis.

Write the relative complex as
$S_{\rm sc}\xrightarrow{f}T_{\rm sc}\xrightarrow{g}V$, where $g=v\circ r$,
and the ambient complex as $T_{\rm sc}\xrightarrow{r}T$. The ambient map is
identity on $T_{\rm sc}$ and $v$ on $T$. For an adelic relative class $t$ we
seek cycles $x,e$ and an ambient class $u$ such that

$$
 t=[x][e]\,\mathrm{fromAmbient}(u).
$$

The two vanishing conditions are imposed on representatives. Every value of
$x$ must be one over $\bar F\otimes_F F_v$ at every infinite place $v$, and
every value of $e$ must project to one in the quotient by diagonal points.

## Choosing a common finite level

Choose a cycle $z$ representing $t$. `Approximation.exists_triple` takes the
compositum of splitting fields for the four tori and the levels provided by
`ApproximationLevel` for the two cochains and the last point of $z$. For the
one-variable cochain it applies the two-variable result to the first
projection, then fixes the second argument at the identity. At the resulting
level $E$ all three entries are given by characters with values in the ideles
of $E$, with cochains on $\Delta=\operatorname{Gal}(E/F)$.

`triple` inflates these cochains and realizes their values on geometric adelic
points. `triple_cycle_iff` compares the three equations by equivariance,
functoriality and injectivity of realization. Restriction onto $\Delta$ is
surjective, so the equations on the absolute group imply the finite equations.
In the other direction restriction is locally constant, as required for the
inflated cochains.

## Correcting the representative at infinity

`ApproximationCoordinates` gives the character diagram and freeness needed by
`Splitting.approximate` in `ApproximationCycles`. Use the splitting from
`ApproximationScalars`, constructed by prescribing signs of real parts at all
embeddings and computing the integral periods of logarithms. This gives a
cycle with coefficients in $E^\times$ and a parameter $(l,w,p)$ with idele
coefficients, with $p$ invariant. At every embedding the original cycle equals
the product of the principal image of the first cycle and the parameter cycle

$$
 \bigl(\partial l,\ f(l)\partial w,\ g(w)v(p)\bigr).
$$

The comparison is simultaneous in all embeddings and cochain arguments.
In particular, the parameters for the boundary have been produced over
ideles. This uses the norm in `ApproximationEmbeddings`, which extends its
archimedean coordinates by one at the finite places.

Realize and inflate the principal cycle to get $e$. `realize_diag` makes its
projection one in each term. For the parameter cycle, `parameter_class`
inflates $l$ to a locally constant cochain and uses `CoeffComplex.toCycles`
with the realized $w$ to form the total boundary. Invariance of $p$ makes
$(1,1,p)$ after realization an ambient cycle. Write $u$ for its class. The
product $y$ of the boundary and the image of this ambient cycle has exactly
the three parameter entries after realization, and its class is
$\mathrm{fromAmbient}(u)$.

Finally `decompose` takes $x=z/(ey)$ in the group of cycles.
`realize_infinity` converts equality of the character values at the embeddings
into equality over $\bar F\otimes_F F_v$. Applying this to each entry shows
that $x$ is trivial there, including at every argument of the two cochains.
Passing the identity $z=xey$ to the quotient gives the required equality.
