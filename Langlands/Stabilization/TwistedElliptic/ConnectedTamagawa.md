# Tamagawa normalization for connected groups

Let \(G\) be a connected reductive group over a number field \(F\). The
measure on \(G(\mathbb A_F)\) in Labesse (2004), §V.1, is the Tamagawa
measure. This module specifies its scale by the covolume formula of
Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*
(2001), Theorem 3.5 and Corollary 3.6, p. 425.

## Computing a covolume

`AdelicMeasure G` uses the Borel structure of the adelic group. For a
basis \(\chi\) of the rational characters modulo torsion, lifted to
rational characters, `logStrip χ` is the inverse image of \([0,1)^r\)
under the \(r\) character logarithms. Write \(n_G\) for the order of
the torsion subgroup. The logarithmic box on the positive split
centre has mass \(1/n_G\) in the convention of Labesse (2001), §1.2,
pp. 410–411, used in `SplitMeasure`. Thus to express the covolume
on the norm-one quotient one divides the strip mass by \(1/n_G\).
For connected \(G\) the character lattice is torsion-free.

`IsCovolume m t` requires a Haar measure, \(t>0\), finite torsion,
the existence of a lifted basis and of a measurable fundamental
domain up to null sets for left multiplication by \(G(F)\), and

\[
  n_G\,m(D\cap\operatorname{logStrip}(\chi))=t
\]

for every such domain \(D\) and basis. Positivity rules out infinite
strip mass since its conversion to a real number would be zero.
`IsCovolume.unique` evaluates two proposed covolumes on the same
witnesses and proves their equality.

## Cohomological scale

`ShaOne G` takes the continuous nonabelian \(H^1(F,G)\) of `StableIndex`
and requires a representative \(z\) with
\(z_\sigma=x\,\sigma(x)^{-1}\) after diagonal inclusion into
\(G(\mathbb A_F\otimes_F\bar F)\). This is the adelic formulation
of the localization kernel for connected groups in Labesse (1999),
§1.4, Proposition 1.4.1. For a resolution \(R\) of the identity
inclusion of \(G\), `HasConnectedOrder` uses the ambient complex of
`EllipticIndex` to express

\[
 t = \frac{\#H^1_{\rm ab}(\mathbb A_F/F,G)}
            {\#\ker^1(F,G)} .
\]

Here the numerator uses counting measure in the connected case.
`IsConnectedTamagawa m` requires this order for some resolution and
the matching covolume. It characterizes the normalization using the
conclusion of Corollary 3.6. Comparison with the product of normalized
local gauge measures is a separate mathematical assertion.

`ConnectedTamagawaStatement` asks for finiteness of the localization
kernel, existence of a resolution, finiteness and independence of the
numerator's order for all such resolutions, and existence and uniqueness
of a measure with this normalization.
