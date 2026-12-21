# Orbital integrals at special points

Labesse, *Stable twisted trace formula*, §V.3, pp. 526–527, associates
an integral to a special point \(\delta^*\) and a character \(\kappa^*\)
of its relative abelianized adelic class group. `Enlargement.Volume.orbital`
is the Bochner integral
\[
 O_{\delta^*}^{\kappa^*}(f)=
 \int_{A(\mathbb A_F,\delta^*,L)}
 e(I_x)\kappa^*([x]) f(\delta_x)\,dx.
\]
The volume has the normalization of `SpecialMeasure` when it satisfies
`Tamagawa`. Both the endpoint and the class use `SpecialSpace`. The sign
is evaluated on the endpoint in the original group by `OrbitalSign`.

`SpecialOrbitalStatement` gives the geometric and analytic assertions
needed for this definition. For a quasi-semisimple origin and split
regularity, it asks for properness of the endpoint and of the map
\((z,x)\mapsto z\delta_x\) with \(z\) in the fixed positive split centre.
It asks for existence and uniqueness of the product of local signs, local
constancy of the sign, and continuity of the character evaluation. For
each test \(f\), both \(f\) and the central average \(f^0\) must give
continuous, compactly supported and absolutely integrable integrands.

The following integral identities are proved separately from these
analytic assertions.

* `norm_integrand` uses that a sign and a circle element both have
  norm one. `orbital_empty` gives zero on an empty space.
* `orbital_mul` pulls a constant \(\chi([x])\) out of the integral for
  \(\chi\kappa^*\). This is the calculation used in Proposition V.3.1.
* `orbital_compare` changes variables by a measure-preserving comparison
  between special spaces. If characters agree along its graph, the
  integrands agree because endpoints and hence signs agree.
* `orbital_rational` uses the rational comparison instead. Its endpoint
  condition identifies the chosen endpoint of the ordinary coset with
  the special endpoint. Equality of character evaluations on the graph
  then identifies the integral with that in `KappaOrbital`.

These last two results assume the indicated comparisons and character
identities. They apply to either test used in the expansion.
