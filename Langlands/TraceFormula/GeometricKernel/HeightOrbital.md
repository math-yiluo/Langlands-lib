# Regular orbital integral over height classes

Use the [orbital measures](FlagOrbital.md) $M$ and the further
[kernel and height measures](FlagVolume.md) $L$. Write $H$ for the
norm-one adelic group, $C$ for the twisted centralizer of a regular
rational point $s$ in $H$, and $N$ for the common kernel of its flag
heights. The covolume of the rational points in $N$ is $\kappa_L$.

The definition `FlagMeasures.heightWeight` in `Ordinary.Truncation.Data`
sets $v_p(x)=0$ if the circle character $\omega$ is nontrivial on $N$.
Otherwise it gives
$$
  v_p(x)=\int_{N\backslash C}\omega(a)W_p(s,ax)\,d_L\dot a .
$$
By `heightDensity_affine` the flag weight here is the signed sum of
strict cone indicators with arguments
$$
  \lambda_{I,q}(a) + \operatorname{pr}_I(H_0(t_{I,q}x)-p)
$$
from [FlagHeight](FlagHeight.md), for every representative $a$.
The parameter space of the inner integral is the quotient by the
common kernel. Identification with a real vector space and comparison
with a Levi weight would require further results.

`FlagMeasures.heightOrbital` is the expression
$$
  \kappa_L \int_{C\backslash H}
     v_p(x)\,\omega(x)\,f_{\rm av}(x^{-1}s\theta(x))\,d_M\dot x ,
$$
where $f_{\rm av}$ denotes the split-central average `average`
of the test function. For continuous $\omega$ trivial on rational
points, `heightOrbitalFunction_mk` proves independence of the outer
representative. `heightOrbital_eq` identifies the expression with
`regularFlagOrbital` for all parameters using totalized integrals.
The proof combines the [vanishing theorem](FlagAnnihilator.md) with
the covolume formula and cancels the strictly positive covolume to
obtain the representative formula.

For $\omega$ also trivial on the canonical split subgroup and tests in
`tests F G`, `integrated_regularHeightOrbital` supplies a common chamber
of absolute convergence for the outer integral and for every inner
integral used in its definition, with equality to the integrated
regular class there. The chamber is independent of the class, test,
character and compatible measures. The proof transfers both integrability
assertions from [RegularFlagOrbital](RegularFlagOrbital.md).
`heightOrbital_continues` gives the same polynomial continuation for all
these measure choices, of degree bounded by the number of simple-root
orbits.
