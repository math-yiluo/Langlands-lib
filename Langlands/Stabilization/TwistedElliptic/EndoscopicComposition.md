# Composition of induced pre-endoscopic transports

`endoscopicComposition` proves `CompositionStatement` of
[EndoscopicTransportReduction](EndoscopicTransportReduction.md). Given two
lifts with corrections inducing transports $\varphi$ and $\psi$,
`PreIndex.Lift.Correction.compose` constructs a correction of `Lift.trans`.
`PreIndex.Lift.Induces.compose` proves that this correction induces
`φ.comp ψ` on the complexes of adelic classes. Once the lifts, corrections and
induction identities are given, this argument needs no further use of `Good`
or `Related`.

## Galois conjugates

The calculation adapts [CorrectionComposition](CorrectionComposition.md) to
[the pre-endoscopic complex](PreTorus.md). Write $f=i\mathbin{\gg}j$ for
its first differential, $r$ for the covering map and $v$ for the quotient map.
The second differential is $vr$. Use primes and double primes on these maps
for the middle and final indices. Denote the lift maps by $(t,a,b,c)$ and
$(t',a',b',c')$, and the corrections by $(Z,V,W)$ and $(Z',V',W')$.
We use addition for the torus laws, juxtaposition for composition in function
order, and ${}^\sigma h(x)=\sigma(h(\sigma^{-1}x))$.

As in [CorrectionConjugates](CorrectionConjugates.md), the first correction
provides explicit morphisms for three Galois conjugates on geometric points.

| Morphism | Formula |
| --- | --- |
| `twistT` | ${}^\sigma t=t+r'(f'Z_\sigma+V_\sigma v)$ |
| `twistC` | ${}^\sigma c=c+v'r'V_\sigma$ |
| `twistV` | ${}^\sigma V_\tau=f'W_{\sigma,\tau}+V_{\sigma\tau}-V_\sigma$ |

The first formula is the displacement identity (`actT`). For the second,
lift a quotient point through $v$ by `TorusResolution.geometricExact` and
apply $v'$ to the first formula. The square $v't=cv$ and the relation
$v'r'f'=0$ from `preComplex` give `actC`. The third formula rearranges
`Correction.second`. Since $Z,V,W$ are locally constant and multiplication
in the Galois group is continuous, these formulas give local constancy of
the morphisms themselves.

We also need `actB`, the identity
$$
{}^\sigma b=b+f'Z_\sigma r+V_\sigma vr.
$$
The two sides agree after applying $r'$ by `actT` and $r'b=tr$. By
`pow_eq_one_of_r_eq_one` the kernel of $r'$ is killed by some positive
integer $n$. Write the input as $ny$ by `geom_divisible`. The difference
at $y$ lies in the kernel, so the difference at $ny$ vanishes.

## The composite correction

`compositeZ`, `compositeV` and `compositeW` are the morphisms
$$
\begin{aligned}
 Z''_\sigma &= a'Z_\sigma+Z'_\sigma\,{}^\sigma t,\\
 V''_\sigma &= b'V_\sigma+V'_\sigma\,{}^\sigma c,\\
 W''_{\sigma,\tau} &= a'W_{\sigma,\tau}
    +Z'_\sigma r'\,{}^\sigma V_\tau
    +W'_{\sigma,\tau}\,{}^{\sigma\tau}c.
\end{aligned}
$$
They inherit local constancy. If $x$ is central in the ambient group and
$v(x)=0$, the first centre condition gives $Z_\sigma(x)=0$. Thus
${}^\sigma t(x)=t(x)$. The ambient conjugation fixes the central image of
$x$, and $v't(x)=cv(x)=0$, so the second centre condition applies to $t(x)$.

`composite_discrepancy` expands the displacement of $t't$ as
$({}^\sigma t'-t'){}^\sigma t+t'({}^\sigma t-t)$. The two displacement
formulas and the lift squares give $r''(f''Z''_\sigma+V''_\sigma v)$.

For `composite_second` expand
${}^\sigma V''_\tau+V''_\sigma-V''_{\sigma\tau}$.
Applying `actB` to $b'$ produces the mixed term
$f''Z'_\sigma r'{}^\sigma V_\tau$ and the term
$V'_\sigma v'r'{}^\sigma V_\tau$. The latter combines with
$V'_\sigma{}^\sigma c$ to give $V'_\sigma{}^{\sigma\tau}c$ by `actC`.
The two original second identities and $b'f'=f''a'$ now give exactly
$f''W''_{\sigma,\tau}$.

## Evaluation on representatives

`wide_conjugate` uses `GeometricEvaluation.Represents.conj` and `wide_eq`
to carry each conjugation formula to geometric adelic points. For `twistT_wide`
we also use `Lift.wide_cover` from [EndoscopicDisplacement](EndoscopicDisplacement.md)
to replace $t r$ by $r'b$ there. The three lift maps on classes compose by
functoriality of `atWide`. Substitution into the three remaining evaluations
of `Lift.Induces` gives the homotopies of
[Transport.comp](TransportCalculus.md). The lemma `Induces.composeW` handles
the second homotopy separately. On an input translated by $\sigma\tau$,
`twistV_wide` evaluates the middle summand of $W''$ as
$Z'_\sigma r'\sigma(V_\tau(\tau x))$. Its class is the mixed term
$\psi.U_\sigma(\varphi.V_\tau([x]))$.
