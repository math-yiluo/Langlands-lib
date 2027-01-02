# Semistandard induction on the two-place central Schwartz space

`SemistandardPairedStatement` gives the packet character calculation for the
pair $(\tau,\tau^\vee)$ in Arthur, *A stable trace formula III*, §6,
pp. 74–76. It combines `SemistandardCharactersStatement` with
`PairedCharactersStatement` and strengthens the determination of distributions
in `CentralSchwartz.ProductStatement` to allow tests specified by compact lifts.
The two-place evaluation uses the order of factors in §6. The input to
`weightedSum` uses the dual-first convention of Arthur, *On elliptic tempered
characters*, §4, (4.3).

Take a connected reductive group over a nonarchimedean local field, a maximal
split torus and a generic cocharacter. Fix a compact open subgroup satisfying
the minimal Iwasawa and special vertex conditions. Use normalized induction
from a semistandard Levi of an irreducible admissible representation square
integrable modulo a central subgroup for the given quotient Haar measure.
The statement takes an invariant positive form on the induction, a finite
intertwining basis $R$ on its completion, and a packet $q$ for that basis.
For an application providing such data from the inducing stabilizer see
`WeylCharactersStatement`.

Every closed central subgroup $Z$ of the ambient group lies in the Levi.
Suppose the inducing representation acts on $Z$ by $\zeta$. Take the rational
$\Xi$ at the chosen compact and the infimum over $Z$ of the rational height
of a closed matrix embedding. Use product $\Xi$, sum of heights and
$\zeta\times\zeta^{-1}$ on the pair of groups. Use Haar measures on the
ambient group and $Z$, the latter regular and right invariant, with a
compatible measure on the left quotient. The conclusion
`Packet.HasCanonicalPairs` includes `Packet.HasPairedCharacters`, in
particular its iterated Schwartz traces and the factorization on all tensors
$f\otimes\overline g$.

For compactly supported continuous $F,H$ let $f,g$ be their central
projections whenever these lie in the single-place Schwartz space. Write
$I$ for the integrated induced action and $q_a$ for a packet constituent.
The following prescriptions uniquely determine continuous linear functionals
on the **whole** product central Schwartz space.

* $T_{a,b}(f\otimes\overline g)=\operatorname{tr} q_a(F)\,
  \overline{\operatorname{tr}q_b(H)}$.
* The virtual evaluation for the diagonal element indexed by $r$, pulled
  back along projection to the quotient by the common kernel of the
  $T_{a,b}$, takes the value
  $\operatorname{tr}(R(r)I(F))\,\overline{\operatorname{tr}(R(r)I(H))}$.

`OnLiftedTensors` expresses such a prescription. In any ambient family of
continuous linear forms satisfying the first prescription on the indicated
packet coordinates, diagonal evaluation on projected tests agrees with the
packet calculation. `DiagonalEvaluation` also applies to arbitrary elements
of that invariant quotient given their coordinates. The statement concerns
character evaluation. It does not identify the coordinates of a weighted
transform or assert continuation of intertwining families.
