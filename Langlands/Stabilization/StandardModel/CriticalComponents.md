# Critical components in determinant coordinates

Arthur, *The Endoscopic Classification of Representations*, §1.4, p. 35,
(1.4.8), describes the multiplicity spaces. In §5.2, pp. 263–265,
ellipticity in the critical orthogonal case amounts to a reflection on
each doubled block. Mok, *Endoscopic Classification of Representations
of Quasi-Split Unitary Groups*, arXiv v5, §3.4, p. 74, (3.4.14)–(3.4.16),
and §6.2, pp. 160–161, uses unitary labels and the same reflection
criterion. `CriticalComponentsStatement` connects these descriptions to
the central quotient of the matrix centralizer.

## Representatives

Let $D$ record multiplicities, dimensions, types and the special determinant
condition. The hypotheses include `d : Determinants D ψ` as in
`ComponentSigns`. `ReadsDeterminants d ρ` says that the additive map
$\rho$ from admissible determinant bits to the component group is onto,
that its kernel is the scalar line intersected with the admissible bits,
and that applying it to the determinant bits of $g$ gives the actual class
of $g$. This specifies its values even if the scalar vector itself fails
the determinant condition.

Under `MokSignsStatement`, a labeling `tag` of the active blocks with
parities `odd` satisfying `MokLabels` gives an isomorphism `loc` from
Mok's sign quotient to the parameter component group. `ReadsLabels` says
that `loc` sends the class of the signs of any raw vector to the value of
$\rho$ on that vector. These assertions apply without a rotation hypothesis,
including to the exceptional families.

## The regular case

For a barred matrix realization $B$, `ψ.ellipticSet B` is the set of
classes containing an elliptic element in the corresponding component of
$B$. This uses the finite-centre criterion on the connected centralizer
from `SigmaData`. Suppose the fixed centre is finite and `Rotations d`
is given. The latter specifies an injective continuous homomorphism
from a product of copies of $\mathbb C^\times$ onto the determinant
kernel before division by the fixed centre. There is one coordinate for
each block of multiplicity two. Conjugating by $g$ inverts a coordinate
exactly when the corresponding determinant bit of $g$ is one.

The statement uses `ComponentSignsStatement` and `TorusEllipticStatement`
as explicit inputs. For a raw vector $a$ and $q$ doubled blocks, it gives
$$
 \rho(a)\in\mathcal S_{\psi,\mathrm{ell}}
 \iff \forall i\text{ with }D.\mathrm{mult}(i)=2,\quad a_i=1.
$$
For any enumeration as in `SigmaEnumerations`, the endoscopic coefficient
`B.ePsi` evaluated on the transported class is $2^{-q}\sigma(1)$ there
and zero elsewhere. The $1$ denotes the trivial matrix subgroup. If
$q>0$, `B.sigmaPsi` is zero for every $\sigma$ satisfying `SigmaSupport`.
These computations precede the global component-group denominator.

When the doubled labels are exactly the first $q$ among $r$ labels,
the unitary comparison also realizes the geometric set as the image
of `ell1 q r` under `loc`. The labeling hypotheses specify the doubled
indices by their initial segment. The coefficient above always uses
the actual number of doubled blocks.
