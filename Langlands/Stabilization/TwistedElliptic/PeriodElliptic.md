# Galois-fixed forms at an elliptic marking

For an endoscopic torus write $M$ for the geometric cocharacters of its
maximal torus and $v$ for the map on cocharacters to the quotient torus.
Let $\theta$ act on $M$. For $\theta^n=1$ put
$N_n=1+\theta+\cdots+\theta^{n-1}$, implemented by `twistSum`.

`EndoscopicTorus.twistSum_descends` starts with an integral functional
$\phi$ on $M$ whose class modulo integral pullbacks along $v$ is Galois
fixed. It gives a rational character of the maximal torus fixed under the
twist, with functional $\phi\circ N_n$.

The twist commutes with Galois, and $v N_n=0$ because composing with the
inclusion of the image torus gives $(1-\theta)N_n=0$. The Galois
differences of $\phi$ are pullbacks along $v$, so $\phi\circ N_n$ is
Galois invariant. `descends_form` applies the perfect geometric lattice
pairing and `galoisInvariantLattices`. Injectivity of base change and the
identity $N_n\theta=N_n$ give twist invariance of the rational character.

For a matrix pairing at an elliptic endoscopy, assume a twisted inner
form with connected reductive ambient group and `MarkedCharacters.Extends`
for the marked maximal torus in the quasi-split group.
`MatrixPairing.twistSum_ambient` applies `ambient_annihilator` to the
descended character, using ellipticity and the root orbit properties.
The extension hypothesis and `innerEquiv` then give an ambient rational
character whose split form equals $\phi\circ N_n$.

Consequently `mem_characterForms_iff_fixed` reduces the two tests of
`PeriodIntegral` to Galois fixedness of the period class. Indeed, take
a positive twist period from `matrixTwist.twist_finite`. On an element
$x$ killed by both $v$ and `splitProj`, the split form is zero and
$N_n x=n x$. Hence $n\phi(x)=0$ in the integers, which gives the second
test. The reverse implication follows from the definition of the forms.

`EndoscopicTorus.fixedIntegralForms` is the inverse image of the Galois-fixed
periods under the integral class map. It depends only on the marked torus.
`characterForms_eq_fixedIntegralForms` expresses the criterion as an equality
of subgroups, so the character forms are independent of the matrix pairing
under the stated hypotheses.
