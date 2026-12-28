# Variation of special transporter classes

`specialObstructionStatement_of_inputs` proves the implication
`SpecialObstructionReductionStatement`. Its conclusion is exactly
`SpecialObstructionStatement` from `SpecialObstruction`. All statements
are over number fields. The stable model is a descent of the stable
centralizer of the geometric special point $q$. No rational base point is
required.

Write $j$ for the map on degree-zero hypercohomology from adelic to
adelic-class coefficients in the relative complex
$[S_{\rm sc}\to T_{\rm sc}\to V]$. Write $i$ for `R.fromAmbient.onH0`,
the map from ambient adelic cohomology to relative adelic cohomology.
Thus `R.ambientToClasses` is $ji$. The two images enter different parts
of the result.

## Inputs

The proof uses `ThreeToriKernelFinitenessStatement` for separation,
`SpecialCentreStatement` for the position of the stable group in $J$,
`SpecialSpaceStatement` for descent to the quotient and
`TransporterClassStatement` for the equations and their independence of
choices. Three further propositions isolate the following mathematical
steps. These are internal formulations motivated by J.-P. Labesse,
*Stable twisted trace formula: elliptic terms* (2004), IV.1–2 and the
proof of V.3.1. The module states these inputs and proves the reduction
without proving the inputs.

* `TransporterDifferentialStatement` concerns the two defect equations of
  `ObstructionClass` before quotienting by geometric points. For a
  factorization $A$, `A.Computes z` says that the first two components of
  $z$ solve its stable and ambient equations and the last is the image of
  its toral point under the quotient to $V$. For any two factorizations
  with identical geometric `U,z,b`, the statement asks that solutions
  have the same differential in `ThreeToriKernel`. This is the cochain
  comparison suggested by the common twisting defect and central factors
  of the crossed-set construction in IV.2, pp. 513–514. The discrepancy
  need not give an adelic cycle before taking a ratio.
* `RelativeClassApproximationStatement` asks that every relative adelic
  class $t$ admit a decomposition
  $$t=[c][e]i(u).$$
  Here $c$ is a cycle trivial at infinity, $e$ is an adelic cycle with
  termwise trivial projection to adelic classes, and $u$ is ambient.
  `R.TrivialAtInfinity` means that every cochain value in all three terms
  becomes the identity over $\bar F\otimes_F F_v$ at each infinite place.
  This formulates the approximation step of IV.1.1–2, pp. 510–511, at
  the level of the abelian complexes. The global correction is intended
  to match the infinite components in the quotient by the ambient image.
  After removing an ambient correction, an infinite boundary can be
  absorbed in the choice of representative. This explains the roles of
  $e$, $u$ and the choice of $c$.
* `FiniteTransporterRealizationStatement` is a cochain form of the
  finite-place realization used on p. 527. Given a transporter $x$, a
  solution $z$ for one of its factorizations and a cycle $c$ trivial at
  infinity, it asks for an admissible $y$ agreeing with $x$ over all
  $\bar F\otimes_F F_v$ at infinity. Some factorization of $y$ must have
  solution $zc'$ with $[c']=[c]$ in relative adelic cohomology. The local
  motivation is IV.1.4, p. 512, applied after twisting at the given
  transporter. The stated premise includes compatibility with the
  concrete defect equations and assembly over the finite adeles. Those
  requirements go beyond the wording of the local lemma.

## Proof of the implication

`ThreeToriKernel` identifies the cokernel of $j$ with `R.tori.KerOne` and
proves `separation_iff_finite_kerOne`. The first premise applied to this
complex therefore gives all of `R.Separation`.

For variation take the descent clause of `SpecialSpaceStatement`.
`exists_computes` takes a solution from a represented class supplied by
`TransporterClassStatement`. Conversely `lift_of_computes` starts with
any solution on a representative of a coset. Descent supplies the
transporter at the assigned endpoint. The transporter class statement
gives local constancy and the projected cycle condition, hence a lift.
Independence of factorization identifies its projected class with the
assigned class of that coset.

Given two cosets, descent gives witnesses for the selected images.
Use `SpecialFactorization` to align the geometric cochains and apply
`TransporterDifferentialStatement`. The lifts have identical differential,
so `ThreeTori.div_mem_range_of_differential_eq` places the ratio of
their projected classes in the image of $j$. This is `class_ratio_mem`.

For the second clause, `realize_finite_cycle` passes from a solution on
$x$ to one on $y$ by the finite realization premise. Descent turns $y$
into a coset $b$ and gives its transporter equation at the chosen endpoint.
`SpecialInfiniteEndpoint` gives equality of the original endpoints at
all infinite places. Projection of the equation $z'=zc'$ and passage to
classes now give $[b]=[a]j([c])$ for the original coset $a$.
Finally decompose $t$ by relative approximation. Since $j([e])=1$,
$$\frac{[b]}{[a]j(t)}=ji(u^{-1}).$$
Thus the residual ratio belongs to the required ambient image. No
nonemptiness hypothesis on the whole space is used.
