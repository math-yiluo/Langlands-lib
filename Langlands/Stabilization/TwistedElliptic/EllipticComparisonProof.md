# Elliptic comparison of the degree-one cokernel orders

`ellipticComparison` proves `EllipticComparisonStatement` from
`EllipticIndexInputs`. The source is J.-P. Labesse, *Stable twisted trace
formula: elliptic terms* (2004), Lemma IV.1.3. In the formulation here the
conclusion is existential. For the two elliptic points $p,q$, there are
resolutions $R,S$ of the respective stable centralizer inclusions with
$R.d=S.d$. The hypotheses giving nonempty types of resolutions are unused,
since `ellipticResolution` constructs the particular resolutions required.

## Choosing and comparing the tori

Apply `ellipticResolution` to each point. The chosen maximal tori in the
simply connected derived covers of the stable centralizers are
anisotropic. Each resolution has a geometric Borel
pair preserved by the corresponding twisted automorphism, its toral
centralizer is the fixed subgroup on the ambient torus, and the required
anisotropy holds for subtori of the covering torus mapping into this
centralizer. These last three properties give `HasFixedData`.

`preservedTorusConjugacy` conjugates the ambient tori over the algebraic
closure and identifies the restrictions of the two automorphisms. The
proof concludes by applying `resolutionConjugacy` to these
data.

## Why geometric conjugacy suffices

The reduction uses two complexes of adelic classes for each resolution.
The first is the ambient pair $T_{sc}\to T$. The second is obtained by
dividing both terms by the full fixed subgroups of the actions on the
respective tori. The subgroup on the simply connected side is a torus by
the simple-coroot computation in `FixedCoverTorus`, and is anisotropic by
the choice of resolution. `MovingPair.ker_projection` identifies the image
used in the definition of $d$ with the kernel on total cohomology of this
projection. It uses degree-two vanishing for the two anisotropic tori.

Conjugation of the ambient tori lifts to the covering tori. Its Galois
defect admits a commutator lift, giving the correction in
`GeometricPairTransport`. The maps and their corrections descend to the
projected pairs by `FixedDiagram.compare`. The two resulting equivalences
on cohomology commute with the projections. They identify the kernels and
therefore the quotients whose `Nat.card` defines $d$. No comparison of
arbitrary choices of resolutions is needed.
