# Central lifts with trivial real localizations

Let $q:G\to C$ be a cocenter over a number field $F$. For a cocycle $\xi$
of $C$ on the algebraic closure cover, `RealCentralLift` consists of a
central morphism $j:Z\to G$ and a cocycle of $Z$ which maps to the class of
$\xi$ under $q\circ j$ and is trivial at every real place as a cocycle of
$Z$. This last condition persists after mapping $Z$ to any other group.
The definition only requires that the image of $j$ be central.

`nonempty_realCentralLift` proves existence when $G$ is quasi-split with
simply connected derived group and $\xi$ is everywhere locally trivial.
Choose the two maps from a single maximal torus $T$ supplied by
`nonempty_borelQuotients`. Since $T\to C$ is a z-extension,
`bijective_hasse_zExtension` gives an everywhere locally trivial lift to
$T$. Its image under the other map $p:T\to P$ is globally trivial by
Hilbert 90 for the induced torus $P$.

The key step `exists_real_kernel_lift` works for a surjective locally
finitely presented homomorphism of tori and any torus cocycle trivial at
the real places and globally trivial in the quotient. The argument adapts
the compatible trivializations in
`Langlands.GroupScheme.Rational.DerivedQuotientHasseKernel`.
`realQuotientPointApproximation` supplies one rational quotient point in
the required translates of all the real images. The resulting global and
real trivializations agree in the quotient. Lift the global trivializing
cochain over $\bar F$ and twist the cocycle into $\ker p$. Compatibility
is exactly the hypothesis of `isTrivial_kernelTwist_baseChange` at each
real place. The kernel cocycle maps to a twist of the original one.

Finally $\ker p\to T\to G$ is central by the kernel formula for the
second quotient. Composing cohomologies gives the required projection to
$C$. No condition at finite places is asserted for the kernel cocycle.
