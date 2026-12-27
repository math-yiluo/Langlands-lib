# Split and moving classes

For a homomorphism \(v:M\to N\) of abelian groups in `Type`,
`PeriodSpace.onKernel` restricts logarithms to \(\ker v\). It is
well defined on classes because the periods divided out in `Space v`
are pulled back from \(N\). If \(N\) is free, `mem_move_iff` identifies
the kernel of this restriction with the image of `move v`.
In one direction, take a logarithm on \(N\) and pull it back. For the
other, `log_factor` descends a logarithm killing the kernel to
\(M/\ker v\) and extends it along the inclusion of this quotient
into \(N\) by Baer's criterion, using divisibility of \(\mathbb C\).

For a `MatrixPairing` over a number field, take \(v\) to be the
cocharacter map of the quotient torus in the resolution of the
admissible maximal torus. Write \(X\) for the free quotient of the
ambient centre coinvariants. For \(x\in X\) fixed by the twist,
`fixed_multiple` sums the iterates of a lift of \(x\) along
`splitProj` over a positive period \(n\) of the twist on cocharacters.
This gives a fixed lift of \(nx\). The identity \(i_*v=1-\theta\)
and injectivity of the image torus inclusion \(i_*\) place this
lift in \(\ker v\).

Consequently, if a split logarithm has moving class, it vanishes on
each such \(nx\), hence on \(x\). Applying `log_factor` on \(X\)
to the difference of the twist and the identity proves `exists_diff`.
The split logarithm is itself a twist difference.

For an `EllipticEndoscopy` with a norm marking, a reductive ambient
model and a diagonal Cartan of the endoscopic dual, `NormMark.split_image`
now identifies the intersection with the image of the central lifts
in the neutral fixed centre. A logarithm giving the twist difference
supplies such a lift by `atLog_mem_lifts` and `periodLifts_atLog`.
Conversely every neutral lift has a split logarithm by
`SplitExponential.neutral_iff`, so its class is split by the same
difference formula and moving by `mem_periodLifts_range`.
