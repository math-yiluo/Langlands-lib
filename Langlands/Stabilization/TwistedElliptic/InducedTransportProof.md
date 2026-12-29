# The transport on adelic classes of a corrected alignment

`TorusResolution.inducedTransport` proves `InducedTransportStatement` from
[InducedTransport](InducedTransport.md). Given torus resolutions \(R,S\),
an alignment \(A\) and a correction \(B\), `Alignment.Correction.transport`
constructs the transport in [CochainTransport](CochainTransport.md) for
their complexes of adelic class groups. It uses only the torus data and
correction identities. In particular the geometric map in the alignment
need not arise from a rational special prenorm.

Write the source complex as
\(S_{\rm sc}\xrightarrow{f}T_{\rm sc}\xrightarrow{g}V\), where
\(g=vr\) for the covering map \(r\) and the quotient map \(v\). Use primes
for the target. The three maps of the alignment on these terms are
\(a,b,c\). In additive notation put
\[
 U_\sigma=Z_\sigma r\sigma,\qquad
 P_\sigma=V_\sigma\sigma,\qquad
 Q_{\sigma,\tau}=W_{\sigma,\tau}\sigma\tau,
\]
where \(Z,V,W\) on the right are the geometric morphisms of \(B\).
The fields `U`, `V`, `W` of the transport will act by \(U,P,Q\).

## Geometric identities

The alignment gives \(bf=f'a\) and \(cg=g'b\), the latter by composing
the covering and quotient squares. The identities `actB` and `actC` in
[CorrectionPoints](CorrectionPoints.md) give
\[
 \sigma b=b\sigma+f'U_\sigma+P_\sigma g,\qquad
 \sigma c=c\sigma+g'P_\sigma.
\]
For `actA`, apply the first equation to \(f(x)\). As \(gf=0\), it gives
\(\sigma a=a\sigma+U_\sigma f\) after applying \(f'\).

For `actW` the required identity is
\[
 \sigma Q_{\tau,\upsilon}=Q_{\sigma\tau,\upsilon}
        +Q_{\sigma,\tau}\upsilon-Q_{\sigma,\tau\upsilon}.
\]
After applying \(f'\), replace each \(f'Q_{s,t}\) by
\(sP_t+P_s t-P_{st}\) using `Correction.second`. Both sides then reduce
to \(\sigma\tau P_\upsilon+\sigma P_\tau\upsilon-\sigma P_{\tau\upsilon}\).

Both calculations lift from equality after \(f'\) by the same argument.
By `pow_eq_one_of_rf_eq_one` in [CorrectionSecond](CorrectionSecond.md),
a positive integer \(n\) kills the kernel of \(r'f'\), hence also that of
\(f'\). Write the input as \(ny\) by `geom_divisible`. The difference
at \(y\) belongs to that kernel, so the difference at the original
input vanishes. This avoids assuming injectivity on geometric points.

## From geometric identities to classes

`stable_wide` and `differential_wide` identify the two composites in
each square as morphisms over the algebraic closure by
`hom_ext_geom_torus`, then evaluate on geometric adeles.
For the Galois identities `action_atWide_of_geom` from
[ToralCorrectionProof](ToralCorrectionProof.md) allows one to check a
proposed conjugate on geometric points. For \(a,b\) the proposed
conjugates are \(a+Z_\sigma rf\) and \(b+f'Z_\sigma r+V_\sigma g\).
For \(c,V_\tau\) they are `twistC` and `twistV` from
[CorrectionConjugates](CorrectionConjugates.md). To conjugate \(W_{\tau,\upsilon}\),
write an arbitrary geometric point as \((\tau\upsilon)z\) and apply
`actW` to \(z\). This gives the conjugate
\(W_{\sigma\tau,\upsilon}+W_{\sigma,\tau}-W_{\sigma,\tau\upsilon}\).
Finally `actU_wide` restricts `secondZ_wide` along \(r\),
using that \(r\) commutes with Galois.

`atClasses` descends each geometric homomorphism through the quotient
by diagonal geometric points using `atWide_diagonal_mem`. Composing with
`classAction` and, for \(U\), `classMap` of \(r\) gives the three
correction maps. For each representative its Galois orbit map is locally
constant by `AdelicCoefficient.isLocallyConstant_points`. Pair it with
the locally constant family of morphisms and evaluate. For \(W\) one
first pulls the orbit map back along continuous multiplication in the
Galois group. Projecting the two squares and six Galois identities to
classes proves the transport laws. The six evaluations in
`Alignment.Induces` then hold by definition.
