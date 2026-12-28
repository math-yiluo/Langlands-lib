# Evaluating the conjugate maps on adelic classes

Suppose the corrected alignment from \(R\) to \(S\) induces a transport
\(\varphi\) on the complexes of adelic classes. In the notation of
`CorrectionConjugates`, the three conjugation formulas on classes used
to compose transports are
\[
 [t_\sigma(r(\sigma y))]=[r'(\sigma b(y))],\qquad
 [c_\sigma(\sigma z)]=[\sigma c(z)],\qquad
 [V_{\sigma,\tau}(\sigma\tau z)]=[\sigma V_\tau(\tau z)].
\]
Here \(y,z\) are geometric adelic points of the covering and quotient
tori respectively. Brackets denote passage to classes modulo diagonal
geometric points.

`Alignment.cover_wide` first proves the square \(tr=r'b\) on geometric
adelic points. Its geometric point version is part of the alignment.
Those points determine the morphisms over the algebraic closure since
the source is a smooth torus and the target is affine.

For `Induces.twistT_proj` apply the class map of \(r'\) to
`φ.actB`, substitute the prescribed evaluations of the transport and
use the square. `Induces.twistC_proj` and `Induces.twistV_proj` follow
by the same substitutions in `φ.actC` and `φ.actV`. Only equalities
of classes are needed here. `atWide_proj_congr` shows they are
preserved by every subsequent geometric morphism between the tori,
since `atWide_diagonal_mem` takes diagonal points to diagonal points.
