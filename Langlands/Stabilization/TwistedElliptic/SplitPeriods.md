# Logarithms of the central overlap

Write \(U\) for the Galois fixed dual centre `fixedG L`, \(H\) for
the endoscopic dual group and \(O=U^\circ\cap Z(H)\) for `overlap D`.
`SplitPeriods.exp_overlap_component` gives
\[
 O^\circ = p(\ker d)
\]
in logarithm coordinates \(p:V\to U^\circ\) with linear difference
\(d\). This is the identity component calculation used in the last
part of Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §6.4,
p. 101. It is derived here in the matrix model by a local argument.

## Coordinates

Let \(\sigma\) act on the additive group \(X\) and let \(r:X_\sigma\to Y\)
be a character map. Given [TorusPeriods](PeriodBoundary.md) for \(r\),
`SplitPeriods` specifies a real normed space \(V\), a homomorphism
\(q:V\to E\) with image the split subgroup and \(p=\exp\circ q\)
continuous and open onto \(U^\circ\). The period subgroup of \(p\) is
the image of an injection \(j:X\to V\) and admits a neighbourhood of
zero meeting it only at zero. In the notation of `TorusPeriods` the
remaining hypotheses are
\[
 q(j(x))=i(r([x])),\qquad d(j(x))=j(\sigma x-x),\qquad
 \ell(p(v))=q(d(v))
\]
where \(d\) is continuous real linear and the last equality applies to
central lifts representing \(p(v)\). This is a conditional computation
and does not construct the coordinates from a root datum.

## Proof

Under `GlobalData`, `IsReductiveModel` and `HasDiagonalCartan` for
\(H\), every element of \(U^\circ\) is a central lift. It already
commutes with \(H\), so membership in \(O\) reduces to membership in
\(H\). By the kernel condition on \(\ell\) this means \(q(d(v))=0\).
In particular \(d(v)\) is a period of \(p\). On the inverse image
under \(d\) of the given neighbourhood this forces \(d(v)=0\).

The general lemma `exp_kernel_component` uses precisely this local
implication and the global inclusion \(p(\ker d)\subseteq O\).
The latter subgroup is open in \(O\) since \(p\) is open onto the
ambient subgroup. It is therefore also closed in \(O\) and contains
the identity component. Continuity on the real linear kernel gives
the reverse inclusion by connectedness.
