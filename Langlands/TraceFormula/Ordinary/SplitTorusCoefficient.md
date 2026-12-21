# Rational support and coefficients on a local product of the split torus

Write \(V\) for the union of the infinite places of a number field \(F\)
and a finite set \(S\) of finite places. Let \(D\) be the norm-one idèles,
\(\Lambda\) the principal idèles, and \(Q=D/\Lambda\). Use the slice
\(Y=\texttt{Slice F S}\) and extension \(E=\texttt{unramifiedExtension F S}\)
of `Langlands.TraceFormula.Ordinary.SplitTorusLocal`. Write \(j\) for
localization of \(\mathcal O_{F,S}^{\times}\) in \(Y\).

The convention is evaluation at a point as orbital distribution, with
the trivial auxiliary central group. For a Haar measure \(\mu\) on \(Q\),
`geometricCoefficient μ` on \(Y\) is
\[
              a(y)=\mu(Q)\,\mathbf 1_{j(\mathcal O_{F,S}^{\times})}(y).
\]
For **any** compact \(C\subseteq Y\) and compact continuous test \(f\)
whose nonzero set lies in \(C\), `integral_extension` gives
\[
  \int_Q K_{Ef}(x,x)\,d\mu(x)
   = \sum_{y\in C\cap j(\mathcal O_{F,S}^{\times})} a(y) f(y).
\]
The index set is finite and depends only on \(C\).

This is a direct calculation of the geometric expansion for the split
one-dimensional torus with the outside unit test. The conventions come
from J. Arthur, *A stable trace formula I. General expansions*, §1,
pp. 13–15, and §2, (2.5)–(2.9). Here conjugacy classes are points and
the only Levi is the torus itself. No correction for proper Levis or
ambient Weyl group occurs. The proof starts from the actual diagonal
kernel and does not assume a general trace identity.

## Calculation

The product formula embeds each \(S\)-unit as a principal norm-one
idèle (`principal`). By `unitEmbedding_mem_sUnitIdeles_iff`, the image
consists exactly of the principal elements in the support subgroup of
the outside unit test (`mem_range_principal`). Restricting those idèles
gives `localize`. The infinite component already determines a field
element, so `localize_injective` rules out multiplicities. On these
principal elements `extension_principal` evaluates the extended test at
the corresponding point of \(Y\).

To prove `finite_rational_inter`, take the compact inverse image of \(C\)
in the norm-one idèles with outside units. Map this compact set to the
adèles and intersect with the closed discrete principal adèles. Every
contributing \(S\)-unit maps injectively into this finite intersection.
Its image under localization gives the required finiteness.

`diagonal_extension` restricts the sum over principal idèles to the
\(S\)-units by the support calculation. Integrating the constant diagonal
multiplies by the quotient volume. Reindexing along `localize` and
removing the zero terms outside the finite set proves the displayed sum.
As in `SplitTorus`, the equality with Lean's total integral and the real
volume is stated for an arbitrary measure. For Haar measure,
`diagonal_integrable` gives integrability and `volume_pos` makes the
support of the coefficient exactly the localized units
(`support_geometricCoefficient`).

`orbitalTerm_principal` computes each summand separately.
`fibreCoefficient_principal` expresses it in any chosen basis of a
distribution subspace containing the evaluation on the extended tests.
Each coordinate is \(a(j(u))\) times the corresponding coordinate of
the evaluation itself.
