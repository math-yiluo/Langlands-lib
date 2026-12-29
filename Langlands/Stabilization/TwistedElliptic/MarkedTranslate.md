# Translating a marked matrix datum by a total cocycle

Fix a matrix pairing $P$ for the datum $U$ and an
[ambient marking](MarkedAmbient.md). Write $j$ for the full dual torus
embedding and $D$ for the marked torus, the image of the dual norm.
Let $(d,u)$ be a [full lift](FullLift.md) of a continuous total cocycle.
For every Weil element $w$, `normalLift` chooses a matrix $g_w$ above $w$
in $U$ implementing the Galois action on $D$. By
[`full_action`](MarkedWeil.md) it acts by Galois on the full dual torus.

The translated matrices and cocycle are
$$
 s'=j(d)s_U,\qquad g'_w=j(u_w)g_w,\qquad
 a'(w)=j(\operatorname{factor}(w))a_U(w).
$$
`translatedS_mem` and `translatedWeil_mem` place them in the twisted
coset and the ambient extension respectively. `translatedS_semisimple`
uses [semisimplicity under torus translation](TorusTranslate.md).
`translatedCocycle_crossed` proves continuity and the cocycle equation
using [the central factor](MatrixFactor.md). Applying $j$ to the
commutator of the full lift and using the conjugation relation in $U$
gives $s'g'_w=a'(w)g'_w s'$ in `translated_intertwines`.

## The defect of multiplicativity

The two lifts $g_wg_v$ and $g_{wv}$ induce the same action on the full
torus. Their ratio belongs to $D$ by the ratio argument of
[MarkedWeil](MarkedWeil.md). This ratio commutes with the full torus, so
$$
 g'_wg'_v(g'_{wv})^{-1}=
 j(u_w\,{}^wu_v\,u_{wv}^{-1})\,g_wg_vg_{wv}^{-1}.
$$
The first factor belongs to $D$ by `FullLift.product`, proving
`translatedWeil_product`. The original marking commutes with both $s_U$
and $j(d)$. As a connected matrix torus it therefore lies inside the
identity component of the centralizer of $s'$ in the dual group, denoted
`translatedH`. This proves `mark_le_translatedH`.

The representatives are only chosen pointwise. A continuous homomorphic
section in their cosets modulo `translatedH` is a further splitting problem.
