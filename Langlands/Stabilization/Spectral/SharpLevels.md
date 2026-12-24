# Changing the displayed places in the sharp decomposition

`SharpLevelsStatement` gives the support lemma and the proposition of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, volume II,
X.6.3, pp. 1223–1225, for a linear trace on invariant tests. It treats
decomposable tests, as in the definition of the projection on p. 1223.

In `Sharp.TensorSystem`, a multilinear map takes the local invariant
classes at the displayed places to an adelic test space. Conjugation at
one displayed place acts on its factor, and the outside compact fixes
the tensor. Enlarging the displayed set and inserting the usual units
leaves the test unchanged. For places outside the prescribed ramification
set, the unit is a characteristic class as in `Sharp.LocalAction.IsUnit`.
Its compact is preserved by the sharp compact, or the transfer satisfies
the two unit conditions of `Sharp.LocalTransfer.UnitTransfer`. The local
transfer data, these tensor identities and the hypotheses of
`Sharp.TraceAction` are inputs.

`project` applies the normalized local averages with the given local
characters. `globalProject` uses the same averages with the components
of one global character, including at any new places. Write \(L_V(f)\)
for `value`, the trace on the tensor at \(V\). If
\(V_{\rm ram}\subseteq V\subseteq U\) and \(U\) satisfies X.6.3(1),
then \(\mathcal C(V)\) is finite and \(L_V(f^\xi)=0\) unless the tuple
\(\xi\) extends to some \(\chi\in\mathcal C(V)\).

If \(V\) itself satisfies (1), the statement further gives
\[
 L_V(f)=\sum_{\chi\in\mathcal C(V)}L_V(f^{\chi(V)}),\qquad
 L_V(f^{\chi(V)})=
 L_U\!\left((f\otimes 1_{U\setminus V})^{\chi(U)}\right).
\]
The sum is written as `tsum` over a finite type. The second formula allows
several new places at once, including the single place of the proposition.
The specialization to a spectral model of the discrete distribution
requires identifying its trace with this linear functional.
