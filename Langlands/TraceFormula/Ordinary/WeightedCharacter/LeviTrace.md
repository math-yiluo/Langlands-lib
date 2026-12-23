# Normalized traces in the Levi expansion

`LeviTraceStatement` gives a finite-level criterion for identifying the
terms \(J_L^r(\pi^L,f)\) in Arthur, *Canonical normalization of weighted
characters and a transfer conjecture* (1998), §2, Lemma 2.1, (2.6).
It combines the scalar expansion of `LeviProduct` with descent of
families as in Arthur, *An introduction to the trace formula* (2005),
§17, pp. 99–101, Lemma 17.5. The criterion concerns unitary models
at a fixed base point. Application to a group requires verifying the
identities for induction in stages and the analytic hypotheses below.

Use the root and Euclidean measure conventions of `GMFamilies`. Write
\(a=\mathfrak a_M\) and denote another Levi space \(\mathfrak a_L\)
by \(L\subseteq a\). Let \(x\in a^*\) be a real coordinate on the
unitary axis. Let \(N_S\) be unitary maps with `RankOneTransitions`
and let the bounded test operator \(I\) have range in a finite
dimensional space \(V\). For \(z\in V\) suppose
\(\Lambda\mapsto N_S(x+\Lambda)z\) is real analytic at zero in every
chamber. Put
\[
 T_S(\Lambda)=\operatorname{tr}
   (N_S(x)^{-1}N_S(x+\Lambda)I).
\]

For the model on \(L\), write \(M_Q(\lambda)\) for its unitary maps
and \(B_L\) for its test operator. `IsLeviStage` requires unitary source
identifications \(e_\lambda\) such that \(B_L e_0=e_0 I\) and
\(e_\lambda^{-1}e_0\) preserves \(V\) and tends to the identity there
pointwise as \(\lambda\to0\). For every \(Q\) on \(L\) and chamber
\(S\) on \(a\) extending \(Q\) in the positive-root convention
\(Q\subseteq S\), there must be a fixed unitary target identification
\(t_{Q,S}\) satisfying
\[
 t_{Q,S}N_S(x+\widetilde\lambda)=M_Q(\lambda)e_\lambda .
\]
Here \(\widetilde\lambda\) is `extendParam L a` applied to \(\lambda\).
All parameters on \(L\) are displacements from the chosen base point.

Then \(B_L\) is trace class and the weighted limit of
\(\operatorname{tr}(M_Q(0)^{-1}M_Q(\lambda)B_L)\) equals the weight
of `inducedFamily R L a` applied to \(T\). Denote this normalized
trace by \(J_L\). For each generic offset \(\xi\in a\cap L^\perp\)
the theorem gives the descent formula
\[
 J_L=\sum_b d_M^G(L,b)\,T_M^{Q_b}(0),
\]
where \(b\) runs over the Levi spaces in `leviSpaces R a`, the
coefficient is `dDescent L (centralSpace R) a b`, and the relative
weight is `faceWeight` for `descentSection` at \(\xi\).
With the opposite pairs on \(A\subseteq R\) of `LeviProduct`, the
canonical weight at \(x\) is
\[
 \sum_L \operatorname{leviCoefficient}
        (R,a,L,A,\operatorname{quotientShift}(a,r,s,x))\,J_L.
\]
This uses the regularized half shifts, including at singular base
points. The criterion itself only uses the quotient formula for the
canonical weight.
