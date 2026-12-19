# Selected class traces on canonical automorphic L²

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1203–1206, distinguish the genuine discrete part from the distribution which also includes terms from proper Levi subgroups. This module implements the contribution of the former in the Library's canonical quotient realization. The formulas are derived by specializing `SelectedTrace` to this realization.

Let \(F\) be a number field and \(G\) a connected reductive affine group scheme locally of finite type over \(F\), in the universes of `canonicalIntegratedAction`. Write \(R\) for `canonicalL2RightAction` on `Lp ℂ 2 (canonicalMeasure F G)`. Let \(S\) be a set of isotypic parts in this representation and \(D\) their closed span. All classes in \(S\) are kept, with no cuspidality condition. For an integrable test \(f\), a subgroup \(K\) of the adelic group, and a linear isometric equivalence \(U\) of this Hilbert space, `term` is
\[
 \sum_{E\in S,\ U E=E} \operatorname{tr}\bigl(P_{E^K}R(f)U|_{E^K}\bigr).
\]
Here \(P\) denotes orthogonal projection. The formula uses Lean's `tsum`. `hasSum_fixed` supplies its convergence under the hypotheses below.

## Evaluation

Orbit continuity supplies strong measurability almost everywhere. `action_eq` identifies the integrated operator with the canonical one by evaluation on vectors. Suppose the test is left \(K\)-invariant and satisfies `HasTranslateEstimate` on \(D\) for adelic Haar measure. `trace_eq` gives trace class on \(D\) and equality with the trace on \(D^K\). On each class with \(UE=E\), `maps_fixed` proves that \(R(f)U\) maps \(E\) into \(E^K\), making the displayed operator a restriction.

Assume `DiscreteTwistedTraceStatement` and \(R(\theta g)U=\omega(g)UR(g)\). Then `hasSum_fixed` and `term_eq` identify the sum with the trace of the full compression to \(D\). `separation` applies this to a family with an expansion as `term` plus a remainder. This leaves the proper Levi terms and the derivation of that expansion separate. Scalars attached to the test must already be included in \(f\) for this formula.

For `ordinary`, the equivalence is the identity, so every class is fixed. The proof removes the redundant fixed-class condition by reindexing. For `pullback`, an adelic automorphism preserving the specified subgroups and quotient measure gives `canonicalTwistIsometry`. Its intertwining identity proves covariance with \(\omega=1\). The resulting equality uses `canonicalTwistedIntegratedAction` itself. Other twisting characters are allowed in `term_eq` with a corresponding covariant isometry.

## Outside places

`outside L V` has trivial coordinates at infinity and at the displayed finite places in \(V\), with all remaining coordinates in \(L_p\). Left multiplication by such an element preserves both the displayed factors and membership in every omitted subgroup. `leftInvariant` proves this directly for `restrictedAdelicTest`, and `term_eq_restricted` applies the trace comparison. The omitted factors are subgroup indicators, with no volume division. To use them as normalized local averaging operators one takes the corresponding local measures giving the subgroups mass one or corrects the scalar in the test. No Haar factorization, selection by particular characters, or global approximation estimate is asserted here.
