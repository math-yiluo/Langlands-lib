# Rationalizing the transported torus inside a fixed subgroup

`fixedWeylCorrection` proves `FixedWeylCorrectionStatement` under its
premise `FixedWeylStatement`. Write \(A\) for `S.incl.range` and
\(n_\sigma=y^{-1}\sigma(y)\). By `carries_of_normalizer_class` the action
of each \(n_\sigma\) on the conorm quotient belongs to `S.weyl`.
The premise supplies a quasi-split subgroup \(j:H\to G\) fixed by the twist,
a maximal torus \(t:T\to H\) with geometric image \(j^{-1}(A)\), and points
\(v_\sigma\in H(\bar F)\) realizing the same actions.

By `carries_refl_iff`, applied with the orbit properties from
`endoscopicRoots`, both \(j(v_\sigma)^{-1}n_\sigma\) and
\(n_\sigma j(v_\sigma)^{-1}\) belong to \(A\). Commutativity shows that
the conjugations by \(n_\sigma\) and \(j(v_\sigma)\) agree on \(A\).
In particular, \(v_\sigma\) normalizes the image of \(t\) and
\[
 \sigma(yj(t(a))y^{-1})
   = yj(v_\sigma t(\sigma a)v_\sigma^{-1})y^{-1}.
\]

`descend` converts stability of this image on geometric points to equality
on the descent overlap, using smoothness of the torus and reducedness over
the algebraic closure. Descent gives an \(F\)-torus \(U\) and an isomorphism
\(e:U_{\bar F}\to T_{\bar F}\) such that \(s\mapsto yj(t(e(s)))y^{-1}\)
is defined over \(F\).

In `rationalize` the composite \(f=t_{\bar F}\circ e\) is maximal by base
change and transport. Comparing the two Galois formulas and cancelling
the closed inclusion gives \(f(\sigma s)=v_\sigma\sigma(f(s))v_\sigma^{-1}\).
Thus `geometricTorusTransfer` gives a single \(h\in H(\bar F)\) with
\(v_\sigma\sigma(h)^{-1}h\in t(T(\bar F))\) for all \(\sigma\).
Taking \(x=j(h)\) gives a twist-fixed point. Multiplication of the last
inclusion after applying \(j\) by \(n_\sigma j(v_\sigma)^{-1}\) on the
left proves the required membership in \(A\).
