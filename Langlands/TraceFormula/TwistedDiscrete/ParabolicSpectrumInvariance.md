# Right invariance of the parabolic spectrum

This module proves that right translation on the canonical quotient \([G]\)
maps the closed span of the wave packets of a standard inducing parabolic
into itself. Write \(\rho\) for `canonicalL2RightAction` and \(L^2_Y\) for
`parabolicSpectrum` of an inducing parabolic \(Y\), formed from its compact
hypothesis, its radical and Levi embeddings, its compatibility data and its
square-integrable representation data. The main result is
`parabolicSpectrum_rightAction_mem`: if \(Y\) contains a minimal parabolic
\(P_0\) whose adelic points give an Iwasawa decomposition with the maximal
compact of the induction data, then \(f\in L^2_Y\) implies
\(\rho(g)f\in L^2_Y\) for every adelic point \(g\).

The proof obtains the invariance from the Library's equivariance theorem
`Global.relativeSpectralEquivariance` for the relative spectral transform. It
is applied to the one-element family consisting of \(Y\), after the chart of
\(Y\) has been rescaled so that the transform's chart hypotheses hold.

## Rescaling the chart

`rescaledParabolic Y ha` is \(Y\) with its chart \(e\) replaced by
`smulChart`, the chart \(x\mapsto e(ax)\), and its weight \(\beta\) replaced
by `scaledWeight`, \(x\mapsto a^{-n}\beta(a^{-1}x)\), for a real \(a>0\).
`scaledWeight_spec` shows that the new weight still satisfies the weight
hypothesis. All other fields are those of \(Y\). Since `parabolicSpectrum`
does not involve the chart or the weight, the rescaled parabolic has the same
parabolic spectrum as \(Y\) by definition.

`exists_rescaledParabolic_chart` takes coordinates
\(e_r\colon\mathbb R^m\to(\mathfrak a_M^G)^*\) of the relative parameter
space. Let \(e_G\) be `ambientParameterChart`. Composing \(e_r\times e_G\)
with `relativeAmbientParameterEquiv` and \(e^{-1}\) gives a linear
equivalence \(\Theta\colon\mathbb R^m\times\mathbb R^{n_G}\to\mathbb R^n\).
`exists_measurePreserving_inv_smul` gives \(a>0\) for which
\(x\mapsto a^{-1}\Theta(x)\) preserves Lebesgue measure. By
`smulChart_symm_apply`, the inverse of the rescaled chart applied to
\(e_r(x_1)+e_G(x_2)\), with \(e_G(x_2)\) pulled back to the parabolic, is
\(a^{-1}\Theta(x)\). This is the measure-preservation condition of
`IsRelativeParameterChart` for the rescaled parabolic, \(e_r\) and \(e_G\).

## Relative spectral data for one parabolic

`nonempty_relativeSpectralData` constructs a term of
`RelativeSpectralData (fun _ : Unit => Z)` for an inducing parabolic \(Z\)
that contains the minimal parabolic and whose chart is adapted to \(e_r\) and
\(e_G\). The fields are filled as follows.

* `exists_isSplitCentreChart` gives the nonzero scale \(\kappa\) and the
  split-centre chart condition for \(e_G\).
* `exists_weylParameterEnumeration`, applied to \(Z\) and itself, enumerates
  the self Weyl set \(\Omega(P,P)\) by `Fin k`, with Weyl conjugations,
  injectivity and surjectivity. The identity conjugation
  (`isWeylConjugation_one`) lies in the set, so `Fin k` is nonempty.
* For each index \(j\), `exists_relativeWeylParameter_linearEquiv` gives the
  linear map induced on the relative parameter space. Conjugated by \(e_r\),
  it gives the coordinate map \(\tau_j\) satisfying the required coordinate
  identity with `realWeylParameter`. `measurePreserving_relativeSelfWeyl`
  shows that \(\tau_j\) preserves Lebesgue measure.
* `imaginaryIntertwiningExistence`, with the measure-preservation input
  `measurePreserving_realWeylParameter`, gives the intertwining operators
  \(M(w_j,\lambda)\) on the imaginary axis together with their properties.

## Invariance

`parabolicSpectrum_rightAction_mem_of_relativeSpectralData` holds for any
finite family carrying relative spectral data. By
`relativeSpectralEquivariance` there are a transform \(\bar E\) and a family
of right actions on its source, and then an action \(A\) on the source with
\(\bar E(A(g)\Phi)=\rho(g)\bar E(\Phi)\) (`IsEquivariant.translate`). The range
of \(\bar E\) is \(L^2_{X_i}\) (`IsTransform.range`). Writing
\(f=\bar E(\Phi)\) gives \(\rho(g)f=\bar E(A(g)\Phi)\), which lies in the range.

`parabolicSpectrum_rightAction_mem` takes the coordinates \(e_r\) from
`Module.finBasis` of the relative parameter space, rescales \(Y\) by
`exists_rescaledParabolic_chart`, and builds the data for the rescaled
parabolic by `nonempty_relativeSpectralData`. The general statement for the
one-element family then gives the result, since the rescaled parabolic and
\(Y\) have the same parabolic spectrum.
