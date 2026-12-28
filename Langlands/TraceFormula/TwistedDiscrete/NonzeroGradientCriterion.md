# Detecting the direction and speed of a split gradient

`HasNonzeroSplitGradient` requires a family of flows in the projected
frame directions, a real functional $\ell$ on the height space of a
standard parabolic $P$, and a nonzero vector $v$ of that space satisfying
`HasSplitHeightGradient`. It leaves the direction, orientation and
length of $v$ unspecified.

## Testing against height pairings

Write $H$ for the Iwasawa height and $b_i$ for the right derivative
of $\ell\circ H$ at the identity along $c_i$. Every real linear form
$m$ on the height space gives a smooth complex-valued function $m\circ H$.
Indeed, `realParameterPairing_surjective` expresses $m$ by a real
character parameter. The complexified pairing is continuous and smooth
on archimedean slices by the smooth Iwasawa height theorem. The finite
projection of the maximal compact subgroup is open and fixes the
function on the right. Left invariance under the parabolic quotient
subgroup follows from the corresponding invariance of $H$.

Applying the gradient identity at the identity gives
`HasSplitHeightGradient.pairing`,
$$
 \sum_i b_i \left.\frac{d}{ds}\right|_{0} m(H(c_i(s)))=m(v),
$$
where the flows are embedded at infinity. The right side comes from
the logarithm $sv$ of the left split path.

* `HasSplitHeightGradient.pos` uses the squared-speed identity
  $\ell(v)=\sum_i b_i^2$. If this sum vanished, each $b_i$ would be
  zero. The pairing formula would give $m(v)=0$ for all $m$, contrary
  to linear separation of $v$ from zero.
* `HasSplitHeightGradient.mem` takes any subspace $W$ containing all
  heights of norm-one points, assuming the flows lie in the norm-one
  subgroup. For $m$ vanishing on $W$, each differentiated function
  in the pairing formula vanishes identically. Thus $m(v)=0$, which
  forces $v\in W$ by `Submodule.exists_le_ker_of_notMem`.

## Rank one

If the parabolic has at most one relative simple root and there is a
minimal Iwasawa decomposition for the same maximal compact, the span of
the sum of relative coroots contains all norm-one heights by
`isNormOneHeightAxis_corootHeight`. The projected directions yield
norm-one flows. Thus $v$ has a nonzero scalar coordinate $r$ on this
axis. Rescale the functional and the split path together by $|r|/r$.
The new vector has positive coordinate and is nonzero, so its squared
speed is positive. This proves `HasNonzeroSplitGradient.positiveCoroot`.

`canonicalTraceClass_of_nonzeroSplitGradient` applies this result to
the minimal parabolic of a group with one simple relative root. It
retains the assumptions on the adapted frame, compact subgroups,
induced smoothness and height-section automorphy from
`canonicalTraceClass_of_positiveCorootGradient`, and deduces the same
canonical discrete trace-class conclusion.
