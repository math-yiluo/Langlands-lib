# Local solubility over the adeles

Let \(F\) be a number field and \(A=\mathbb A_F\) its adele ring. For
\(f:X\to\operatorname{Spec} A\), the predicate `Adelic.LocallySoluble f`
requires a point of \(X\) over every completion, compatible with the
corresponding projection \(A\to F_v\). The two clauses use `infiniteProjection`
and `finiteProjection`. There is no integrality condition on these points.

`Adelic.LocallySoluble.exists_section` proves that if \(X\) is affine and
\(f\) is smooth with geometrically connected fibres, local solubility implies
that \(f\) has a section. The proof can change the points at finite places.
In particular it makes no assertion that a prescribed family of local points
is adelic.

This is a consequence of the uniform Lang–Weil lifting result and the
restricted product description of the adeles. Its purpose in the Langlands
criterion of Labesse, *Stable twisted trace formula, elliptic terms*, §IV.2,
is to handle the integrality issue when seeking sections of affine torsors
over the adeles. The theorem does not establish local solubility of those
torsors or produce a point over \(F\).

## Proof on coordinate rings

Write \(X=\operatorname{Spec}D\). By `exists_smooth_model` in
`CriterionSmoothModel` choose \(R\subseteq T\subseteq A\), a presentation
\(D\simeq A\otimes_R B\), and the lifting bound \(C\).

* By `eventually_integral`, the maps from \(T\) to the finite completions land
  in \(\mathcal O_v\) for almost every \(v\). Indeed a finite generating set
  over the integers has this property by the definition of the restricted
  product. Induction on membership in the generated algebra extends it to all
  coefficients simultaneously.
* `finitePlaceCompletion_finite_small_residue` shows that only finitely many
  completed residue fields have size at most \(C^2\). At the other places
  where the coefficients are integral, `eventually_lift` applies the lifting
  bound to the Henselian ring \(\mathcal O_v\) and its residue field. This
  gives maps \(B\to F_v\) over \(R\) with integral image.
* `restrict_local` supplies maps on \(B\) from the assumed points at every
  place by restricting along the right tensor factor. `assemble` uses the
  integral maps on a cofinite set and these local solutions elsewhere.
  `of_integral_family` constructs a ring homomorphism to the product of the
  infinite completions and the restricted product of the finite completions.
  Agreement on \(R\) holds componentwise.
* `exists_retraction` extends the resulting \(R\)-algebra map \(B\to A\) to
  an \(A\)-algebra map \(D\to A\) by the tensor product universal property.

Finally, for an arbitrary affine scheme the proof uses the canonical
isomorphism with the spectrum of its global sections. It transports smoothness
and geometric connectedness across this isomorphism and recovers local ring
maps by full faithfulness of the spectrum functor. The retraction then gives a
scheme section by contravariance.
