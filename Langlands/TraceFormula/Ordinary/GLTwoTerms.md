# The exchange compression for ordinary GL₂

For a number field $F$, `GLTwo.family F` is a family with one entry, the
diagonal Levi `GLTwo.levi F` with the upper adelic radical. `Index F` pairs
that entry with a regular class. `index_eq` and `sum_index` use the unique
regular class and the Weyl and determinant factors computed in
`Langlands.TraceFormula.Ordinary.GLTwo`.

## Transfer on forms

Let $w$ denote the unsigned exchange in the rational subgroup of the adelic
group. The representative $d$ selected by the quotient satisfies
$dw^{-1}\in T(F)$ by `Quotient.out_eq` and the defining relation of
`ProperLevi.twistedNormalizerSetoid`. Since $w$ normalizes $T(F)$, this
element belongs to the image of $T(F)U(\mathbb A)$ under conjugation by $w$.
`ProperLevi.transfer_mul_left` therefore identifies transfer by $d$ with
transfer by $w$. With the identity twist, trivial character and base point
$1$, this gives $\phi(g)\mapsto\phi(w^{-1}g)$. `transfer_on_forms` obtains
this evaluation for the isometric transfer in `ProperLevi.ProperTerms` on
its subspace of forms.

## Operator and weight

`exchangeCompression` takes an ordinary `ProperTerms` realization, a family
of tests integrable for the given measure and a test index. It composes
transfer, the intertwiner from the target back to the source, and the
integrated test operator, in that order, then compresses to the selected
span. `traceClassInput_iff` reduces the trace-class condition to that single
compression for every test. `remainder_eq` gives the identity

$$
 R(f)=\frac14\operatorname{Tr}\bigl(\operatorname{compression}
 (\rho_P(f)\circ I\circ T_w)\bigr)
$$

for the library's `operatorTrace`, by applying `sum_index` to the traces.
This is a specialization of `ProperTerms.remainder`, the model for the
proper terms of Arthur, *The invariant trace formula II. Global theory*,
§4, (4.3)–(4.4), pp. 516–517. It applies to arbitrary selections and
intertwiners in that model. Identifying $I$ with the standard operator at
zero and proving the trace-class condition are separate analytic steps.
