# The outside product on the split dual unitriangular Lie spaces

Arthur, *A stable trace formula I*, §3, uses the adjoint action on a
unipotent Lie space in the normalizing factors preceding (3.7).
`radical_product` computes the full one-root product for the split torus
of SL₂ using `Satake.Products.onSubspace` and `OutsideSplitRadicals`.

`radical Q` is the upper unitriangular subgroup if \(2\in Q\), and the
lower subgroup otherwise. The dependence on the finite set \(Q\) extends
the choice between the two chambers. `radicalAction Q t` is conjugation by
`torus t` restricted to `matrixLie (radical Q)`.

Let \(V\) contain the finite ramification of the Hecke character \(\chi\),
and take a real \(u\). At \(v\notin V\), put
\(t_v=\chi_v(\varpi_v)q_v^{-iu}\), using `twistAt_eq`. Then the chamber
value formed from `upperL` and `lowerL` at coordinate \(2u\) is meromorphic
and, in a sufficiently far right half-plane, is the product of
\[
  \det(1-q_v^{-s}\,\mathrm{Ad}(\mathrm{torus}(t_v))
             \mid \operatorname{Lie}(\mathrm{radical}(Q)))^{-1}.
\]
`HasPartialL` includes nonvanishing of the local denominators and of the
product there.

The singleton reference chamber makes the weight span exactly the selected
Lie space. The upper twist has scale \(1/2\). For the lower twist, the
inverse weight at \(2u\) gives the same argument as the reversed weight at
\(-2u\) because its scale is \(-1/2\). Applying `onSubspace` to the two
Hecke products and multiplying the two torus matrices proves the formula.
The result uses the split model over an arbitrary number field and does
not require unitarity of the character.
