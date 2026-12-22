# Outside coefficients for a Satake family

`Langlands.TraceFormula.Ordinary.OutsideCoefficient` constructs the coefficient of James Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.8), from the Frobenius classes at all included places. It gives a sufficient hypothesis for the estimate of Lemma 3.2 and a splitting identity under enlargement of the omitted set.

## Construction and independence

Fix a family `p` in a `HeckeSpectrum` at the finite set \(V\), a chamber \(P\) and one `Satake.Weight` for each root in \(P\). These weights specify the adjoint tests in the local matrix models and the scales for imaginary twisting. `Satake.Products` requires a meromorphic continuation of each nonvanishing right half-plane product, with denominator equal to the adjoint polynomial at the corresponding class of `p`. `Satake.FiniteOrder` asks for such continuations of finite order. Coordinates outside \(P\) do not enter the coefficient.

`Satake.r` applies `partialCoefficient` to a choice of these functions. The value for the Levi itself is one by `r_self`, since no root of \(P\) vanishes on the Levi space. For every Levi quotient, `estimate` gives real analyticity and integrability of the norm with a sufficiently large inverse polynomial weight. `r_eq` identifies the result with the same construction using any other continuations for the given products. Indeed, equality of punctured germs preserves finite order and gives equal ratios on the joint regular domain. The raw formulas then agree by equality in neighbourhoods of the regular points, and continuity and density give equality everywhere.

`limit` compares the result with the chamber limit built from independently continued positive and negative products. Its additional hypotheses are opposite scales and the local `EulerBlock.Opposite` identities. Reflection gives conjugacy of the two partial ratios on the joint regular domain. This comparison is what allows the definition using positive data alone to be used with the two directions in the chamber formula.

## Changing the omitted set

For \(V\subseteq T\), `FiniteOrder.restrict` obtains the growth condition for the restricted family by deleting the finitely many factors in \(T\setminus V\). `change` applies the splitting formula to the two continued coefficients and the finite coefficient over those places. `change_of_localValue` identifies the restricted family with another realized outside Hecke label whenever their one-place values agree at each place outside \(T\). This uses separation of local Frobenius classes before passing to almost-everywhere equivalence.

The construction takes the root geometry, adjoint weights and the initial finite-order continuations as inputs. It does not establish the Satake realization of an automorphic representation or derive the initial analytic hypotheses from the discrete spectrum.
