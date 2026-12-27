# Outside classes and the split torus discrete spectrum

Let \(K\) be a number field. Consider an irreducible class \(\pi\) in
the range of the main term of the split torus with one coordinate.
Suppose `HasLabel` selects an infinitesimal character and an away
Hecke character \(c\) at the standard levels outside \(V\).
`SplitDual.discreteFamily` gives the Frobenius classes of this
summand, and `discreteFamily_iff` proves that an outside family
realizes \(c\) exactly when it equals this family.

The construction uses the unitary Hecke character
\(\chi=\texttt{discreteCharacter}\) of \(\pi\). To see why the choice
of \(V\) suffices, `onAdeles_single` computes the value on a one-place
insertion by a finite adelic product containing that place, with all
other entries equal to one. This calculation works at ramified places
as well. Outside \(V\), a local integral unit fixes a nonzero selected
vector. Since the same action is scalar by `discreteCharacter_action`,
the corresponding local component is trivial on all integral units.
This proves `discreteCharacter_ramified`.

Every adelic double coset of the torus is a single right coset. Its
operator on the selected vector therefore yields the value of the
adelic character. Injectivity of `awayHeckeValue` gives
`discreteCharacter_selected`, identifying \(c\) on the entire away
Hecke algebra. Now `realizes_iff` identifies its family. At two
nested levels for the same summand and infinitesimal character,
`selected_restrict` proves compatibility of independently realized
families.

For the diagonal Levi of split \(\mathrm{SL}_2\), `axisTranslate`
twists the classes in the real unitary parameter. The weight evaluates
to one on the chosen axis coordinate, so `axisTranslate_discrete` gives
exactly the family of the norm twist of \(\chi\). Thus `selected_estimate`
and `selected_split` apply the Hecke character estimates and splitting
identity of `OutsideSplitClass` to the determinant coefficient computed
on the selected classes. They give real analyticity and integrability
after polynomial damping on the quotient, and the finite correction
when \(V\) is enlarged. These are the split torus instances of the
outside coefficient properties in Arthur, *A stable trace formula I.
General expansions*, §3, (3.7)–(3.10) and Lemma 3.2.
