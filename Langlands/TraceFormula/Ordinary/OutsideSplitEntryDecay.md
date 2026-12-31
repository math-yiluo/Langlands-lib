# Rapid decay of the split induced matrix entries

`rapidScalars` is the complex vector subspace of measurable functions
$g:\mathbb R\to\mathbb C$ for which every natural number $n$ admits a
constant $c$ with $|g(t)|(1+|t|)^n\le c$ for all $t$. This condition concerns
function values and makes no assertion on derivatives.

Take the split diagonal torus in $\mathrm{SL}_2$ over a number field and a
class in the image of the torus main term. `testTransform_rapid` uses the
corresponding discrete character. Its bounded coefficient and the height
pairing estimate give the bound for every smooth compactly supported torus
test. The change of variable to frequency $-t/(2\pi)$ costs a factor
$(2\pi)^n$. Measurability follows from `measurable_heightPairing`.

For test compacts with maximal compact at infinity, apply
`normalizedOp_entry_mem` with this subspace. `normalizedOp_entry_rapid`
thus applies to any fixed pair of compact $L^2$ vectors and any fixed
ordinary Hecke test. Lifting a norm-one test and extracting the constant
Haar comparison scalar gives `fixedSectionsOp_entry_rapid` on the picture
at zero. The isometry changing the twist preserves the inner product, so
`twistedBasis_entry_rapid` gives the same conclusion for the actual section
action with the two basis vectors transported to each twist. This applies
to any pair of indices. The constants may depend on the class, test and
vectors.

This internal estimate supplies decay for pairing with the outside factors
of Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and Lemma 3.2,
pp. 42–45. It estimates the test action, independently of any intertwining
weight.
