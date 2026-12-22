# Partial adjoint products of outside Hecke labels

`Langlands.TraceFormula.Ordinary.OutsideSatake` relates the outside factors in James Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.8), to the fixed-level Satake families of `Langlands.Stabilization.Global.HeckeClass`. The level here is a finite set of finite places. All infinite places are omitted.

## Frobenius classes and double cosets

`Satake.polynomial` descends the Euler polynomial of the adjoint action to `FrobeniusClass`. Conjugation by a dual group element acts by a change of basis on the weight space, so `Adjoint.polynomial_congr` gives the relation required by the quotient. `Satake.Weight` supplies an adjoint test at each place outside the bad set and the common nonzero twist scale. These tests and the scale are inputs. `Satake.block` evaluates the polynomial on the actual class of the family, uses the absolute ideal norm for the residue cardinality and sets the denominator at an omitted place to one.

Suppose that the two outside Hecke characters at levels \(V\subseteq T\) are realized by families in the same `HeckeSpectrum`. `class_eq_of_localValue` uses the single-place formula of `AdelicLevels.Realizes` and separation of Frobenius classes by the spherical character. Equality on all insertions at every place outside \(T\) therefore identifies the second family with the restriction of the first. This proves `family_eq_of_localValue`. It does not assert existence of a Satake realization.

## Deletion of places

`Satake.HasL` requires agreement of the twist scale and a convergent nonzero Euler product on a right half-plane for a `PartialL`. `hasL_iff` identifies this condition with the scale condition and `HasPartialL` on the subtype of places outside \(V\). The proof compares products on a subtype with products on the full type extended by one. `HasL.restrict` uses finite deletion and equality of the surviving blocks to construct the partial function over the restricted family. Conversely `HasL.of_restriction` expresses the product of an independently supplied continuation for that family using the original blocks on the complement of \(V\) with \(T\setminus V\) removed.
