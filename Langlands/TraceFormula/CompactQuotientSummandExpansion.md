# The spectral expansion of the trace on a compact automorphic quotient

Module `Langlands.TraceFormula.CompactQuotientSummandExpansion`.

## Statement

Let `G` be a connected reductive group over a number field `K` (an affine group scheme locally
of finite type over `K` with `IsConnectedReductive G`) whose canonical automorphic quotient
`[G] = CanonicalQuotient K G` is compact, and let `R` be the right regular representation
`canonicalL2RightAction K G centralSplitTorusCharacter hG` of `G(𝔸_K)` on
`L²([G]) = Lp ℂ 2 (canonicalMeasure K G)`.

`exists_compactQuotientSummandExpansion`: there are a type `I` and an injective family
`P : I → Submodule ℂ L²([G])` of complete subspaces such that

* every `P i` is an irreducible subrepresentation of `R`
  (`Langlands.Analysis.IsIrreducibleSubrepresentation`: closed, nonzero, invariant, with no
  closed invariant subspaces other than `0` and itself);
* `L²([G])` is the Hilbert sum of the `P i` (`IsHilbertSum`);
* for every trace-class operator `B` on `L²([G])`, each compression
  `proj_{P i} ∘ B ∘ incl_{P i}` is trace class and the traces of the compressions sum
  (`HasSum`) to `operatorTrace B`.

The last clause applies in particular to the integrated operators
`B = canonicalIntegratedAction K G hG f hf`.

## Proof

`canonicalCompactL2Decomposition` gives a set `A` of nonzero closed invariant subspaces of
`L²([G])`, each without proper nonzero closed invariant subspaces, whose inclusions form a
Hilbert sum. Take `I = A` and `P` the inclusion of `A` in the submodules; closed subspaces are
complete. The action used there, `canonicalL2BoundedRightAction hG`, is `R` as bounded
operators, so the members of `A` are irreducible subrepresentations of `R`. The trace clause is
the second part of `Langlands.Analysis.OperatorIdeals.hilbertSumTrace` for the Hilbert sum.

## Origin

On a compact quotient `Γ \ G` the right regular representation decomposes discretely with
finite multiplicities, and the trace of an integrated operator is the sum of the traces on the
irreducible summands (Gelfand–Graev–Piatetski-Shapiro, *Representation theory and automorphic
functions*, Chapter 1, §2). For the unit group of a division algebra over a number field the
quotient is compact, which makes this the spectral side of the trace formula used in
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*, §B.1.
