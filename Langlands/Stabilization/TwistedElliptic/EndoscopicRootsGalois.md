# Galois stability of the endoscopic and pre-endoscopic pairs

The Galois group of $\bar F/F$ acts on all geometric character and cocharacter
lattices (`galCh`, `Adelic.latticeAction`). These actions commute with the base
changes of morphisms over $F$ (`galCh_comp`, `latticeAction_comp`, from
`characterLattice.galoisRepresentation_precompose` and
`cocharacterLattice.galoisRepresentation_postcompose`).

* `Geom.pairs_galois`: `GeometricRoot.pairs` is Galois stable on both lattices at
  once (`IsRootDatumOf.galoisRootIndexEquiv_root` and `_coroot`; the Weyl image is
  finite by `splitTorusWeylImageFinite`).
* `galRoot`, `galOrbit`: the Galois conjugate of a root and of an orbit root. The
  conjugate has the same period, Galois-conjugate orbit sums (`rootSum_galRoot`,
  `corootSum_galRoot`) and Galois-conjugate restriction (`restricted_galRoot`). So it
  has the same type (`short_galRoot`, `long_galRoot`; the converse uses `σ⁻¹`), sign and
  scale. Its value under `κ` is unchanged, because `κ` is Galois fixed
  (`value_galOrbit`).
* `endo_stable`, `pre_stable`: `Stable (T.endoPairs κ)` and `Stable (T.prePairs κ)`.
  The conjugate of a selected orbit root is selected, and its pair is the conjugate
  pair (`endoPair_galOrbit`, `prePair_galOrbit`).
