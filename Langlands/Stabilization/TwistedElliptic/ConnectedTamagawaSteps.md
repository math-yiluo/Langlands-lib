# The cohomological inputs of the connected Tamagawa characterization

Module `Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaSteps`.

`ConnectedTamagawaStatement` (module `Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa`)
asserts, for a connected reductive group `G` over a number field `F`, that the localization
kernel `ShaOne G = ker¹(F, G)` is finite, that a torus resolution of the identity of `G`
exists, that the ambient class group `R.AmbientClassH1` of every such resolution `R` is
finite of an order independent of `R`, and that exactly one Haar measure on `G(𝔸_F)` has
strip covolume `#R.AmbientClassH1 / #ker¹(F, G)`. This is the connected case of
J.-P. Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*,
Manuscripta Math. 104 (2001), Theorem 3.5 and Corollary 3.6 (p. 425):

```
τ(G) = #H¹_ab(𝔸_F/F, G) / #ker¹(F, G).
```

The first three conjuncts are arithmetic theorems; the last one follows from them and from
the existence and uniqueness of a Haar measure with prescribed strip covolume. This module
states the three arithmetic inputs as separate propositions and states the implication
from them to `ConnectedTamagawaStatement`. It proves none of them.

All statements are universe-polymorphic in the field `F : Type u`, as is
`ConnectedTamagawaStatement`. Each quantifies over number fields `F` and group schemes
`G` over `Spec F` with `hG : IsConnectedReductive G`; where a `TorusResolution` occurs,
the smoothness and affineness instances it needs are those supplied by `hG`
(`hG.smooth`, `hG.isAffineHom`), exactly as in `ConnectedTamagawaStatement`.

## Statements

- `ConnectedShaFinitenessStatement`: `Finite (ShaOne G)`. Here `ShaOne G` is the set of
  classes in the Galois cohomology `GaloisH1 G` that are represented by a cocycle which
  becomes a coboundary over the geometric adelic coefficients (`IsLocallyTrivial`), the
  model of `ker¹(F, G)` used in `ConnectedTamagawa`. Finiteness of `ker¹(F, G)` for a
  linear algebraic group over a number field is a theorem of Borel and Serre
  (A. Borel, J.-P. Serre, *Théorèmes de finitude en cohomologie galoisienne*,
  Comment. Math. Helv. 39 (1964)); Labesse (2001) uses it in Corollary 3.6.

- `IdentityResolutionStatement`: `Nonempty (TorusResolution (𝟙 G))`. A
  `TorusResolution i` for `i : I ⟶ G` (module `TorusResolution`) consists of simply
  connected covers of the derived groups of `I°` and `G` with a lift between them, a
  maximal torus `Ssc` of the cover of `I°`, the subgroup `S` of `I` centralizing the image
  of `Ssc`, a maximal torus `T` of `G` equal to the centralizer of `S`, a maximal torus
  `Tsc` of the cover of `G` whose image is the preimage of `T`, and a torus `V` that is the
  fppf quotient `T/S`. For the identity of a connected reductive `G` one expects to take
  the same simply connected cover on both sides, a maximal torus `Ssc` of it, its
  centralizer `S = T` in `G` (a maximal torus, equal to its own centralizer), the preimage
  `Tsc` of `T` in the cover (a maximal torus) and the trivial torus `V`. The statement
  records that a resolution of the identity exists for every connected reductive `G`.

- `AmbientClassOrderStatement`: for every torus resolution `R` of `𝟙 G`, the group
  `R.AmbientClassH1` is finite and has the same cardinality as `S.AmbientClassH1` for every
  other resolution `S`. `R.AmbientClassH1` is the degree-zero cohomology of the shifted
  ambient complex of `R`, the adelic-modulo-rational cohomology of the complex of tori
  `Tsc → T`, that is Labesse's `H¹_ab(𝔸_F/F, G)` computed from the resolution. Labesse
  (2001) remarks after Theorem 3.5 (p. 425) that this group is finite when `G` is
  connected; its independence of the resolution is part of the construction of abelianized
  cohomology (J.-P. Labesse, *Cohomologie, stabilisation et changement de base*,
  Astérisque 257 (1999), §1).

- `ConnectedTamagawaReductionStatement`: `ConnectedShaFinitenessStatement`,
  `IdentityResolutionStatement` and `AmbientClassOrderStatement` together imply
  `ConnectedTamagawaStatement`.

## Provenance

The three inputs are the conjuncts of `ConnectedTamagawaStatement` other than the
existence and uniqueness of the measure, stated separately with the same quantifiers and
instances. The reduction statement is the observation that the remaining conjunct
follows from them: once the cohomological quotient
`#R.AmbientClassH1 / #ker¹(F, G)` is a well-defined positive real number, the measure is
the unique Haar measure with that strip covolume.
