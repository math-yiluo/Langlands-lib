# Reduction of the connected Tamagawa characterization to its arithmetic inputs

Module `Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaStepsProof`.

The theorem `connectedTamagawaReduction : ConnectedTamagawaReductionStatement` proves that
the three arithmetic inputs stated in `Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaSteps`

- `ConnectedShaFinitenessStatement` (finiteness of `ShaOne G = ker¹(F, G)`),
- `IdentityResolutionStatement` (existence of a torus resolution of `𝟙 G`),
- `AmbientClassOrderStatement` (finiteness of `R.AmbientClassH1` and independence of its
  order from the resolution `R`)

imply `ConnectedTamagawaStatement`, for number fields in any universe. This is the
measure-theoretic step of J.-P. Labesse, *Nombres de Tamagawa des groupes réductifs
quasi-connexes*, Manuscripta Math. 104 (2001), Corollary 3.6 (p. 425). Once
`#H¹_ab(𝔸_F/F, G) / #ker¹(F, G)` is a well-defined positive number, the Tamagawa measure
is the unique Haar measure whose covolume (normalized as in §1.2, pp. 409–411) is that
number.

The module also proves `shaOne_nonempty`: the distinguished class `GaloisH1.neutral G`,
represented by the constant cocycle `1`, is locally trivial (take the adelic point
`x = 1`), so `ShaOne G` is nonempty.

## Proof

Fix a connected reductive `G` over a number field `F`, with the smoothness and
affineness instances given by `hG`. The first three conjuncts of
`ConnectedTamagawaStatement` are the three inputs. Choose a resolution `R₀` of `𝟙 G` and
put

```
t₀ = #R₀.AmbientClassH1 / #ShaOne G.
```

Both sets are finite by the inputs. The group `R₀.AmbientClassH1` contains its
identity and the pointed set `ShaOne G` is nonempty by `shaOne_nonempty`.
Both cardinalities are therefore positive. Hence
`t₀ > 0`, and `connected_existsUnique_isCovolume` (module
`Langlands.Stabilization.TwistedElliptic.StripCovolume`) gives a unique Haar measure `m`
with `IsCovolume m t₀`. It satisfies `IsConnectedTamagawa m` with the witnesses `hG`,
`t₀` and `R₀`.

For uniqueness, let `m'` satisfy `IsConnectedTamagawa m'`, with witnesses `t'`,
`IsCovolume m' t'` and a resolution `R'` such that
`t' = #R'.AmbientClassH1 / #ShaOne G`. By the independence part of
`AmbientClassOrderStatement`, `#R'.AmbientClassH1 = #R₀.AmbientClassH1`, so `t' = t₀`
and `m' = m` by the uniqueness of the strip covolume measure.
