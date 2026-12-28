# Pushing the graph of the Tate map forward along a homomorphism of tori

Let \(f:U\to V\) be a homomorphism of commutative group schemes over a number
field \(F\). The relation `Adelic.TateImage U ν c` of `GeometricCharacter`
relates a geometric cocharacter \(\nu\) of \(U\) and a class \(c\) in the
locally constant first cohomology of `Classes U`. It holds when a
witness exists at some finite Galois splitting field \(E\) of \(U\). The
witness consists of a norm-zero cocharacter \(x\) of \(U_E\) extending to
\(\nu\), a representative \(a\) of the fundamental class with idele lifts
\(b\), and a locally constant cocycle representing \(c\) whose values are
the cochain `tateCochain U E x b`.

## Main results

- `Adelic.mapContinuousH1Hom_lcClass` states that pushing the class of a
  locally constant cocycle \(z\) forward along `classMap f` gives the
  class of the pushed-forward cocycle. The equality holds by definition.
- `Adelic.tateImage_map_of_isSplitTorus` shows that if `TateImage U ν c`
  has a witness at a field \(E\) over which \(V\) is also split, then
  `TateImage V (ν ≫ geomTorusMap f) (mapContinuousH1Hom (classMap f) _ c)`
  holds, with a witness at the same field \(E\).

## Proof

The witness for \(V\) uses the same field \(E\), fundamental cocycle \(a\)
and lifts \(b\). Write \(f_E : U_E \to V_E\) for `Adelic.baseMap f E`.
The new cocharacter is \(f_E\circ x\) and the new cocycle is
\((\mathrm{classMap}\,f)\circ z\). The four remaining conditions follow
from `IdeleValueMap` and the identity `Adelic.mapContinuousH1Hom_lcClass`
proved here.

- By `towerExtension_comp`, the extension of \(f_E\circ x\) to \(\bar F\)
  is \(f_{\bar F}\circ\nu : \mathbb{G}_{m,\bar F}\to V_{\bar F}\).
  Lean writes this composite as `ν ≫ geomTorusMap f`.
- The pushed cocharacter has norm zero because the norm commutes with
  pushforward (`sum_galoisRepresentation_comp`).
- The pushed cocycle represents the pushed class by
  `Adelic.mapContinuousH1Hom_lcClass`.
- Its values are the Tate cochain of the pushed cocharacter by
  `Adelic.classMap_tateCochain`.
