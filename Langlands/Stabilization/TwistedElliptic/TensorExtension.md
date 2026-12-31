# Extension of characters from fixed idèle class tensors

Let \(E/F\) be a finite Galois level over a number field, \(\Delta=\operatorname{Gal}(E/F)\), and \(C_E\) the idèle class group. Write \(A=C_E\otimes_\mathbb{Z}N\) multiplicatively, where \(N\) is an integral representation of \(\Delta\). The condition `Regular` on a homomorphism \(f\) means that \(a\mapsto f(a\otimes x)\) is continuous for each \(x\in N\). The norm `normMap` takes the product of the translates under the diagonal action.

For finite free \(N\), `TensorExtension.extend` takes an algebraic character \(\chi:A\to\mathbb C^\times\) such that \(\chi\circ\mathrm{normMap}\) is regular. It produces a regular character \(\psi\) agreeing with \(\chi\) on \(A^\Delta\). The assertion allows \(\chi\) to be discontinuous off the fixed subgroup.

## Proof

For a finite integral basis \(b\) indexed by \(\iota\), `coord` identifies \(A\) with \(C_E^\iota\). In coordinate \(i\), a pure tensor \(a\otimes x\) gives \(a^{x_i}\). Conversely a tuple \((a_i)\) gives the product of the tensors \(a_i\otimes b_i\). These formulas prove `regular_iff`, which identifies regularity with continuity in these coordinates. Each Galois operator is continuous because on a pure tensor it acts continuously on the idèle class and changes the lattice argument by the corresponding integral operator. The fixed subgroup is therefore closed and the norm map is continuous.

The countable covering needed for `CompactFactor.extend` comes from `Augmentation.invariant_transfer` applied to a representative of the arithmetic fundamental class. In additive notation each fixed tensor is a norm minus a sum of bar transfers indexed by a function \(\Delta\to N\). There are only countably many such functions. The norm has image in the fixed subgroup and acts there by the nonzero power \(|\Delta|\). The compact factor `ideleFactor` and its finite product now give the extension in coordinates. Pulling it back proves the assertion.

This is a derived continuity lemma for character lifting. It combines the transfer computation in `WeilAugmentation` with the extension argument in `NormExtension` and the idèle class decomposition in `IdeleFactor`.
