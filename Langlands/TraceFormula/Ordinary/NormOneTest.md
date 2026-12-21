# Adelic Hecke tests on the norm-one group

Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§1 pp. 14–15 and §2 pp. 24–25, uses a test on $G(\mathbb A)^1$ before
central projection. This module realizes a space of such tests by restriction
from $G(\mathbb A)$, for a single affine group scheme over a number field.
In particular the group can be the group scheme of a connected reductive
component. `TestCompacts` specifies the compact subgroup at infinity and the
compact open subgroup at the finite adeles. The construction works without
requiring maximality.

## Ambient and restricted functions

`TestCompacts.ordinary` specializes `Stabilization.Global.HeckeData` to the
identity automorphism, trivial subgroup and trivial character. Its `space`
therefore imposes smoothness, two finite dimensional type bounds at infinity,
open levels on both sides and compact support. In `isTest` compactness
modulo the trivial group gives actual compact support, and the finite left
level supplies the left invariance in `IsAdelicTestFunction`.

The subgroup $H=G(\mathbb A)^1$ is `normOneSubgroup F G`, the joint kernel
of the character norms. The linear map `restrict` takes values in
$C_c(H,\mathbb C)$ by closedness of $H$. `normOne` is its range and
`toNormOne` is the surjection onto that submodule. `toNormOne_eq_iff`
identifies the equivalence relation on ambient lifts with equality on $H$.
This defines the space through ambient extensions and gives no separate
extension theorem from an intrinsic notion of smoothness on $H$.

For a smooth group of specified relative dimension, `translate_mem` proves
that $x\mapsto f(zx)$ for a central adelic point $z$ is again an ambient
Hecke test. Smoothness and compact support follow from the two-sided
translation theorem for adelic tests. Commuting $z$ past the left compact
action and using associativity on the right preserve the very same type and
level bounds. `slice` restricts this translate. For $z\in H$ central in the
ambient group, `slice_congr` gives independence of the lift and `translate`
acts linearly on the restricted space itself.

## Measures and omitted places

`integral_slices` uses the central split torus $T$ and finite-index character
restriction of `Global.AdelicSplitCenterHaar`. Integrating each slice against
`Measure.haar` on $H$ and then against `normalizedPositiveHaarMeasure` on
the positive real points of $T$ gives exactly the ambient Haar integral.
The positive factor absorbs the normalization scalar, leaving norm-one Haar
unchanged. This follows by Fubini in the split coordinates since the ambient
test is continuous and compactly supported.

`unit_enlarge` applies to factorizable tests with trivial central datum.
The indexing sets list the finite places, with all archimedean places in
the common infinite factor. If the two lifts restrict to the prescribed
products, adjoining compact open subgroup indicators at the new places leaves
their `toNormOne` values unchanged. Indeed `restrictedAdelicTest_enlarge`
identifies the two products on the ambient group. These are indicator units
with value one on the specified subgroups. The result concerns function
values and imposes no volume convention for convolution. The nontrivial
central character projection and the distribution on these tests are
separate constructions.
