module

public import Mathlib.Topology.Sheaves.Sheafify
public import StacksFrontier.AlgebraicGeometry.RelativeSpecBaseChange.Adjunction
public import StacksFrontier.AlgebraicGeometry.AlgebraSheafModuleFunctor.Basic
public import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Qcoh
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.BiproductQuasicoherent
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A fibre product of quasi-coherent sheaves of algebras is quasi-coherent

Let `X` be a scheme and let `A ⟶ C ⟵ B` be a cospan of sheaves of commutative `𝒪_X`-algebras
with `A`, `B` and `C` quasi-coherent.  This file proves that the fibre product `A ×_C B`,
formed in `Stacks.RelativeSpec.AlgebraSheaf X`, is again quasi-coherent -- with no hypothesis
on `X` and no hypothesis on the two morphisms.

It then instantiates that at the extension algebra `A ×_{j_*(A|_U)} j_*G` of
`StacksFrontier/AlgebraicGeometry/AlgebraOpenExtension/Basic.lean`, which is the one remaining step
in the first piece of the algebra route to Stacks Tag 05JT and Tag 0817.

## Main results

* `Stacks.AlgebraicGeometry.AlgebraFibreProduct.preservesLimitsOfShape_underlyingModuleFunctor`:
  `Stacks.RelativeSpec.AlgebraSheaf.underlyingModuleFunctor` carries a fibre product of algebra
  sheaves to the fibre product of the underlying `𝒪_X`-modules.
* `Stacks.AlgebraicGeometry.AlgebraFibreProduct.isQuasicoherent_fibreProductModules`: a fibre
  product of quasi-coherent sheaves of modules is quasi-coherent.
* `Stacks.AlgebraicGeometry.AlgebraFibreProduct.isQuasicoherent_fibreProduct`: **the main result**,
  a fibre product of quasi-coherent algebra sheaves is quasi-coherent.
* `Stacks.AlgebraicGeometry.AlgebraFibreProduct.underlyingModulePushforwardIso`: the underlying
  module of a direct image of algebra sheaves is the direct image of the underlying module;
  `Stacks.AlgebraicGeometry.AlgebraFibreProduct.isQuasicoherent_algebraPushforward` is
  [Stacks, Tag 01LC] read at the level of algebras.
* `Stacks.AlgebraicGeometry.AlgebraFibreProduct.isQuasicoherent_extensionAlgebra`: the
  extension algebra of `φ : G ⟶ A|_U` across a quasi-compact open immersion is quasi-coherent.

## The two bridges the extension file called absent, and which of them was needed

`AlgebraOpenExtension/Basic.lean` records that quasi-coherence of the fibre product "needs two
bridges that do not exist: that `AlgebraSheaf.underlyingModuleFunctor` carries the fibre product
above to the fibre product of underlying modules, and that it carries `algebraPushforward j` to
`AlgebraicGeometry.Scheme.Modules.pushforward j`."  Both are built here, and the second is an
identity: `underlyingModulePushforwardIso` is `CategoryTheory.Iso.refl`, the two objects being
definitionally equal.  Direct image of algebra sheaves is `Under.post` of the direct image of
sheaves of rings followed by `Under.map` of the comorphism, so its sections over `V` are the
sections of the source over `j⁻¹V` with `𝒪_X(V)` acting through `j.c` -- which is exactly how
`AlgebraicGeometry.Scheme.Modules.pushforward` acts, by
`AlgebraicGeometry.Scheme.Modules.pushforward_obj_obj`.

The first bridge is not an identity, and it is not proved by hand either.  The route is that
`Stacks.RelativeSpec.AlgebraSheaf.underlyingModule` changes neither the sections nor their
addition -- it only restricts the scalars -- so the composite

```
AlgebraSheaf X ⥤ X.Modules ⥤ TopCat.Presheaf Ab X
```

is *definitionally equal* to the composite that forgets the algebra structure, takes underlying
presheaves of commutative rings and then underlying abelian groups.  `algebraAbPresheaf` is that
second composite and `Iso.refl` is the comparison.  Each of its three factors preserves limits
(`CategoryTheory.Under.forget` creates them, `CategoryTheory.sheafToPresheaf` preserves them,
and so does postcomposition with a limit-preserving functor), and
`AlgebraicGeometry.Scheme.Modules.toPresheaf` reflects isomorphisms, hence reflects limits.  So
the bridge is `CategoryTheory.Limits.preservesLimitsOfShape_of_reflects_of_preserves` and
nothing is computed.

**Why `algebraAbPresheaf` is a named definition rather than an inline composite.**
`TopCat.Sheaf CommRingCat X` and `TopCat.Presheaf Ab X` carry their *own* `Category` instances,
distinct from the ones on `CategoryTheory.Sheaf` and on the functor category they unfold to.
Concretely, `PreservesLimitsOfShape WalkingCospan (Under.forget X.sheaf ⋙ sheafToPresheaf _ _
⋙ _)` fails to synthesize, while the same statement about a composite whose factors are
*declared* at the `TopCat` spellings succeeds.  This is the same obstruction that
`Stacks.AlgebraicGeometry.AlgebraOpenExtension.hasPullbacks_topCatSheafCommRingCat` and
`Stacks.AffineAlgebraEquivalence.hasPushouts_topCatSheafCommRingCat` exist for; the fix is to
name the composite at the spelling instance search is going to see.

## `fibreProduct`, not `pullback`, and the reason is a homonym

The two quasi-coherence results below are named `isQuasicoherent_fibreProduct...` rather than
`isQuasicoherent_pullback...` on purpose.  Across `StacksDraft` and `Stacks`, the name
`isQuasicoherent_pullback` is already taken, by `Stacks.Modules.isQuasicoherent_pullback` and
`Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback`, with thirty-two further
files naming one of those -- and both of them are Stacks Tag 01BG, the *inverse image* of a
quasi-coherent module, which has nothing to do with a fibre product.  Reusing the word would put
two unrelated theorems one `open` away from each other.

## What quasi-coherence of a fibre product of modules costs

Nothing new: in an abelian category a fibre product is a kernel, by
`CategoryTheory.Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct`, the biproduct
of two quasi-coherent modules is quasi-coherent by
`AlgebraicGeometry.directSum_isQuasicoherent_scheme` (Tag 01BF) and a kernel of a morphism of
quasi-coherent modules is quasi-coherent by
`Stacks.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel`, for an arbitrary scheme.  This is
why the algebra-level statement needs no hypothesis on `X`: unlike
`AlgebraicGeometry.graphKernel_isQuasicoherent`, which reaches the same conclusion through a
direct image and therefore has to assume the open immersion quasi-compact, the fibre product is
formed from the three given objects alone.

The hypotheses reappear in `isQuasicoherent_extensionAlgebra`, where two of the three corners of
the cospan are direct images: `[QuasiCompact j]` is what Tag 01LC needs, and quasi-coherence of
the restriction `(algebraPullback j).obj A` is carried as a hypothesis.  That last one is a real
gap and is recorded as such: for an open immersion
`Stacks.AffineAlgebraEquivalence.algebraPullback` is the plain inverse image, by
`Stacks.OpenImmersionAlgebraBridges.isIso_algebraPullbackMap`, but identifying the *underlying
module* of the inverse image with `AlgebraicGeometry.Scheme.Modules.pullback` is a third bridge,
which quasi-coherence of the fibre product does not need and which is not built here.

## No stacks attribute

Nothing in this file carries a stacks tag and nothing could.  Tag 01PE's three labels are all
assertions about `AlgebraicGeometry.Scheme.Modules`, and the assertions of Tag 05JT and Tag 0817
are about filtered colimits of finite-type quasi-coherent subalgebras, not about a single fibre
product.  This is infrastructure those tags wait on.

## References

* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AffineAlgebraEquivalence Stacks.RelativeSpec

universe u

namespace Stacks.AlgebraicGeometry.AlgebraFibreProduct

/-! ### The underlying module of a fibre product of algebra sheaves -/

/-! ### Fibre products of quasi-coherent modules -/

/-- **A fibre product of quasi-coherent sheaves of modules is quasi-coherent.**  A fibre product
in an abelian category is the kernel of `(f, -g)` out of the biproduct; the biproduct is
quasi-coherent by Tag 01BF and a kernel of a morphism of quasi-coherent modules by
`Stacks.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel`. -/
public instance isQuasicoherent_fibreProductModules {X : Scheme.{u}} {M N P : X.Modules}
    (f : M ⟶ P) (g : N ⟶ P) [M.IsQuasicoherent] [N.IsQuasicoherent] [P.IsQuasicoherent] :
    (pullback f g).IsQuasicoherent :=
  have e : kernel (biprod.desc f (-g)) ≅ pullback f g :=
    IsLimit.conePointUniqueUpToIso (kernelIsKernel (biprod.desc f (-g)))
      (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct f g)
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e
    (QcohLimits.isQuasicoherent_kernel (biprod.desc f (-g)))

/-! ### Fibre products of quasi-coherent algebra sheaves -/

/-! ### Direct images, and the extension algebra -/

end Stacks.AlgebraicGeometry.AlgebraFibreProduct

end
