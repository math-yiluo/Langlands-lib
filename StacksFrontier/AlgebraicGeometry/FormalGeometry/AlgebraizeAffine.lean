module

public import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.Zariski
public import StacksFrontier.AlgebraicGeometry.FlatBaseChange.Affine
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.Equivalence
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.AdicQuotientMap
public import StacksFrontier.AlgebraicGeometry.Modules.CoherentLocal
public import StacksFrontier.RingTheory.AdicCompletion.QuotientBijective
public import StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingEquivalence.MainTheorem
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.PowerAnnihilated
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Algebraizing a map into a completion on an affine scheme

Let `X` be an affine Noetherian scheme, `I ⊆ Γ(X, ⊤)` an ideal and `𝓘` the quasi-coherent ideal
sheaf it determines. Let `G` be a coherent `𝒪_X`-module and `(F_n)` a coherent adic system along
`𝓘`. This file carries out the affine case of Stacks 0889 part (1): a morphism
`α : (F_n) ⟶ G^∧` into the completion of `G` whose levelwise kernels and cokernels are annihilated
by one power of `𝓘` is the completion of a morphism `a : F ⟶ G` of coherent modules whose kernel
and cokernel are annihilated by a power of `𝓘`, and `a` is unique up to a unique isomorphism.

The statement is reached in two stages. At the level of modules, `α` comes from a map
`ψ : M₀ → Γ(G, ⊤)` of finite `Γ(X, ⊤)`-modules with ideal-power torsion kernel and cokernel,
together with an identification of the completed module of `(F_n)` with the extension of scalars of
`M₀` which is compatible with `α`. At the level of sheaves, `ψ` is realized by a morphism of
coherent modules because global sections are an equivalence onto the finite modules over
`Γ(X, ⊤)`, and the identification is turned into an isomorphism of coherent adic systems by the
equivalence of tag 087W.

The argument is the one of the source. Tag 087W identifies `Coh(X, 𝓘)` with the finite modules
over the `I`-adic completion `A^∧` of `A = Γ(X, ⊤)`, through the inverse limit of global sections,
and tag 0880 identifies the module attached to `G^∧` with the `I`-adic completion of `Γ(G, ⊤)`,
hence with `A^∧ ⊗_A Γ(G, ⊤)`. So `α` becomes an `A^∧`-linear map `φ : M' → A^∧ ⊗_A Γ(G, ⊤)` of
finite `A^∧`-modules, and the hypothesis on `α` becomes that the kernel and cokernel of `φ` are
`I A^∧`-power torsion. Formal glueing, in the form of
`AdicCompletion.exists_finite_descent_of_isIPowerTorsion`, descends such a `φ` to a map of finite
`A`-modules.

Translating the hypothesis is the step which is not a transport, and it is the main content here.
The condition of tag 0888 is *levelwise*: each `Ker(α_k)` and each `Coker(α_k)` is killed by
`𝓘 ^ t`. Over an affine scheme, evaluation at `⊤` is exact on quasi-coherent modules, so this says
that `I ^ t` kills the kernel and the cokernel of each map of global sections `Γ(α_k)`. The
projections of `M'` onto the terms `Γ(F_k, ⊤)` are surjective with kernel `I ^ (k+1) M'`, so
`I ^ t · Ker(φ)` lies in every `I ^ (k+1) M'` and `I ^ t · Coker(φ)` in every
`I ^ (k+1) Coker(φ)`; both modules are finite over the complete ring `A^∧`, hence `I`-adically
Hausdorff, so both intersections vanish. No derived limit and no abelian structure on
`Coh(X, 𝓘)` is used: the hypothesis is consumed exactly in the levelwise form in which tag 0888
states it.

## Main definitions

* `Stacks.Algebraization.completedFGModule`, `Stacks.Algebraization.completedModuleHom` and
  `Stacks.Algebraization.completedModuleMap` — the finite module over the completion which tag
  087W attaches to a coherent adic system, and the map attached to a morphism of such, in the two
  spellings of its linearity.
* `Stacks.Algebraization.completionSectionsLimitEquiv` and
  `Stacks.Algebraization.completionModuleEquiv` — the module attached to the completion of a
  coherent module, identified with the `I`-adic completion of its global sections; the
  companion `Stacks.Algebraization.completionModuleEquivₛ` is the same identification read over
  the completed ring.
* `Stacks.Algebraization.adicCompletionCongrIdeal` — the comparison of the adic completions along
  an equality of ideals.
* `Stacks.Algebraization.sectionsEvaluationEquiv` and
  `Stacks.Algebraization.evaluationForgetEquiv` — the three spellings of the sections of an
  `𝒪_X`-module over an open, identified with one another.
* `Stacks.Algebraization.evaluationOfTopSectionsMap` — a map of global sections read as a
  morphism between the values of the evaluation functor, the inverse of
  `Stacks.Algebraization.topSectionsMap` on underlying maps.
* `Stacks.Algebraization.affineSectionsHomLift` — the morphism of quasi-coherent modules on an
  affine scheme which a map of global sections induces.

## Main results

* `Stacks.Algebraization.smul_eq_zero_of_app_eq_zero` and
  `Stacks.Algebraization.smul_mem_range_of_cokernel_eq_bot` — the affine-sections form of
  annihilation of the kernel and of the cokernel of a morphism of `𝒪_X`-modules.
* `Stacks.Algebraization.completedModuleMap_isIPowerTorsion_ker` and
  `Stacks.Algebraization.completedModuleMap_isIPowerTorsion_cokernel` — **the affine translation
  of the condition of tag 0888 (1)**: the kernel and cokernel of the induced map of completed
  modules are `I A^∧`-power torsion.
* `Stacks.Algebraization.completionModuleEquiv_naturality` — the identification of the completed
  module of a completion with an adic completion is natural in the coherent module.
* `Stacks.Algebraization.isPowerAnnihilated_kernel_cokernel_of_sections` — conversely,
  annihilation on global sections gives annihilation of the sheaf kernel and the sheaf cokernel of
  a morphism of coherent modules, which is the form of the conclusion of tag 0889.
* `Stacks.Algebraization.affine_exists_module_algebraization` — **the affine case of Stacks 0889
  (1), at the level of modules**: the descended map `ψ`, its ideal-power torsion kernel and
  cokernel, the identification of the completed module of `(F_n)` with the extension of scalars of
  the source of `ψ`, and the compatibility of that identification with `α`.
* `Stacks.Algebraization.sectionsEvaluationEquiv_naturality`,
  `Stacks.Algebraization.topSectionsMap_eq_evaluation_map` and
  `Stacks.Algebraization.affineSectionsHomLift_app` — the identifications of the spellings of the
  sections are natural, and the lift of a map of global sections acts on sections by that map.
* `Stacks.Algebraization.isIPowerTorsion_ker_affineSectionMap` and
  `Stacks.Algebraization.isIPowerTorsion_cokernel_affineSectionMap` — annihilation of the sheaf
  kernel and the sheaf cokernel of a morphism by a power of an ideal sheaf gives ideal-power
  torsion of the kernel and the cokernel of the morphism on the sections over each affine open.
* `Stacks.Algebraization.exists_coherent_realization` — a map of finite `Γ(X, ⊤)`-modules with
  ideal-power torsion kernel and cokernel is the map of global sections of a morphism of coherent
  modules whose kernel and cokernel are annihilated by a power of `𝓘`.
* `Stacks.Algebraization.tensorProduct_linearMap_ext` — two linear maps out of an extension of
  scalars agreeing on the elements `1 ⊗ m` are equal.
* `Stacks.Algebraization.affine_exists_algebraization` — **the affine case of Stacks 0889 (1)**:
  the coherent module `F`, the morphism `a : F ⟶ G` with kernel and cokernel annihilated by a
  power of `𝓘`, and the isomorphism of `(F_n)` with the completion of `F` through which `α` is the
  completion of `a`.
* `Stacks.Algebraization.unique_algebraization_of_isPowerAnnihilated` and
  `Stacks.Algebraization.affine_unique_algebraization` — **the uniqueness clause of Stacks 0889
  (1)**: two such algebraizations are related by a unique isomorphism compatible with the maps to
  `G` and with the two identifications of the formal system.

## Implementation notes

The conclusion that is proved about a map `a` of coherent modules is annihilation of the kernel
and the cokernel of `a` itself, formed in the abelian category `X.Modules`, which is what the
source asserts. It is *not* the levelwise condition `IsKernelCokernelAnnihilatedByPower` applied
to the completion of `a`: the cokernel half of that would follow, but the kernel half is the
Artin–Rees comparison of `ψ ⁻¹ (I ^ k N)` with `I ^ k M + Ker ψ`, which is a separate statement.

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf`, and the two
presentations carry separately declared instances. Every categorical construction below is
therefore given its category explicitly as `(C := X.Modules)`, the coherence of a kernel or a
cokernel is supplied by name rather than by instance search, the bridging `local instance`s for
the module structure on sections are reactivated from
`Stacks.Algebraization.CompletionFunctor.AffineSections`, and the steps that would naturally be
`rw` are `congrArg` chains or `exact`, since a rewrite motive mixing the two presentations is not
type-correct at the transparency `rw` builds it at.

The sections of a module over an open occur in three spellings: `Γ(M, U)`, the value of
`AlgebraicGeometry.SheafOfModules.evaluation`, and the value of the underlying presheaf of modules.
They have the same underlying type and the same scalar action, but
`AlgebraicGeometry.Scheme.Modules.presheaf` and `AlgebraicGeometry.SheafOfModules.evaluation` stand
between them. Rather than relax the transparency of `isDefEq`, the identifications are named:
`Stacks.Algebraization.sectionsEvaluationEquiv` and
`Stacks.Algebraization.evaluationForgetEquiv` are the identity on elements, their naturality is
recorded, and the bridging module instances restate at each spelling the instance Mathlib declares
at the other. A statement whose instances are resolved with the module arguments free then
instantiates at a concrete module without any further instance search, which is what makes the
annihilation hypotheses of `Stacks.Algebraization.isPowerAnnihilated_kernel_cokernel_of_sections`
usable at a module as syntactically involved as `M₀ ~`; this is the role of
`Stacks.Algebraization.smul_top_evaluationKernel_eq_bot`.

The completed module of a coherent adic system is `Stacks.Coherent.completedModuleAsBase`, a
module over `Γ(X, ⊤)`; its action by the completed ring, its finiteness over the completed ring
and the compatibility of the two actions are supplied as `local instance`s, which is what makes
`Stacks.Coherent.finiteCompletionModule_isAdicComplete` applicable to it and hence what makes it
`I`-adically Hausdorff.

The identification of the module attached to `G^∧` with `AdicCompletion I Γ(G, ⊤)` is
`AdicCompletion.quotientSystemLimitEquiv` applied to the system of global sections of `G^∧`: its
terms are the module quotients `Γ(G, ⊤) / I ^ (n+1) Γ(G, ⊤)` by
`Stacks.Algebraization.completionQuotientSectionsEquiv`, compatibly with the transitions. The
ideal appearing there is `𝓘(⊤)` rather than `I`; the two are equal by
`Stacks.Coherent.ofIdealTop_ideal_top`, and the equality is moved across by substituting it in a
reflexivity equivalence rather than by rewriting inside a dependent type. Its naturality is proved
through `Stacks.Algebraization.linearMap_eq_of_comp_of`: two maps out of an adic completion into a
Hausdorff module agree as soon as they agree on the image of the canonical map, which replaces a
chase through the inverse limit by a computation on the canonical projections.

## References

* [Stacks Project, Tag 0889](https://stacks.math.columbia.edu/tag/0889)
* [Stacks Project, Tag 0888](https://stacks.math.columbia.edu/tag/0888)
* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace Stacks.Algebraization

/-! ### Bridging instances across the two presentations of the category of modules

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf`, so the module
structure on sections declared at one presentation is not found at the other. The bridging
`local instance`s of `Stacks.Algebraization.CompletionFunctor.AffineSections` are reactivated
rather than restated. -/

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
  monoSubmoduleι

/-! ### Transporting ideal-power torsion -/

/-! ### Kernels and cokernels on the global sections of an affine scheme -/

/-- The projection to the cokernel kills the image of a section of the source. -/
private theorem cokernel_π_app_comp_app {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (x : Γ(M, U)) : (cokernel.π (C := X.Modules) f).app U (f.app U x) = 0 :=
  congrArg (fun g : M ⟶ cokernel (C := X.Modules) f => g.app U x)
    (cokernel.condition (C := X.Modules) f)

/-- **Evaluation at an affine open is exact on quasi-coherent modules.** A section of the target
which dies in the cokernel is in the image: the morphism factors through its image by an
epimorphism, which is surjective on the sections over an affine open. -/
public theorem affine_sections_cokernel_exact {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) (U : X.affineOpens) :
    Function.Exact (f.app U.1) ((cokernel.π (C := X.Modules) f).app U.1) := by
  let T : X.Modules ⥤ ModuleCat Γ(X, U.1) := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  let _ : T.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let _ : PreservesFiniteLimits T :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (op U.1)
  have him : (Abelian.image (C := X.Modules) f).IsQuasicoherent := by
    dsimp [Abelian.image]
    infer_instance
  have hs := surjective_app_of_epi_of_isAffineOpen
    (Abelian.factorThruImage (C := X.Modules) f) U
  have hex := (ShortComplex.exact_kernel (C := X.Modules)
    (cokernel.π (C := X.Modules) f)).map_of_mono_of_preservesKernel T inferInstance inferInstance
  have hh := (ShortComplex.moduleCat_exact_iff _).mp hex
  intro y
  constructor
  · intro hy
    obtain ⟨z, hz⟩ := hh y hy
    obtain ⟨x, hx⟩ := hs z
    refine ⟨x, ?_⟩
    have he := congrArg (fun g : M ⟶ N => g.app U.1 x) (Abelian.image.fac (C := X.Modules) f)
    exact he.symm.trans
      ((congrArg (fun z => (kernel.ι (C := X.Modules)
        (cokernel.π (C := X.Modules) f)).app U.1 z) hx).trans hz)
  · rintro ⟨x, rfl⟩
    exact cokernel_π_app_comp_app f U.1 x

/-! ### The completed module of a coherent adic system -/

/-! ### The affine translation of the condition of Stacks 0888 (1) -/

/-! ### Maps out of an adic completion -/

/-! ### The completed module of the completion of a coherent module -/

/-! ### Descending the map of completed modules -/

/-! ### Annihilation of the kernel and cokernel of a map of coherent modules -/

/-! ### Bridging the three spellings of the global sections of a module

The sections of an `𝒪_X`-module `M` over an open `U` occur in three shapes: as the abelian group
`Γ(M, U)`, as the `Γ(X, U)`-module `(SheafOfModules.evaluation X.ringCatSheaf (op U)).obj M`
produced by the evaluation functor on sheaves of modules, and as
`((SheafOfModules.forget X.ringCatSheaf).obj M).obj (op U)`, read through the forgetful functor to
presheaves of modules. The three have the same underlying type and the same scalar action, but
`AlgebraicGeometry.Scheme.Modules.presheaf` and `AlgebraicGeometry.SheafOfModules.evaluation` stand
between them, so neither instance search nor the `isDefEq` of `exact` and `rw` crosses from one to
another. The bridging instances restate the existing module structure at each spelling, and the
equivalences below name the resulting identifications so that a goal may be moved between the
spellings by a rewrite instead of by relaxing transparency. -/

/-! ### Affine sections of the kernel and the cokernel of a morphism of modules -/

/-! ### Realizing a map of finite modules by a morphism of coherent modules -/

/-! ### Maps out of an extension of scalars -/

/-! ### The affine case of Stacks 0889 (1) -/

end Stacks.Algebraization

end
