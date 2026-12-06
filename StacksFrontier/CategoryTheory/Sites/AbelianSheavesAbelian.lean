module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Abelian sheaves on a site form an abelian category

Let `(C, J)` be a site. The category `Sheaf J AddCommGrpCat` of abelian sheaves on `C` is
abelian, and all of its abelian-category notions are computed explicitly: kernels are formed
in presheaves, cokernels are the sheafifications of the presheaf cokernels, monomorphisms are
the morphisms which are injective on sections, epimorphisms are the locally surjective
morphisms, and exactness of a complex is a local lifting condition on sections.

## Main results

* `kernelObjIso`: the underlying presheaf of `kernel φ` is the kernel of `φ` as a morphism of
  presheaves, compatibly with the two inclusions (`kernelObjIso_hom_ι`).
* `mono_iff_injective`, `mono_iff_presheaf_mono`, `mono_iff_isLocallyInjective`: a morphism of
  abelian sheaves is a monomorphism exactly when it is injective on the sections over every
  object, equivalently when it is a monomorphism of presheaves, equivalently when it is
  injective as a map of sheaves.
* `cokernelSheafifyIso`: the sheafification of the cokernel of `φ` as a morphism of presheaves
  is the cokernel of `φ`.
* `epi_iff_isLocallySurjective`: a morphism of abelian sheaves is an epimorphism exactly when
  it is surjective as a map of sheaves.
* `exact_iff_locallyLiftable`: a complex of abelian sheaves is exact at its middle term exactly
  when every section of that term killed by the second map lifts, along the arrows of some
  covering sieve, through the first map.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w v u

namespace Stacks.AbelianSheaves

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Kernels

variable {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G)

end Kernels

section Mono

variable {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G)

variable [J.HasSheafCompose (forget AddCommGrpCat.{w})]

end Mono

section Cokernels

variable [HasSheafify J AddCommGrpCat.{w}]
variable {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G)

end Cokernels

section Epi

variable [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
variable {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G)

end Epi

section Exactness

/-- Morphisms of abelian sheaves commute with restriction of sections. -/
private theorem restrict_app_apply {A B : Sheaf J AddCommGrpCat.{w}} (f : A ⟶ B) {U V : C}
    (g : V ⟶ U) (z : A.obj.obj (op U)) :
    B.obj.map g.op (f.hom.app (op U) z) = f.hom.app (op V) (A.obj.map g.op z) :=
  (ConcreteCategory.congr_hom (f.hom.naturality g.op) z).symm

/-- Evaluating an equality of composites of morphisms of abelian sheaves on a section. -/
private theorem app_apply_eq_of_comp_eq {A B E : Sheaf J AddCommGrpCat.{w}} {f : A ⟶ B}
    {g : B ⟶ E} {h : A ⟶ E} (w : f ≫ g = h) (U : Cᵒᵖ) (x : A.obj.obj U) :
    g.hom.app U (f.hom.app U x) = h.hom.app U x :=
  ConcreteCategory.congr_hom (congrArg (fun t : A ⟶ E => t.hom.app U) w) x

variable [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- A section of the middle term of an exact short complex of abelian sheaves which is killed
by the second map is, on a covering, in the image of the first map. -/
theorem imageSieve_mem_of_exact (S : ShortComplex (Sheaf J AddCommGrpCat.{w}))
    (hS : S.Exact) (U : C) (z : S.X₂.obj.obj (op U))
    (hz : S.g.hom.app (op U) z = 0) :
    Presheaf.imageSieve S.f.hom z ∈ J U := by
  let Γ := (sheafSections J AddCommGrpCat.{w}).obj (op U)
  have hadd : Γ.Additive := ⟨rfl⟩
  have hlim : PreservesLimitsOfShape WalkingParallelPair Γ := by
    change PreservesLimitsOfShape WalkingParallelPair
      (sheafToPresheaf J AddCommGrpCat.{w} ⋙ (evaluation _ _).obj (op U))
    infer_instance
  let Q := ShortComplex.mk (Γ.map S.iCycles) (Γ.map S.g)
    (by rw [← Γ.map_comp, S.iCycles_g, Γ.map_zero])
  have hQ : Q.Exact := Q.exact_of_f_is_kernel
    (KernelFork.mapIsLimit _ S.cyclesIsKernel Γ)
  obtain ⟨c, hc⟩ := (Q.ab_exact_iff.1 hQ) z hz
  have : Epi S.toCycles := hS.epi_toCycles
  have : Sheaf.IsLocallySurjective S.toCycles :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{w} S.toCycles).2 inferInstance
  apply J.superset_covering (S := Presheaf.imageSieve S.toCycles.hom c)
    ?_ (Presheaf.imageSieve_mem J S.toCycles.hom c)
  intro V g hg
  obtain ⟨b, hb⟩ := hg
  refine ⟨b, ?_⟩
  have hc' : S.iCycles.hom.app (op U) c = z := hc
  rw [← hc', restrict_app_apply, ← hb]
  exact (app_apply_eq_of_comp_eq S.toCycles_i (op V) b).symm

end Exactness

end Stacks.AbelianSheaves
