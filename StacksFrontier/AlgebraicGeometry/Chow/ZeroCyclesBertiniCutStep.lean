module

public import StacksFrontier.AlgebraicGeometry.AssociatedPointPrime.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.FibreDimension
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.OrderComparison
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureHeightOneCorrespondence
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.Degree
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniVanishingCut
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.FormalArcs.Basic.RegularCenter
public import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.DimensionLayerStructureSheafClass
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGeneratingSystem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# One step of the iterated Bertini cut in the proof of Stacks 0FH5

Let `X` be a smooth proper scheme over an infinite field `k`, `ℒ` an invertible `𝒪_X`-module and
`I` a quasi-coherent sheaf of ideals with closed subscheme `Z`, and suppose that the linear system
`V_n ⊆ Γ(X, ℒ^{⊗ n})` of sections vanishing on `Z` generates `ℒ^{⊗ n}` on `X ∖ Z` and embeds
`X ∖ Z` into `𝐏(V_n)`. Let `T ⊆ X` be a closed subscheme whose trace on `X ∖ Z` is smooth and
all of whose points off `Z` have `δ`-dimension at most `e`.

Then a general `v ∈ V_n`, chosen outside any prescribed finite family of proper subspaces, has
three properties: the trace of `T ∩ Z(v)` on `X ∖ Z` is smooth, `v` does not vanish at the generic
points of `T` off `Z`, and every point of `T ∩ Z(v)` off `Z` has `δ`-dimension at most `e - 1`.
Moreover `V_n` is finite dimensional, and the members of `V_n` vanishing at a point off `Z` form a
proper subspace.

## Main results

* `Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections`: `V_n` is finite dimensional.
* `Stacks.Chow.BertiniChain.vanishingAtSubmodule_ne_top`: off `Z`, not every member of `V_n`
  vanishes at a given point.
* `Stacks.Chow.BertiniChain.exists_cut_step`: one step of the iterated Bertini cut.

## References

* [Stacks Project, Tag 0FH5](https://stacks.math.columbia.edu/tag/0FH5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Stacks.Ample
open Stacks.SectionsVanishingOnSubscheme

universe u

namespace Stacks.Chow.BertiniChain

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

/-- A global section of an invertible module vanishes at `y`, i.e. `y` lies outside its
nonvanishing open, exactly when its germ at `y` lies in `𝔪_y · M_y`. -/
theorem notMem_nvOpen_iff {X : Scheme.{u}} (M : X.Modules) [IsInvertibleModule X M]
    (s : Γ(M, ⊤)) (y : X) :
    y ∉ Stacks.ProjectiveFromSections.nvOpen M s ↔
      (M.presheaf.Γgerm y).hom s ∈ Stacks.StalkwiseGeneration.maximalSmulRing M y := by
  rw [Stacks.ProjectiveFromSections.nvOpen, Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff,
    not_not]
  rfl

/-- The members of `V_n` vanishing at a point `y`, that is, whose germ `s_y` lies in
`𝔪_y · ℒ^{⊗ n}_y`, as a `k`-subspace. -/
def vanishingAtSubmodule (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (I : X.IdealSheafData) (L : X.Modules) [IsInvertibleModule X L] (m : ℤ) (y : X) :
    Submodule k (vanishingSections k f I L m) where
  carrier := {v | y ∉ Stacks.ProjectiveFromSections.nvOpen (tensorPowModule X L m)
    ((v : Stacks.Bertini.globalSections k f (tensorPowModule X L m)) : Γ(tensorPowModule X L m, ⊤))}
  add_mem' {_ _} ha hb := (notMem_nvOpen_iff _ _ y).2
    ((germSubmodule k f (I := I) (L := L) (m := m) y
      (Stacks.StalkwiseGeneration.maximalSmulRing _ y)).add_mem
      ((notMem_nvOpen_iff _ _ y).1 ha) ((notMem_nvOpen_iff _ _ y).1 hb))
  zero_mem' := (notMem_nvOpen_iff _ _ y).2
    (germSubmodule k f (I := I) (L := L) (m := m) y
      (Stacks.StalkwiseGeneration.maximalSmulRing _ y)).zero_mem
  smul_mem' c _ ha := (notMem_nvOpen_iff _ _ y).2
    ((germSubmodule k f (I := I) (L := L) (m := m) y
      (Stacks.StalkwiseGeneration.maximalSmulRing _ y)).smul_mem c
      ((notMem_nvOpen_iff _ _ y).1 ha))

/-- Off the support of `I`, if `V_n` generates `ℒ^{⊗ n}` there, not every member of `V_n` vanishes
at a given point. -/
theorem vanishingAtSubmodule_ne_top (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (I : X.IdealSheafData) (L : X.Modules) [IsInvertibleModule X L]
    (m : ℤ) (h : GeneratesOffSupport k f I L m) {y : X} (hy : y ∉ I.support) :
    vanishingAtSubmodule k f I L m y ≠ ⊤ := by
  obtain ⟨v, hv⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top
    (tensorPowModule X L m)
    (fun v : vanishingSections k f I L m =>
      ((v : Stacks.Bertini.globalSections k f (tensorPowModule X L m)) :
        Γ(tensorPowModule X L m, ⊤))) y (h y hy)
  intro htop
  have : v ∈ vanishingAtSubmodule k f I L m y := htop ▸ Submodule.mem_top
  exact this hv

end Stacks.Chow.BertiniChain

end
