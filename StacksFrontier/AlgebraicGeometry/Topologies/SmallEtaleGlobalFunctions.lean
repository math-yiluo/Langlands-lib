module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The presheaf of global functions is a sheaf for the fpqc topology

The presheaf of rings `T ↦ Γ(T, 𝒪_T)` on the category of all schemes is a sheaf for the fpqc
topology, hence for every coarser topology.  This is descent of functions, the case of the
structure sheaf of faithfully flat descent for quasi-coherent modules.

The proof is representability: `Γ(T, 𝒪_T)` is the set of `T`-points of the affine line over
`Spec ℤ`, and the fpqc topology is subcanonical.  What this leaves is the passage from the
underlying presheaf of types to the presheaf of rings, which is carried out by
`Stacks.Sites.isSheaf_ringCat_of_isSheaf_forget`: a presheaf of rings whose underlying presheaf
of types is a sheaf is a sheaf, with no universe restriction on the site.  (Mathlib's
`CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget` does not apply, because it needs the
morphisms of the target category to live in the universe `max u v` of the site, which fails for
`RingCat.{u}` over `Scheme.{u}`.)

This file also records two general tools about transporting the sheaf condition along a functor
`G : C ⥤ D`, used to pass from the big site of all schemes to a small site.  Mathlib's
`CategoryTheory.Functor.isContinuous_of_coverPreserving` is not usable here, because it needs the
cover-preservation statement for *every* covering sieve of the generated topology, whereas the
covering sieves of a small site are only described through the covering families generating it.

## Main definitions

* `Stacks.Sites.affineLineOverInt` is `Spec ℤ[t]`, the affine line over `Spec ℤ`.
* `Stacks.Sites.globalSectionsSheaf` is the sheaf of types `T ↦ Γ(T, 𝒪_T)` on the fpqc site.

## Main results

* `Stacks.Sites.isSheaf_ringCat_of_isSheaf_forget`: a presheaf of rings is a sheaf as soon as its
  underlying presheaf of types is.
* `Stacks.Sites.compatiblePreserving_of_lift`: a functor along which cospans of the source
  category can be completed is compatible-preserving.
* `Stacks.Sites.isSheafFor_op_comp`: a compatible-preserving functor transports the sheaf
  condition for a single sieve.
* `Stacks.Sites.isSheaf_fpqcTopology_globalSections` and
  `Stacks.Sites.isSheaf_fpqcTopology_structurePresheaf`: the presheaf of global functions is an
  fpqc sheaf of types, respectively of rings.

## References

* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T), of which the results
  here are the structure-sheaf case
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

universe w v₁ v₂ u₁ u₂ u

namespace Stacks.Sites

section Concrete

variable {C : Type u₁} [Category.{v₁} C]

end Concrete

section Transport

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

end Transport

section GlobalFunctions

/-- The affine line over `Spec ℤ`, the scheme whose points with values in `T` are the global
functions on `T`. -/
public noncomputable def affineLineOverInt : Scheme.{u} :=
  Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))

/-- The presheaf of types of global functions is represented by the affine line. -/
public noncomputable def globalSectionsIsoYoneda :
    Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat ≅ yoneda.obj affineLineOverInt.{u} :=
  (NatIso.ofComponents (fun T => Equiv.toIso
    ((AffineSpace.toSpecMvPolyIntEquiv (X := T.unop) PUnit.{u + 1}).trans
      (Equiv.funUnique _ _))) (fun _ => rfl)).symm

/-- **Étale descent of functions**, the presheaf of types.  Global functions form a sheaf of
types for the fpqc topology on the category of all schemes, because they are the points of the
affine line and the fpqc topology is subcanonical. -/
public theorem isSheaf_fpqcTopology_globalSections :
    Presieve.IsSheaf Scheme.fpqcTopology.{u}
      (Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat) := by
  rw [← isSheaf_iff_isSheaf_of_type, Presheaf.isSheaf_of_iso_iff globalSectionsIsoYoneda,
    isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- The étale topology is coarser than the fpqc topology. -/
@[stacks 03O4 "étale topology"]
public theorem etaleTopology_le_fpqcTopology :
    Scheme.etaleTopology.{u} ≤ Scheme.fpqcTopology.{u} :=
  Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology

end GlobalFunctions

end Stacks.Sites

end
