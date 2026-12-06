module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.RegularCategory.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Abelian Categories -/

@[expose] public section

/-! ### Ported from mathlib#41769

**Everything below is temporary and is expected to be deleted.** It is the
`Abelian/Basic` part of mathlib#41769 (mckoen, `feat(CategoryTheory/Abelian/Subobject):
correspondence theorem for subobjects in abelian categories`, open as of 2026-09-11), ported
with the upstream names, statements and proofs: the comparison of a monomorphism with the
kernel of its cokernel (and dually), and the pullback of a monomorphism as a kernel. Delete
everything below this header once the pin includes that pull request; every name then
resolves to the mathlib declaration. -/

namespace CategoryTheory.Abelian

open Limits

variable {C : Type*} [Category* C] [Abelian C]

section

variable {X Y : C} (f : X ⟶ Y)

@[simp]
lemma comp_inv_factorThruCoimage [Epi f] :
    f ≫ inv (Abelian.factorThruCoimage f) = cokernel.π (kernel.ι f) := by
  rw [← cancel_mono (Abelian.factorThruCoimage f)]
  simp

end

/-- If `f : X ⟶ Y` is an epimorphism in an abelian category, then `Y ≅ cokernel (kernel.ι f)`.
Ported from mathlib#41769; delete when the pin includes it. -/
noncomputable def isoCokernelKernel {X Y : C} (f : X ⟶ Y) [Epi f] :
    Y ≅ cokernel (kernel.ι f) :=
  IsColimit.coconePointUniqueUpToIso
    (t := CokernelCofork.ofπ (cokernel.π (kernel.ι f)) (cokernel.condition (kernel.ι f)))
    (epiIsCokernelOfKernel
      (KernelFork.ofι (kernel.ι f) (kernel.condition f)) (kernelIsKernel f))
    (cokernelIsCokernel (kernel.ι f))

section PullbackKernel

variable {P X' Y' Z : C} {fst : P ⟶ X'} {snd : P ⟶ Y'} {i : X' ⟶ Z} {j : Y' ⟶ Z}

end PullbackKernel

end CategoryTheory.Abelian

/-! ### Ported from mathlib#41424

**Everything in this section is temporary and is expected to be deleted.** It is the
`Abelian/Basic` part of mathlib#41424 (mckoen, `feat(CategoryTheory/Abelian): subobjects in an
abelian category form a modular lattice`, stacked on #41769, open as of 2026-09-15), ported with
the upstream name and statement. The proof is in term mode rather than upstream's tactic block,
whose goal `MorphismProperty.regularEpi C g` is not type-correct at implicit transparency. Delete
it once the pin includes that pull request; the name then resolves to the mathlib declaration. -/

namespace CategoryTheory.Abelian

open Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- An abelian category is regular: every epimorphism is regular, and epimorphisms are stable
under pullback. Ported from mathlib#41424; delete when the pin includes it. -/
instance (priority := 100) abelianRegular : Regular C where
  hasCoequalizer_of_isKernelPair := inferInstance
  regularEpiIsStableUnderBaseChange := .mk' fun _ _ _ f g _ hg ↦
    have := (MorphismProperty.regularEpi_iff g).1 hg
    (MorphismProperty.regularEpi_iff _).2 (IsRegularEpiCategory.regularEpiOfEpi (pullback.fst f g))

end CategoryTheory.Abelian
