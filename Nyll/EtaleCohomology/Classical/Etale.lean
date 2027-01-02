-- Adapted for Lean 4.35.0 from n-yamaguchi-0729/EtaleCohomology@c89d2c5ce20c8398c2e68c5c159291a934093df9 (Nyll.EtaleCohomology.Classical.Etale).
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.CoefficientSheaves
public import Nyll.EtaleCohomology.Classical.ModuleCohomology
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Module.ULift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Classical étale cohomology with module coefficients

All site and Ext hypotheses are supplied by the existing affine étale comparison
and Grothendieck abelian category instances. The underlying groups are Sheaf.H
on the small étale site.
-/


@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace EtaleCohomology

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- Classical étale cohomology, bundled with its coefficient module. -/
def etaleCohomology (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (n : ℕ) :
    ModuleCat.{u} R :=
  Classical.cohomology.{u + 1, u, u, u, u} F n

/-- Degree-zero étale cohomology is the module of sections over the terminal étale object. -/
def etaleCohomologyZeroEquiv (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    etaleCohomology X R F 0 ≃ₗ[R]
      F.obj.obj (op (⊤_ X.Etale)) :=
  Classical.cohomologyZeroEquiv.{u + 1, u, u, u, u} F
    terminalIsTerminal

end EtaleCohomology
