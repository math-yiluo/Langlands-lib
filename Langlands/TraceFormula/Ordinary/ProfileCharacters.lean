import Langlands.TraceFormula.Ordinary.FiniteProfiles

/-! # Infinitesimal characters detected by compact profiles -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.Ordinary.TraceTerm

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
    (T : TraceTerm.{0,0} (normOneSubgroup F G)) (D : TestCompacts F G) (b : D.ordinary.Bound)

local notation "pr" => canonicalNormOneProjection hG
local notation "X" => profileAtLevel (T.ρ.comp pr) (fun g => T.isometry (pr g)) D.K b.level b.coeff

/-- Infinitesimal characters at the given radius with a nonzero vector of the
specified profile and level in some isotypic part of the term. -/
def profileCharacters (C : ArchCartanFrame F G hs) (t : ℝ) :
    Set (CanonicalInfinitesimalCharacter F G hs) :=
  {ν | infinitesimalRadius F G hs C ν = t ∧
    ∃ i : T.Part, (T.classOf i).HasInfinitesimal hG ν ∧ i.val ⊓ X ≠ ⊥}

private theorem profileSpace_le (s : Set (UnitaryClass.{0,0} (normOneSubgroup F G)))
    (W : Submodule ℂ T.E) [FiniteDimensional ℂ W]
    (hW : ∀ i : T.parts s, i.val.val ⊓ X ≤ W) : T.profileSpace hG s D b ≤ W := by
  let S := Set.range fun i : T.parts s => i.val.val
  have hclosed : ∀ V ∈ S, IsClosed (V : Set T.E) := by
    rintro _ ⟨i, rfl⟩
    change IsClosed (i.val.val : Set T.E)
    rw [← T.part_model i.val]
    exact Submodule.isClosed_topologicalClosure _
  have hle : ∀ V ∈ S, V ⊓ X ≤ W := by
    rintro _ ⟨i, rfl⟩
    exact hW i
  have hsum := inf_closure_sSup_of_finite S hclosed X W hle (by
    rintro _ ⟨i, rfl⟩ _
    exact starProjection_mem_profileAtLevel _ _ _ _ _ _ (fun g => invariant_part i.val (pr g)))
  change (sSup S).topologicalClosure ⊓ X ≤ W
  rw [hsum]
  exact iSup_le fun i => hle i.val i.property

variable (C : ArchCartanFrame F G hs) (t : ℝ)

theorem profileSpace_finite_of_characters
    (h : (T.profileCharacters hG D b C t).Finite)
    (hf : ∀ ν ∈ T.profileCharacters hG D b C t,
      FiniteDimensional ℂ (T.profileSpace hG {π | π.HasInfinitesimal hG ν} D b)) :
    FiniteDimensional ℂ (T.profileSpace hG (radiusSet hG C t) D b) := by
  let S := T.profileCharacters hG D b C t
  let Y := fun ν : S => T.profileSpace hG {π | π.HasInfinitesimal hG ν.val} D b
  let _ : Finite S := h.to_subtype
  let _ : ∀ ν, FiniteDimensional ℂ (Y ν) := fun ν => hf _ ν.property
  let _ : FiniteDimensional ℂ ↥(⨆ ν, Y ν) := Submodule.finiteDimensional_iSup Y
  refine Submodule.finiteDimensional_of_le (T.profileSpace_le hG D b _ (⨆ ν, Y ν) ?_)
  intro i
  by_cases hi : i.val.val ⊓ X = ⊥
  · exact hi.le.trans bot_le
  obtain ⟨ν, hν, hr⟩ := i.property
  refine le_iSup_of_le (⟨ν, hr, i.val, hν, hi⟩ : S) (inf_le_inf_right _ ?_)
  exact (le_iSup (fun j : T.parts {π | π.HasInfinitesimal hG ν} => j.val.val)
    ⟨i.val, hν⟩).trans (Submodule.le_topologicalClosure _)

theorem finiteProfiles_radius (hc : ∀ b, (T.profileCharacters hG D b C t).Finite)
    (hf : ∀ ν : CanonicalInfinitesimalCharacter F G hs,
      T.FiniteProfiles hG {π | π.HasInfinitesimal hG ν} D) :
    T.FiniteProfiles hG (radiusSet hG C t) D :=
  fun a => T.profileSpace_finite_of_characters hG D a C t (hc a) (fun ν _ => hf ν a)

end Langlands.TraceFormula.Ordinary.TraceTerm
