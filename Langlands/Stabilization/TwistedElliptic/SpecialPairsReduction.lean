import Langlands.Stabilization.TwistedElliptic.SpecialPairsSteps

/-! # Reduction of the functoriality of special point comparisons -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

namespace TorusResolution

variable {F : Type u} [Field F] [NumberField F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
  {e : Geom G → Geom H}

/-- Two canonical comparisons for the same map agree pointwise. -/
theorem canonical_apply_eq {C C' : R.ClassH0 ≃ₜ* S.ClassH0} (h : R.Canonical S e C)
    (h' : R.Canonical S e C') (z : R.ClassH0) : C z = C' z :=
  congrArg (fun f : R.ClassH0 ≃ₜ* S.ClassH0 => f z) (R.canonical_unique S h h')

/-- Being canonical depends only on the underlying map. -/
theorem canonical_congr {C C' : R.ClassH0 ≃ₜ* S.ClassH0} (hC : ∀ z, C z = C' z)
    (h : R.Canonical S e C) : R.Canonical S e C' :=
  ⟨h.1, fun A => ⟨(h.2 A).1, fun B => ⟨((h.2 A).2 B).1, fun φ hp z =>
    (((h.2 A).2 B).2 φ hp z).trans (hC z)⟩⟩⟩

end TorusResolution

namespace SpecialData

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}

/-- A special point is identified with itself by the unit. -/
theorem identifies_one (X : SpecialData D) : D.Identifies X.point X.point 1 := by
  obtain ⟨A, hA, hs⟩ := X.special
  refine ⟨?_, A, A, hA, hA, hs, hs, fun σ => ?_⟩
  · rw [Endoscopy.TwistedSpace.conj, inv_one, Endoscopy.TwistedSpace.one_left,
      Endoscopy.TwistedSpace.right_one]
  · simp

end SpecialData

set_option maxHeartbeats 8000000 in
open SpecialData in
/-- The five inputs of `SpecialPairsSteps` imply `SpecialPairsStatement`. -/
theorem specialPairsReduction : SpecialPairsReductionStatement.{u} := by
  intro hI hC hP hE hK F _ _ G hG θ L D X
  -- Specialize the inputs to `D`.
  replace hI := hI hG D
  replace hC := hC hG D
  replace hP := hP hG D
  replace hE := hE hG D
  replace hK := hK hG D
  -- A canonical comparison for the unit, which is the identity pointwise.
  have hid : ∀ X : SpecialData D, ∃ C : X.R.ClassH0 ≃ₜ* X.R.ClassH0,
      X.R.Canonical X.R (fun g => 1⁻¹ * g * 1) C ∧ ∀ z, C z = z := by
    intro X
    obtain ⟨C, hc⟩ := hC X X 1 X.identifies_one
    have ht : X.Transports X 1 C := ⟨X.identifies_one, hc⟩
    have h2 := hP X X X 1 1 C C ht ht
    have e : (fun g : Geom L.group => (1 * 1 : Geom L.group)⁻¹ * g * (1 * 1)) =
        fun g => 1⁻¹ * g * 1 := by
      funext g
      simp
    rw [e] at h2
    exact ⟨C, hc, fun z => C.injective (TorusResolution.canonical_apply_eq h2 hc z)⟩
  refine ⟨?_, fun Y y => ⟨fun h => ?_, fun C hc => ⟨hE X Y y hc.1, hK X Y y C hc,
    ?_, fun Z z C' hc' => ⟨(hI X Y Z y z hc.1).2 hc'.1, hP X Y Z y z C C' hc hc'⟩⟩⟩⟩
  · -- The identity law.
    obtain ⟨C, hc, hz⟩ := hid X
    exact ⟨X.identifies_one, TorusResolution.canonical_congr hz hc⟩
  · obtain ⟨C, hc⟩ := hC X Y y h
    exact ⟨C, h, hc⟩
  · -- The inverse law.
    have hyx := (hI X Y X y y hc.1).1
    obtain ⟨C', hc'⟩ := hC Y X y⁻¹ hyx
    have h2 := hP X Y X y y⁻¹ C C' hc ⟨hyx, hc'⟩
    have e : (fun g : Geom L.group => (y * y⁻¹)⁻¹ * g * (y * y⁻¹)) =
        fun g => 1⁻¹ * g * 1 := by
      funext g
      simp
    rw [e] at h2
    obtain ⟨C₀, hc₀, hz⟩ := hid X
    have hcc : ∀ w, C' (C w) = w := fun w =>
      (TorusResolution.canonical_apply_eq h2 hc₀ w).trans (hz w)
    refine ⟨hyx, TorusResolution.canonical_congr (fun z => ?_) hc'⟩
    obtain ⟨w, rfl⟩ := C.surjective z
    exact (hcc w).trans (C.symm_apply_apply w).symm

end Langlands.Stabilization.TwistedElliptic
