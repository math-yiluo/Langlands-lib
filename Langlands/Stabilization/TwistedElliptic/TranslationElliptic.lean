import Langlands.Stabilization.TwistedElliptic.TranslatedDatum
import Langlands.Endoscopy.MW.CentralEquivalenceProof

/-! # Ellipticity of translations from a toral datum -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
open private Langlands.Endoscopy.MW.CentralEquivalence.fixedSet from Langlands.Endoscopy.MW.CentralEquivalenceProof
open private lift_iff from Langlands.Stabilization.TwistedElliptic.MarkedBoundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {W : Type*} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b b' : W → ComplexGL B.n} {U : EndoscopicDatum B b}

/-- Elements of the dual kernel centralizing the entire extension. -/
def fixedCentre (D : EndoscopicDatum B b') : Set (ComplexGL B.n) :=
  Langlands.Endoscopy.MW.CentralEquivalence.fixedSet D

/-- To compare the identity components, membership of the translated fixed centre
in the full centralizer of the original twist suffices. -/
private theorem elliptic_of_fixed (D : EndoscopicDatum B b') (he : U.IsElliptic)
    (hc : ∀ y ∈ fixedCentre D, y ∈ B.dual ∧ U.s * y = y * U.s)
    (hg : ∀ y ∈ fixedCentre D, ∀ x ∈ U.group, Commute y x.1) : D.IsElliptic := by
  have h1 : (1 : ComplexGL B.n) ∈ fixedCentre D :=
    ⟨D.dual.one_mem,fun _ _ => by rw [map_one,one_mul,mul_one]⟩
  have h : connectedComponentIn (fixedCentre D) 1 ⊆ (U.dual : Set (ComplexGL B.n)) := by
    change _ ⊆ {g | MonoidHom.inl (ComplexGL B.n) W g ∈ U.group}
    rw [U.dual_eq]
    exact connectedComponentIn_mono _ (fun y hy => hc y hy)
  apply Set.Subset.trans _ he
  change connectedComponentIn (fixedCentre D) 1 ⊆ connectedComponentIn (fixedCentre U) 1
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn h1) ?_
  intro y hy
  refine ⟨h hy,fun x hx => Prod.ext (hg y (connectedComponentIn_subset _ _ hy) x hx).eq ?_⟩
  change (1 : W) * x.2 = x.2 * 1
  rw [one_mul,mul_one]

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F} {A : EllipticEndoscopy L}
  (P : MatrixPairing A.E.torus A.M.group U)
  {z : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)}
  (M : FullLift P.projection A.E.torus z) (hP : P.AmbientMarking)
  (hc : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle M)) (D : P.TranslationSection M)

local notation "U₁" => P.translatedDatum M hP hc D

theorem translatedDatum_dual : (U₁).dual = P.translatedH M := by
  ext y
  exact (P.translatedSection M hP hc D).kernel y

theorem fixed_full {y : ComplexGL B.n} (hy : y ∈ fixedCentre U₁) :
    ∀ t : Points A.E.torus.R.T, Commute y (P.fullMark t) := by
  have hd := hy.1
  rw [P.translatedDatum_dual M hP hc D] at hd
  have hf : y ∈ B.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) := by
    refine ⟨(P.translatedH_le M hd).1,Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro x hx
    have hx' : x ∈ (U₁).dual := by
      rw [P.translatedDatum_dual M hP hc D]
      exact P.mark_le_translatedH M hP hx
    exact (congrArg Prod.fst (hy.2 (x,1) hx')).symm
  rw [hP.centralizer] at hf
  obtain ⟨v,rfl⟩ := hf
  exact fun t => (Commute.all v t).map P.fullMark

private theorem cancel_left_commute {G : Type*} [Group G] {x y z : G}
    (h : Commute x y) (h' : Commute x (y*z)) : Commute x z := by
  have hm := h.inv_right.mul_right h'
  rwa [inv_mul_cancel_left] at hm

/-- If the original dual group lies in the new connected centralizer, the
translated datum inherits ellipticity. -/
theorem translatedDatum_elliptic (hu : U.dual ≤ P.translatedH M) : (U₁).IsElliptic := by
  apply elliptic_of_fixed _ P.elliptic
  · intro y hy
    have hd := hy.1
    rw [P.translatedDatum_dual M hP hc D] at hd
    obtain ⟨hB,hs⟩ := P.translatedH_le M hd
    exact ⟨hB,(cancel_left_commute (P.fixed_full M hP hc D hy M.d) hs.symm).eq.symm⟩
  · rintro y hy ⟨x,w⟩ hx
    have hm : x * (P.normalLift w)⁻¹ ∈ (U₁).dual := by
      rw [P.translatedDatum_dual M hP hc D]
      exact hu ((lift_iff (P.normalLift_spec w).1 x).mp hx)
    have hv : Commute y (x * (P.normalLift w)⁻¹) :=
      congrArg Prod.fst (hy.2 (x * (P.normalLift w)⁻¹,1) hm)
    have ht : (P.translatedWeil M w,w) ∈ (U₁).group := by
      rw [P.mem_translatedDatum M hP hc D]
      change P.translatedWeil M w * (P.translatedWeil M w)⁻¹ ∈ P.translatedH M
      rw [mul_inv_cancel]
      exact (P.translatedH M).one_mem
    have hn : Commute y (P.normalLift w) := cancel_left_commute
      (P.fixed_full M hP hc D hy (M.u w)) (congrArg Prod.fst (hy.2 _ ht))
    have h := hv.mul_right hn
    rw [inv_mul_cancel_right] at h
    exact h

/-- In particular every split translation from a toral reference is elliptic. -/
theorem translatedDatum_elliptic_of_toral (ht : U.dual = P.mark.range) : (U₁).IsElliptic :=
  P.translatedDatum_elliptic M hP hc D (ht.le.trans (P.mark_le_translatedH M hP))

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
