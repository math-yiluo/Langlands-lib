import Langlands.Stabilization.TwistedElliptic.JointFixed
import Langlands.Stabilization.TwistedElliptic.TranslationElliptic

/-! # The joint fixed torus and ellipticity of matrix translations -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Endoscopy.LocalDuality
open private coordinates_continuous from Langlands.Stabilization.TwistedElliptic.MarkedContinuity
open private cancel_left_commute from Langlands.Stabilization.TwistedElliptic.TranslationElliptic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F} {A : EllipticEndoscopy L}
  {W : Type*} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b b' : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U)

local notation "T₀" => A.E.torus

/-- The subgroup in the full marked torus fixed by the twist and Galois. -/
def jointImage : Subgroup (ComplexGL B.n) := (T₀).jointFixed.map P.fullMark

private theorem constant_coordinate {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (f : Y → ℂˣ) (hf : Continuous f) (n : ℕ) (hn : 0 < n) (h : ∀ x, f x ^ n = 1)
    (x y : Y) : f x = f y := by
  let : NeZero n := ⟨hn.ne'⟩
  have hfin : (Set.range f).Finite := by
    refine (Set.finite_range (fun a : rootsOfUnity n ℂ => a.val)).subset ?_
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨_, (mem_rootsOfUnity _ _).mpr (h z)⟩, rfl⟩
  exact ((isPreconnected_range hf).isDiscrete_iff_subsingleton.mp hfin.isDiscrete)
    (Set.mem_range_self x) (Set.mem_range_self y)

/-- Every connected subset through the identity of the joint image is central. -/
theorem jointImage_central {S : Set (ComplexGL B.n)} (hs : IsPreconnected S) (h1 : 1 ∈ S)
    (hi : S ⊆ (P.jointImage : Set _)) : S ⊆ (center B.toMatrixLGroup : Set _) := by
  have ht (g : S) : ∃ t ∈ (T₀).jointFixed, P.fullMark t = g.val := hi g.property
  choose u hu he using ht
  have hcont : Continuous fun x => P.fullMark (u x) := continuous_subtype_val.congr fun x => (he x).symm
  obtain ⟨p,w,hp⟩ := (P.ambient.model.isDual (T₀).choice).2.2.1
  have hinj := (P.ambient.model.isDual (T₀).choice).1
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hs
  let o : S := ⟨1,h1⟩
  have ho : u o = 1 := hinj ((he o).trans (map_one P.fullMark).symm)
  obtain ⟨n,hn,hpow⟩ := (T₀).jointFixed_exponent A.D.elliptic P.matrixTwist.twist_finite
  intro g hg
  let y : S := ⟨g,hg⟩
  rw [show g = P.fullMark (u y) from (he y).symm]
  apply P.ambient.mem_center (B := B.toMatrixLGroup) T₀
  refine MonoidHom.ext fun x => ?_
  let f := fun z => u z (push (T₀).R.r x)
  have hf : Continuous f := coordinates_continuous hinj p w hp u hcont (push (T₀).R.r x).toAdd
  have h := constant_coordinate f hf n hn (fun z => hpow _ (hu z) x) y o
  unfold f at h
  rw [ho] at h
  exact h

/-- Ellipticity follows once the fixed centre is located in the joint image. -/
theorem elliptic_of_jointImage (E : EndoscopicDatum B b')
    (h : fixedCentre E ⊆ (P.jointImage : Set _)) : E.IsElliptic := by
  have h1 : (1 : ComplexGL B.n) ∈ fixedCentre E :=
    ⟨E.dual.one_mem,fun _ _ => by rw [map_one,one_mul,mul_one]⟩
  exact P.jointImage_central isPreconnected_connectedComponentIn (mem_connectedComponentIn h1)
    ((connectedComponentIn_subset _ _).trans h)

private theorem galois_fixed (t : Points (T₀).R.T)
    (ht : ∀ w, action (T₀).R.T (P.projection w) t = t) :
    t ∈ fixedDual (Adelic.latticeAction (T₀).R.T) := by
  intro σ x
  have ho := (torusAction_open (T₀).choice).preimage
    (show Continuous (fun τ : Gal(AlgebraicClosure F/F) => σ⁻¹ * τ⁻¹) from
      continuous_const.mul continuous_inv)
  obtain ⟨w,hw⟩ := P.dense.exists_mem_open ho ⟨σ⁻¹, by
    simp only [Set.mem_preimage, mul_inv_cancel, SetLike.mem_coe]
    exact one_mem _⟩
  have he : Adelic.latticeAction (T₀).R.T (P.projection w)⁻¹ =
      Adelic.latticeAction (T₀).R.T σ := (MonoidHom.eq_iff _).mpr hw
  rw [← he]
  exact DFunLike.congr_fun (ht w) (ofAdd x)

variable {z : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)}
  (M : FullLift P.projection A.E.torus z) (hP : P.AmbientMarking)
  (hc : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle M)) (D : P.TranslationSection M)

local notation "U₁" => P.translatedDatum M hP hc D

/-- The fixed centre of a translated datum lies in the joint image even when
its dual group and that of the original datum are incomparable. -/
theorem translated_fixedCentre : fixedCentre U₁ ⊆ (P.jointImage : Set _) := by
  intro y hy
  have hd := hy.1
  rw [P.translatedDatum_dual M hP hc D] at hd
  obtain ⟨hB,hs⟩ := P.translatedH_le M hd
  have hf : y ∈ P.fullMark.range := by
    rw [← hP.centralizer]
    refine ⟨hB,Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨a,rfl⟩
    rw [hP.norm]
    exact (P.fixed_full M hP hc D hy _).symm.eq
  obtain ⟨t,rfl⟩ := hf
  have hinj := (P.ambient.model.isDual (T₀).choice).1
  refine ⟨t, ((T₀).mem_jointFixed t).mpr ⟨?_,P.galois_fixed t ?_⟩, rfl⟩
  · have h := cancel_left_commute (P.fixed_full M hP hc D hy M.d) hs.symm
    apply hinj
    exact (hP.twist t).symm.trans (by rw [← h.eq, mul_inv_cancel_right])
  · intro w
    have ht : (P.translatedWeil M w,w) ∈ (U₁).group := by
      rw [P.mem_translatedDatum M hP hc D]
      change P.translatedWeil M w * (P.translatedWeil M w)⁻¹ ∈ P.translatedH M
      rw [mul_inv_cancel]
      exact (P.translatedH M).one_mem
    have h : Commute (P.fullMark t) (P.normalLift w) := cancel_left_commute
      (P.fixed_full M hP hc D hy (M.u w)) (congrArg Prod.fst (hy.2 _ ht))
    apply hinj
    exact (P.normalLift_action hP w t).symm.trans (by rw [← h.eq, mul_inv_cancel_right])

/-- All translations admitting a compatible section are elliptic. -/
theorem translatedDatum_isElliptic : (U₁).IsElliptic :=
  P.elliptic_of_jointImage _ (P.translated_fixedCentre M hP hc D)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
