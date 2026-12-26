import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceSteps
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # The quasi-split realization of the endoscopic group from its group-theoretic inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GeometricRoot

variable {F : Type u} [Field F]

theorem value_add {S : CommGroupScheme (Spec (CommRingCat.of F))} (χ ψ : Ch S)
    (y : Adelic.Points S (AlgebraicClosure F)) :
    value (χ + ψ) y = value χ y * value ψ y := by
  unfold value Lie.characterValue
  rw [← map_mul]
  exact congrArg _ (comp_groupHom_add _ χ ψ)

theorem value_zero {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (y : Adelic.Points S (AlgebraicClosure F)) : value (0 : Ch S) y = 1 := by
  unfold value Lie.characterValue
  exact (congrArg _ (comp_groupHom_zero _)).trans (map_one _)

theorem value_nsmul {S : CommGroupScheme (Spec (CommRingCat.of F))} (χ : Ch S) (n : ℕ)
    (y : Adelic.Points S (AlgebraicClosure F)) : value (n • χ) y = value χ y ^ n := by
  induction n with
  | zero => rw [zero_nsmul, value_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, value_add, ih, pow_succ]

theorem value_comp {S U : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ U.toGrp)
    (χ : Ch U) (y : Adelic.Points S (AlgebraicClosure F)) :
    value (geomTorusMap f ≫ χ) y = value χ (onPoints f y) := by
  unfold value
  rw [Lie.characterValue_comp]
  congr 1
  have h := Lie.affineBaseChangeEquiv_target F (AlgebraicClosure F) f
    ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) S.toGrp (AlgebraicClosure F)).symm y)
  have h2 : Lie.affineBaseChangeEquiv F (AlgebraicClosure F) S.toGrp (AlgebraicClosure F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) S.toGrp (AlgebraicClosure F)).symm y) =
        y :=
    Equiv.apply_symm_apply _ y
  have h' := h.trans (congrArg (fun t => t ≫ f.hom.hom) h2)
  exact ((Equiv.symm_apply_eq _).mpr h'.symm).symm

theorem value_iterate {S : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ S.toGrp)
    (y : Adelic.Points S (AlgebraicClosure F)) (n : ℕ) (χ : Ch S) :
    value ((fun ψ : Ch S => geomTorusMap f ≫ ψ)^[n] χ) y = value χ ((⇑(onPoints f))^[n] y) := by
  induction n generalizing χ with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, value_comp, Function.iterate_succ_apply']

theorem value_sum_range {S : CommGroupScheme (Spec (CommRingCat.of F))} (g : ℕ → Ch S)
    (y : Adelic.Points S (AlgebraicClosure F)) (n : ℕ) :
    value (∑ i ∈ Finset.range n, g i) y = ∏ i ∈ Finset.range n, value (g i) y := by
  induction n with
  | zero => rw [Finset.sum_range_zero, Finset.prod_range_zero, value_zero]
  | succ n ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, value_add, ih]

end GeometricRoot

namespace EndoscopicSpaceReduction

open GeometricRoot

variable {F : Type u} [Field F]

/-- The inverse of an automorphism of a connected reductive group preserves central geometric
points. -/
theorem isCentralPoint_onPoints_inv {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) {z : Geom G} (hz : IsCentralPoint z) :
    IsCentralPoint (onPoints θ.inv z) := by
  have e : ∀ g, onPoints θ.inv g = geomAut θ.symm g := fun g =>
    (InnerFormTransport.geomAut_apply θ.symm g).symm
  apply InnerFormCochain.isCentralPoint_of_commute hG
  intro g
  obtain ⟨g, rfl⟩ := (geomAut θ.symm).surjective g
  rw [e]
  exact (InnerFormTransport.commute_of_isCentralPoint hz g).map (geomAut θ.symm)

variable {L : QuasiSplitChart F} (T : EndoscopicTorus L)

theorem incl_onPoints_twist_inv (x : T.Points) :
    T.incl (onPoints T.twistT.inv x) = onPoints L.twist.inv (T.incl x) := by
  have h : T.twistT.inv ≫ T.R.t = T.R.t ≫ L.twist.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, T.restricts, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  unfold EndoscopicTorus.incl
  rw [← StableIndexCount.onPoints_comp, h, StableIndexCount.onPoints_comp]

/-- Inverse twists of a point with central image have central image. -/
theorem iterate_central {x : T.Points} (hx : IsCentralPoint (T.incl x)) (n : ℕ) :
    IsCentralPoint (T.incl ((⇑(onPoints T.twistT.inv))^[n] x)) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', incl_onPoints_twist_inv]
    exact isCentralPoint_onPoints_inv L.quasiSplit.isConnectedReductive L.twist ih

/-- An endoscopic root takes the value `1` at the conorm of a point with central image. -/
theorem endoPair_value (P2 : CentralRootKernelStatement.{u}) (a : T.OrbitRoot) {x : T.Points}
    (hx : IsCentralPoint (T.incl x)) : GeometricRoot.value a.endoPair.1 (T.conorm x) = 1 := by
  have hroot : ∀ n, GeometricRoot.value
      ((fun ψ : Ch T.R.T => geomTorusMap T.twistT.inv ≫ ψ)^[n] a.α) x = 1 := by
    intro n
    rw [GeometricRoot.value_iterate]
    have hc := (P2 L.quasiSplit.isConnectedReductive T.R.t T.admissible.1
      ((⇑(onPoints T.twistT.inv))^[n] x)).mp (iterate_central T hx n)
    have h1 := hc _ a.actual
    exact h1
  have hn : geomTorusMap T.norm ≫ a.normRoot = a.toRoot.rootSum := a.norms.1
  have hnorm : GeometricRoot.value a.normRoot (T.conorm x) = 1 := by
    change GeometricRoot.value a.normRoot (onPoints T.norm x) = 1
    rw [← GeometricRoot.value_comp, hn, EndoscopicTorus.Root.rootSum,
      GeometricRoot.value_sum_range]
    exact Finset.prod_eq_one fun n _ => hroot n
  change GeometricRoot.value (a.toRoot.scale • a.normRoot) (T.conorm x) = 1
  rw [GeometricRoot.value_nsmul, hnorm, one_pow]

end EndoscopicSpaceReduction

open EndoscopicSpaceReduction in
/-- The three group-theoretic inputs give the realization of the endoscopic group. -/
theorem endoscopicSpaceReduction : EndoscopicSpaceReductionStatement.{u} := by
  intro P1 P2 P3 F _ _ L T κ _ _ hsys
  refine ⟨?_, fun A B => ?_⟩
  · obtain ⟨H, hH, i, hi, hpairs⟩ :=
      P1 T.coinv (T.endoPairs κ) T.torusCoinv hsys.1 hsys.2.1
    refine ⟨⟨H, hH, i, hi, hpairs, fun x hx => ?_⟩⟩
    refine (P2 hH.isConnectedReductive i hi _).mpr ?_
    rw [hpairs]
    rintro p ⟨a, -, rfl⟩
    exact endoPair_value T P2 a hx
  · obtain ⟨e, he⟩ := P3 A.quasiSplit B.quasiSplit A.i B.i A.maximal B.maximal
      (A.roots.trans B.roots.symm)
    exact ⟨e, fun x hx => he _ (A.central x hx)⟩

end Langlands.Stabilization.TwistedElliptic
