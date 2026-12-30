import Langlands.Stabilization.TwistedElliptic.SignedWeylCoroot
import Langlands.Stabilization.TwistedElliptic.StableGroupTorus
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusGeometricProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylRealization
import Langlands.GroupScheme.Absolute.WeylRegularCentralizer

/-! # Transport of Weyl generation to the quotient torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SignedWeyl

open GroupScheme GaloisH1 GeometricRoot WeylPoints

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L}
  {k : Type u} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ H}
  {φ : rationalPoints H →* Geom L.group}
  {W : Subgroup (MulAut T.Target)} {J : Type u}
  (P : RootDatum J (characterLattice S) (cocharacterLattice S))

/-- Keep track of the action on both tori during Weyl group induction. -/
theorem exists_of_mem
    (hr : ∀ a : J, ∃ (m : rationalPoints H) (σ : S ≅ S), IsNormalizingPoint i m σ ∧
      characterAut σ = P.reflection a ∧ ∃ r ∈ W, T.Carries T (φ m) r)
    {q : RootPairing.Aut P} (hq : q ∈ P.weylGroup) :
    ∃ (m : rationalPoints H) (σ : S ≅ S), IsNormalizingPoint i m σ ∧
      characterAut σ = RootPairing.Equiv.weightHom P q ∧ ∃ r ∈ W, T.Carries T (φ m) r := by
  induction hq using RootPairing.weylGroup.induction with
  | mem a =>
    rw [RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.reflection_weightEquiv]
    exact hr a
  | one =>
    refine ⟨1, Iso.refl _, IsNormalizingPoint.one, ?_, 1, W.one_mem, ?_⟩
    · rw [characterAut_refl, map_one]
    · rw [map_one]
      exact T.carries_one
  | mul x y _ _ hx hy =>
    obtain ⟨m, σ, hm, hσ, r, hr, hmr⟩ := hx
    obtain ⟨n, τ, hn, hτ, s, hs, hns⟩ := hy
    refine ⟨m * n, τ ≪≫ σ, hm.mul hn, ?_, r * s, W.mul_mem hr hs, ?_⟩
    · rw [characterAut_trans, hσ, hτ, map_mul]
    · rw [map_mul]
      exact hns.trans hmr

variable [IsAlgClosed k]

/-- The inverse image of the ambient torus is the given maximal torus,
since every point in this inverse image centralizes it. -/
theorem mem_iff (hH : IsConnectedReductive H) (hi : IsMaximalTorus i)
    (hφ : Function.Injective φ) (ht : ∀ s, φ (rationalPoints.map i s) ∈ T.incl.range)
    (x : rationalPoints H) : x ∈ (rationalPoints.map i).range ↔ φ x ∈ T.incl.range := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ht s
  · rintro ⟨a, ha⟩
    apply StableGroupTorus.exists_of_commute hH hi
    intro s
    apply hφ
    obtain ⟨b, hb⟩ := ht s
    rw [map_mul, map_mul, map_inv, ← ha, ← hb, ((Commute.all a b).map T.incl).eq,
      mul_inv_cancel_right]

/-- Normalization of the ambient torus implies normalization in the subgroup. -/
theorem mem_normalizer (hH : IsConnectedReductive H) (hi : IsMaximalTorus i)
    (hφ : Function.Injective φ) (ht : ∀ s, φ (rationalPoints.map i s) ∈ T.incl.range)
    {n : rationalPoints H} {w : MulAut T.Target} (hn : T.Carries T (φ n) w) :
    n ∈ normalizerPoints i := by
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : Smooth S.toGrp.X.hom := hi.1.smooth
  have : IsReduced S.toGrp.X.left :=
    AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ S.toGrp.X.hom
  rw [← torusNormalizer_carrier_base, torusNormalizer,
    SubgroupFunctor.normalizer_range_carrier_base_eq_algClosed_points hi.2.1,
    Subgroup.mem_normalizer_iff]
  intro x
  change x ∈ (rationalPoints.map i).range ↔ n * x * n⁻¹ ∈ (rationalPoints.map i).range
  rw [mem_iff hH hi hφ ht, mem_iff hH hi hφ ht, map_mul, map_mul, map_inv]
  exact hn.normalizes _

/-- Every action coming from a normalizer point in the subgroup belongs
to any subgroup containing the corresponding actions of reflection lifts. -/
theorem mem_of_carries [IsAffineHom H.X.hom]
    (hH : IsConnectedReductive H) (hi : IsMaximalTorus i) (hS : IsSplitTorus S.toGrp)
    (hφ : Function.Injective φ) (ht : ∀ s, φ (rationalPoints.map i s) ∈ T.incl.range)
    (hP : IsRootDatumOf i P)
    (hr : ∀ a : J, ∃ (m : rationalPoints H) (σ : S ≅ S), IsNormalizingPoint i m σ ∧
      characterAut σ = P.reflection a ∧ ∃ r ∈ W, T.Carries T (φ m) r)
    {n : rationalPoints H} {w : MulAut T.Target} (hn : T.Carries T (φ n) w) : w ∈ W := by
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  let z : normalizerPoints i := ⟨n, mem_normalizer hH hi hφ ht hn⟩
  have hz : weylAction i z ∈ weylImage i := ⟨z, rfl⟩
  rw [(weylGroup k _ hH S hS i hi J P hP).1] at hz
  obtain ⟨q, hq, hqz⟩ := hz
  obtain ⟨m, σ, hm, hσ, r, hrW, hmr⟩ := exists_of_mem P hr hq
  have he : σ = normalizingAut i z := characterAut_injective hS (hσ.trans hqz)
  have hσn : IsNormalizingPoint i n σ := he.symm ▸ isNormalizingPoint_normalizingAut i z
  have hd : IsNormalizingPoint i (m⁻¹ * n) (Iso.refl S) := by
    simpa using hm.inv.mul hσn
  have hm' := WeylRegularCentralizer.mem_range_of_isNormalizingPoint_refl hH i hi hd
  have htr := EndoscopicTorus.carries_refl_of_mem_range ((mem_iff hH hi hφ ht _).mp hm')
  have hnr : T.Carries T (φ n) r := by
    have h := htr.trans hmr
    rw [map_mul, map_inv, mul_inv_cancel_left] at h
    exact h
  rw [hn.unique T.geometric T.geometric hnr]
  exact hrW

end Langlands.Stabilization.TwistedElliptic.SignedWeyl
