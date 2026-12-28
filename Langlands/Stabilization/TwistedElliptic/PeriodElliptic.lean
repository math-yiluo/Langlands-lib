import Langlands.Stabilization.TwistedElliptic.PeriodAssembly

/-! # Ellipticity and Galois-fixed integral periods -/

noncomputable section

open CategoryTheory AlgebraicGeometry Representation
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusClass Elliptic GeometricRoot MarkedCharacters Endoscopy.Data
  Endoscopy.Parameter Endoscopy.Generic Coefficient

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

local notation "K" => AlgebraicClosure F

omit [NumberField F] in
theorem twistSum_galois (n : ℕ) (σ : K ≃ₐ[F] K) (x : Adelic.X T.R.T) :
    T.twistSum n (geometricAction F T.R.T σ x) = geometricAction F T.R.T σ (T.twistSum n x) := by
  rw [twistSum_apply, twistSum_apply, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih]
    exact DFunLike.congr_fun ((cocharacterMap T.twistT.hom).isIntertwining' σ) _

omit [NumberField F] in
theorem twistSum_v (n : ℕ) (hn : T.twistX ^ n = 1) (x : Adelic.X T.R.T) :
    cocharacterMap T.R.v (T.twistSum n x) = 0 := by
  apply T.cocharacterMap_image_injective
  rw [T.image_v, map_zero, sub_eq_zero, T.twistSum_apply, map_sum, ← RootOrbit.sum_range_shift_one
    (fun k => (T.twistX ^ k) x) n (by rw [hn, pow_zero])]
  simp only [pow_succ', LinearEquiv.mul_apply]

omit [NumberField F] in
theorem twistSum_of_v_zero (n : ℕ) (x : Adelic.X T.R.T) (hx : cocharacterMap T.R.v x = 0) :
    T.twistSum n x = n • x := by
  have ht := T.image_v x
  rw [hx, map_zero, eq_comm, sub_eq_zero] at ht
  have he (k : ℕ) : (T.twistX ^ k) x = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih, ← ht]
  rw [twistSum_apply]
  simp only [he, Finset.sum_const, Finset.card_range]

/-- An invariant integral form on geometric cocharacters comes from a rational
character of the torus, by perfect pairing and descent. -/
theorem descends_form (f : Module.Dual ℤ (Adelic.X T.R.T))
    (hf : ∀ σ x, f (geometricAction F T.R.T σ x) = f x) :
    ∃ χ : rationalCharacters T.R.T.toGrp,
      latticePairing (geometric T.R.T) (absolute T.R.T χ) = f := by
  obtain ⟨c, hc⟩ := (FundamentalPairing.perfect T.choice).surjective f
  have hi : c ∈ (characterLattice.galoisRepresentation F K T.R.T).invariants := by
    intro σ
    apply (FundamentalPairing.perfect T.choice).injective
    apply LinearMap.ext
    intro ν
    have h := latticePairing_galoisRepresentation_right F K T.R.T σ⁻¹ c ν
    rw [inv_inv] at h
    exact h.symm.trans ((DFunLike.congr_fun hc _).trans
      ((hf σ⁻¹ ν).trans (DFunLike.congr_fun hc ν).symm))
  let _ : IsAffineHom T.R.T.toGrp.X.hom := T.R.maxT.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨χ,hχ⟩ := (galoisInvariantLattices F K T.R.T).1.surjective ⟨c,hi⟩
  refine ⟨(rationalCharacters.equivCharacterLattice T.R.T).symm χ, ?_⟩
  exact (congrArg (latticePairing (geometric T.R.T)) (congrArg Subtype.val hχ)).trans hc

/-- Summing over the twist eliminates the integral Galois differences
pulled back along the quotient torus. -/
theorem twistSum_descends (n : ℕ) (hn : T.twistX ^ n = 1)
    (φ : Module.Dual ℤ (Adelic.X T.R.T)) (hφ : T.integralClass φ ∈ T.fixedPeriods) :
    ∃ χ : rationalCharacters T.R.T.toGrp, χ ∈ Fixed T.twistT ∧
      latticePairing (geometric T.R.T) (absolute T.R.T χ) = φ.comp (T.twistSum n) := by
  have hi : ∀ σ x, φ (T.twistSum n (geometricAction F T.R.T σ x)) = φ (T.twistSum n x) := by
    intro σ x
    obtain ⟨ψ, hψ⟩ := (T.integralClass_fixed φ).mp hφ σ
    rw [T.twistSum_galois, ← sub_eq_zero]
    change (φ.comp (geometricAction F T.R.T σ) - φ) (T.twistSum n x) = 0
    rw [← hψ, LinearMap.comp_apply]
    exact (congrArg ψ (T.twistSum_v n hn x)).trans (map_zero _)
  obtain ⟨χ,hχ⟩ := T.descends_form (φ.comp (T.twistSum n)) hi
  refine ⟨χ, ?_, hχ⟩
  change characterRestrict T.twistT.hom χ - χ = 0
  rw [sub_eq_zero]
  apply rationalCharacters.algebraBaseChange_injective F K _
  apply (rationalCharacters.equivCharacterLattice (geometric T.R.T)).injective
  apply (FundamentalPairing.perfect T.choice).injective
  change latticePairing _ (absolute T.R.T (characterRestrict T.twistT.hom χ)) =
    latticePairing _ (absolute T.R.T χ)
  rw [absolute_restrict]
  apply LinearMap.ext
  intro x
  rw [latticePairing_apply, ← Category.assoc]
  change latticePairing _ (absolute T.R.T χ) (T.twistX x) = _
  rw [hχ, LinearMap.comp_apply, LinearMap.comp_apply, T.twistSum_twistX n hn]

/-- Integral forms on the geometric lattice whose period classes are
Galois invariant. This subgroup is independent of the matrix pairing. -/
def fixedIntegralForms : AddSubgroup (Module.Dual ℤ (Adelic.X T.R.T)) :=
  T.fixedPeriods.comap T.integralClass.toAddMonoidHom

end EndoscopicTorus

namespace MatrixPairing

variable {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : EllipticEndoscopy L} (P : MatrixPairing A.E.torus A.M.group U)
  (D : TwistedInnerForm θ L) (hG : IsConnectedReductive G)
  (hx : Extends L.quasiSplit.isConnectedReductive A.E.torus.R.t)

/-- The twist sum of a Galois-fixed class is represented by a split form.
Ellipticity makes the descended torus character trivial on all coroots. -/
theorem twistSum_ambient (n : ℕ) (hn : A.E.torus.twistX ^ n = 1)
    (φ : Module.Dual ℤ (Adelic.X A.E.torus.R.T))
    (hφ : A.E.torus.integralClass φ ∈ A.E.torus.fixedPeriods) :
    ∃ χ : rationalCharacters G, φ.comp (A.E.torus.twistSum n) =
      ((P.pairing D hG hx).lattice χ).comp P.splitProj := by
  obtain ⟨ψ, ht, he⟩ := A.E.torus.twistSum_descends n hn φ hφ
  obtain ⟨ξ, hξ⟩ := hx (ambient_annihilator A.E.torus A.D.elliptic A.orbits ψ ht)
  obtain ⟨χ, rfl⟩ := (innerEquiv D hG).surjective ξ
  exact ⟨χ, by rw [← he, ← hξ]; rfl⟩

include D hG hx in
/-- For an elliptic marking with the character extension property, fixedness
alone suffices for an integral form to define a character period. -/
theorem mem_characterForms_iff_fixed (φ : Module.Dual ℤ (Adelic.X A.E.torus.R.T)) :
    φ ∈ P.characterForms ↔ A.E.torus.integralClass φ ∈ A.E.torus.fixedPeriods := by
  constructor
  · exact fun h => h.1
  intro hφ
  refine (P.mem_characterForms φ).mpr ⟨(A.E.torus.integralClass_fixed φ).mp hφ, ?_⟩
  intro x hv hs
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp P.matrixTwist.twist_finite
  obtain ⟨χ, hχ⟩ := P.twistSum_ambient D hG hx n hp φ hφ
  have he := DFunLike.congr_fun hχ x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, A.E.torus.twistSum_of_v_zero n x hv,
    map_nsmul, hs, map_zero] at he
  exact (nsmul_eq_zero_iff_right hn.ne').mp he

include D hG hx in
theorem characterForms_eq_fixedIntegralForms :
    P.characterForms = A.E.torus.fixedIntegralForms := by
  ext φ
  exact P.mem_characterForms_iff_fixed D hG hx φ

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
