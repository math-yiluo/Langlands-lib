import Langlands.Stabilization.TwistedElliptic.AdelicFactorEquations
import Langlands.Stabilization.TwistedElliptic.InducedBijective
import Langlands.Stabilization.TwistedElliptic.ChangeRepresentative

/-! # Changing toral factors in the two simply connected covers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution

universe u

namespace FactorChange

/-- A change of toral factors in a noncommutative group. The three endomorphisms
are the actions of the toral factors `s`, `t`, `σt` in the new coordinates.
`D` is the old defect in these coordinates, `m` measures the failure of
Galois equivariance and `e` is the defect of the change of base point. -/
theorem change {C : Type*} [Group C] (A B U : Monoid.End C)
    {p a K J W D m e : C}
    (hp : p = a * A (K * J * K⁻¹) * D)
    (hD : ∀ g, A (U g) = D * B g * D⁻¹)
    (hK : U K = K * m) (hm : A m = m) (he : B e = e) (hc : Commute m D) :
    p * B (K * W * e) = a * A K * A (J * (m * U W * m⁻¹)) * (D * m * e) := by
  have h : D * B (K * W) = A (K * (m * U W * m⁻¹)) * m * D := by
    calc
      _ = A (U (K * W)) * D := by rw [hD, inv_mul_cancel_right]
      _ = _ := by
        rw [map_mul U, hK]
        simp only [map_mul, map_inv, hm]
        group
  rw [hp, map_mul B, he, mul_assoc _ D, ← mul_assoc D, h, hc.eq.symm]
  simp only [map_mul, map_inv, hm]
  group

end FactorChange

namespace LiftedConjugation.IsAction

variable {F : Type u} [Field F] [NumberField F]
    {C H : GroupScheme (Spec (CommRingCat.of F))} {ρ : C ⟶ H} {Z : SubgroupFunctor H}
    {J : Subgroup (WidePoints H)} (L : LiftedConjugation.IsAction ρ Z J)
    {C' : Type*} [Group C'] (E : WidePoints C ≃* C')

/-- The action on the cover in the new coordinates. -/
def push (a : WidePoints H) (ha : a ∈ J) : Monoid.End C' :=
  E.toMonoidHom.comp ((L.act a ha).comp E.symm.toMonoidHom)

theorem push_apply (a : WidePoints H) (ha : a ∈ J) (x : WidePoints C) :
    L.push E a ha (E x) = E (L.act a ha x) := by
  change E (L.act a ha (E.symm (E x))) = _
  rw [E.symm_apply_apply]

theorem push_comp {a t v : WidePoints H} (ha : a ∈ J) (ht : t ∈ J) (hv : v ∈ J)
    {d : WidePoints C} (hd : wideMap ρ d ∈ J) (h : a * t = wideMap ρ d * v) (x : C') :
    L.push E a ha (L.push E t ht x) = E d * L.push E v hv x * (E d)⁻¹ := by
  obtain ⟨y, rfl⟩ := E.surjective x
  rw [L.push_apply, L.push_apply, L.push_apply, L.comp_eq ha ht hd hv h, L.inner,
    map_mul, map_mul, map_inv]

set_option maxHeartbeats 600000 in
/-- The same change of coordinates applies to either defect. Here `Φ`
combines the target Galois action with the action of the toral term in
the discrepancy of the base point, and `K` is its cover term. -/
theorem change {a t v : WidePoints H} (σ : Gal F) (ha : a ∈ J)
    (ht : action H σ t ∈ J) (ht₀ : t ∈ J) (hv : v ∈ J)
    {d : WidePoints C} (hd : wideMap ρ d ∈ J)
    (h : a * action H σ t = wideMap ρ d * v)
    {x k p : WidePoints C}
    (hp : p = k * L.act a ha (action C σ x) * d)
    (Φ : Monoid.End C') (K Y Y' m e : C')
    (hΦ : ∀ g, E (action C σ g) = K * Φ (E g) * K⁻¹)
    (hK : L.push E (action H σ t) ht K = K * m)
    (hm : L.push E a ha m = m) (he : L.push E v hv e = e)
    (hc : Commute m (E d)) (hY : K * Φ Y * e = Y') :
    E p * L.push E v hv Y' =
      E k * L.push E a ha K * L.push E a ha (Φ (E x * L.push E t ht₀ Y)) *
        (E d * m * e) := by
  have hΦt : Φ (L.push E t ht₀ Y) =
      m * L.push E (action H σ t) ht (Φ Y) * m⁻¹ := by
    obtain ⟨y, rfl⟩ := E.surjective Y
    have hu := hΦ (L.act t ht₀ y)
    rw [L.gal σ t ht₀ ht, ← L.push_apply E, hΦ y, map_mul, map_mul, map_inv, hK] at hu
    rw [L.push_apply]
    apply mul_right_cancel (b := K⁻¹)
    apply mul_left_cancel (a := K)
    rw [← mul_assoc, ← hu]
    group
  have hp' : E p = E k * L.push E a ha (K * Φ (E x) * K⁻¹) * E d := by
    rw [hp, map_mul, map_mul, ← hΦ, L.push_apply]
  rw [← hY, map_mul Φ, hΦt]
  exact FactorChange.change _ _ _ hp' (L.push_comp E ha ht hv hd h) hK hm he hc

end LiftedConjugation.IsAction

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i} {Q : AdelicPair T}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    {x : WidePoints Q.H} {C : Q.Factors x}
    {d : Gal F × Gal F → WidePoints T.Ssc.toGrp} {b : Gal F → WidePoints T.Tsc.toGrp}
    {φ : T.tori.classes.Transport R.tori.classes} {y : WidePoints P.H}
    {C' : P.Factorization D y}

/-- A diagonal geometric factor does not affect the class. -/
theorem Adelic.proj_mul_diagonal (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (x : WidePoints S.toGrp) (a : Geom S.toGrp) :
    proj S (x * diagonal S.toGrp a) = proj S x := by
  have hz : proj S (diagonal S.toGrp a) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  rw [map_mul, hz, mul_one]

variable {e : Geom G → Geom L.group} {A : T.Alignment R e} {B : A.Correction}

set_option maxHeartbeats 800000 in
/-- A locally constant extension of the correction to the enlarged torus
induces a toral extension on adelic classes. -/
theorem TorusResolution.Alignment.Induces.exists_toralExtension (h : A.Induces B φ)
    (Z : Gal F → (overClosure Q.T.toGrp ⟶ overClosure R.Ssc.toGrp))
    (hlc : IsLocallyConstant Z)
    (hr : ∀ σ t, atWide (Z σ) (wideMap Q.incl t) = atWide (B.Z σ) t)
    (hsecond : ∀ σ τ t,
      action R.Ssc.toGrp σ (atWide (Z τ) (action Q.T.toGrp τ t)) =
      atWide (Z (σ * τ)) (action Q.T.toGrp (σ * τ) t) /
        (atWide (B.W σ τ) (action T.V.toGrp (σ * τ) (wideMap Q.v t)) *
        atWide (Z σ) (action Q.T.toGrp σ (action Q.T.toGrp τ t)))) :
    ∃ K : φ.ToralExtension (classAction Q.T) (classMap (T.r ≫ Q.incl)) (classMap Q.v),
      ∀ σ t, K.Z σ (proj Q.T t) = proj R.Ssc (atWide (Z σ) (action Q.T.toGrp σ t)) := by
  let f (σ : Gal F) : Points Q.T (GeomAdeles F) →* Points R.Ssc (GeomAdeles F) :=
    { toFun := atWide (Z σ)
      map_one' := by simp only [atWide, map_one, MonObj.one_comp]
      map_mul' := by intros; simp only [atWide, map_mul, MonObj.mul_comp] }
  let g (σ : Gal F) : Classes Q.T →* Classes R.Ssc :=
    QuotientGroup.map _ _ (f σ) (by
      rintro _ ⟨t, rfl⟩
      exact atWide_diagonal_mem (Z σ) t)
  let z (σ : Gal F) : Classes Q.T →* Classes R.Ssc := (g σ).comp (classAction Q.T σ)
  refine ⟨⟨z, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro t
    induction t using QuotientGroup.induction_on with
    | _ t =>
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro σ
      filter_upwards [hlc.eventually_eq σ,
        (AdelicCoefficient.isLocallyConstant_points Q.T Q.maxT.1 t).eventually_eq σ] with τ hτ ht
      change proj R.Ssc (atWide (Z τ) (action Q.T.toGrp τ t)) =
        proj R.Ssc (atWide (Z σ) (action Q.T.toGrp σ t))
      change action Q.T.toGrp τ t = action Q.T.toGrp σ t at ht
      rw [ht, hτ]
  · intro σ t
    change Classes T.Tsc at t
    induction t using QuotientGroup.induction_on with
    | _ t =>
      change proj R.Ssc (atWide (Z σ) (action Q.T.toGrp σ (wideMap (T.r ≫ Q.incl) t))) =
        φ.U σ (proj T.Tsc t)
      rw [h.2.2.2.1, ← wideMap_action, wideMap_comp, hr]
  · intro σ τ t
    induction t using QuotientGroup.induction_on with
    | _ t =>
      change proj R.Ssc (action R.Ssc.toGrp σ (atWide (Z τ) (action Q.T.toGrp τ t))) =
        proj R.Ssc (atWide (Z (σ * τ)) (action Q.T.toGrp (σ * τ) t)) /
          ((show Classes R.Ssc from φ.W σ τ (proj T.V (wideMap Q.v t))) *
            proj R.Ssc (atWide (Z σ) (action Q.T.toGrp σ (action Q.T.toGrp τ t))))
      rw [hsecond, map_div, map_mul (proj R.Ssc), h.2.2.2.2.2]

end Langlands.Stabilization.TwistedElliptic
