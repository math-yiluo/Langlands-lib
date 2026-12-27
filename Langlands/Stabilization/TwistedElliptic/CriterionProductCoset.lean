import Langlands.Stabilization.TwistedElliptic.CriterionStableTranslate
import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof

/-! # Descent to a product representative in a stable coset -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

namespace Enlargement

variable (P : Enlargement M R) (D : TwistedInnerForm θ L)

/-- Descend the quotient of two points of the chart with the same
discrepancy, one of which is geometric. -/
theorem exists_prenormTransporter_of_discrepancy
    {x : WidePoints P.H} {x₀ : Geom L.group} (hx : x ∈ (wideMap P.j).range)
    (hd : ∀ σ, P.discrepancy D x σ = P.constantPoint (D.translatedCochain x₀ σ)) :
    ∃ y : Lie.AffinePoints G 𝔸[F], x = P.prenormTransporter D x₀ y := by
  obtain ⟨g, rfl⟩ := hx
  have hj : Function.Injective (wideMap P.j) := by
    have : Mono P.j.hom.hom := P.closedJ.mono_overHom
    exact fun _ _ he => (cancel_mono P.j.hom.hom).mp he
  obtain ⟨a, ha⟩ := D.psiAdelic_surjective (g⁻¹ * diagonal L.group x₀)
  have hfix (σ : Gal F) : action G σ a = a := by
    have e := hd σ
    rw [discrepancy, action_wideMap, ← map_mul, ← map_inv (wideMap P.j), ← map_mul] at e
    have h : g * diagonal L.group (D.u σ) * (action L.group σ g)⁻¹ =
        diagonal L.group (D.translatedCochain x₀ σ) := hj e
    apply D.psiAdelic_injective
    calc
      D.psiAdelic (action G σ a) = diagonal L.group (D.u σ) *
          action L.group σ (D.psiAdelic a) * (diagonal L.group (D.u σ))⁻¹ := by
            rw [D.psiAdelic_action]
            group
      _ = g⁻¹ * (g * diagonal L.group (D.u σ) * (action L.group σ g)⁻¹) *
          diagonal L.group (σ • x₀) * (diagonal L.group (D.u σ))⁻¹ := by
            rw [ha, map_mul, map_inv, action_diagonal_smul]
            group
      _ = D.psiAdelic a := by
            rw [h, ha, TwistedInnerForm.translatedCochain, map_mul, map_mul, map_inv]
            group
  have := D.reductive_of_chart.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨y, hy⟩ := exists_extend_of_fixed a hfix
  refine ⟨y, ?_⟩
  rw [prenormTransporter, hy, ha, mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- A stable translate in the chart group with the discrepancy of a
geometric point. The equality is required for the whole cochain. -/
def HasGeometricTranslate (x : WidePoints P.H) : Prop :=
  ∃ (v : WidePoints P.I) (x₀ : Geom L.group),
    wideMap P.i v * x ∈ (wideMap P.j).range ∧
      ∀ σ, P.discrepancy D (wideMap P.i v * x) σ = P.constantPoint (D.translatedCochain x₀ σ)

/-- The stable coset contains a representative of product form exactly
when it contains a point with the indicated geometric discrepancy. -/
theorem hasGeometricTranslate_iff (x : WidePoints P.H) :
    P.HasGeometricTranslate D x ↔
      ∃ (v : WidePoints P.I) (x₀ : Geom L.group) (y : Lie.AffinePoints G 𝔸[F]),
        wideMap P.i v * x = P.prenormTransporter D x₀ y := by
  constructor
  · rintro ⟨v, x₀, hv, hd⟩
    exact ⟨v, x₀, P.exists_prenormTransporter_of_discrepancy D hv hd⟩
  · rintro ⟨v, x₀, y, he⟩
    refine ⟨v, x₀, ?_, fun σ => ?_⟩
    · rw [he, prenormTransporter]
      exact ⟨_, rfl⟩
    · rw [he]
      simp only [prenormTransporter, discrepancy, constantPoint, MonoidHom.comp_apply,
        TwistedInnerForm.translatedCochain, action_wideMap, map_mul, map_inv,
        action_diagonal_smul, D.psiAdelic_action_extend D.reductive_of_chart]
      group

/-- Express the translate condition solely in terms of the two stable
factors in a factorization and its geometric central cochain. -/
theorem Factorization.hasGeometricTranslate_iff {P : Enlargement M R}
    {D : TwistedInnerForm θ L} {x : WidePoints P.H} (A : P.Factorization D x) :
    P.HasGeometricTranslate D x ↔
      ∃ (v : WidePoints P.I) (x₀ : Geom L.group),
        wideMap P.i v * x ∈ (wideMap P.j).range ∧
        ∀ σ, wideMap P.i v * (wideMap P.stableCover (A.k σ) * wideMap P.stableTorus (A.s σ)) *
            (wideMap P.i (action P.I σ v))⁻¹ =
          P.constantPoint ((A.b σ)⁻¹ * D.translatedCochain x₀ σ) := by
  unfold HasGeometricTranslate
  refine exists_congr fun v => exists_congr fun x₀ =>
    and_congr_right fun _ => forall_congr' fun σ => ?_
  have h : P.discrepancy D (wideMap P.i v * x) σ =
      wideMap P.i v * P.discrepancy D x σ * (wideMap P.i (action P.I σ v))⁻¹ := by
    rw [discrepancy, discrepancy, map_mul (action P.H σ), action_wideMap]
    group
  rw [h, A.discrepancy_eq, mul_assoc (P.constantPoint (A.b σ)), ← mul_assoc (wideMap P.i v),
    (P.commute_stable_point (A.centerJ σ) v).symm.eq, mul_assoc (P.constantPoint (A.b σ)),
    mul_assoc (P.constantPoint (A.b σ)), map_mul, map_inv, eq_inv_mul_iff_mul_eq]

/-- The new product representative retains the transporter equations.
The witness `v` records that the stable coset was preserved. -/
theorem exists_isTransporter_of_geometricTranslate
    {δ : Lie.AffinePoints G 𝔸[F]} {x : WidePoints P.H} (hx : P.IsTransporter D δ x)
    (ht : P.HasGeometricTranslate D x) :
    ∃ (v : WidePoints P.I) (x₀ : Geom L.group) (y : Lie.AffinePoints G 𝔸[F]),
      wideMap P.i v * x = P.prenormTransporter D x₀ y ∧
      P.IsTransporter D δ (P.prenormTransporter D x₀ y) := by
  obtain ⟨v, x₀, y, hv⟩ := (P.hasGeometricTranslate_iff D x).mp ht
  exact ⟨v, x₀, y, hv, hv ▸ P.isTransporter_stable_mul D hx v⟩

end Enlargement

end Langlands.Stabilization.TwistedElliptic
