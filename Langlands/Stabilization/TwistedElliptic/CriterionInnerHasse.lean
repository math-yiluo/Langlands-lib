import Langlands.Stabilization.TwistedElliptic.InnerComparisonSubgroup
import Langlands.Stabilization.TwistedElliptic.CriterionHasse
import Langlands.Stabilization.TwistedElliptic.CriterionHasseLift
import Langlands.Stabilization.TwistedElliptic.CriterionOriginal

/-! # The Hasse principle on the ambient cover of the inner chart -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic GaloisH1

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G H K : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)

/-- If a twisted discrepancy on the simply connected derived cover of the
chart is geometric, it is realized by a single geometric point. The lift
of the twisting cochain need only project correctly up to the centre. -/
theorem TwistedInnerForm.inner_hasse {d : K ⟶ L.group} {p : H ⟶ K}
    (hc : IsSimplyConnectedDerivedCover d p) (U : Gal F → Geom H)
    (hu : ∀ σ, ∃ z : Geom L.group, IsCentralPoint z ∧ D.u σ = onPoints (p ≫ d) (U σ) * z)
    (X : WidePoints H)
    (hX : ∀ σ, X * diagonal H (U σ) * (action H σ X)⁻¹ ∈ (diagonal H).range) :
    ∃ x₀ : Geom H, ∀ σ, X * diagonal H (U σ) * (action H σ X)⁻¹ =
      diagonal H (x₀ * U σ * (σ • x₀)⁻¹) := by
  obtain ⟨J, C, i, r, hr⟩ := simplyConnectedDerivedCoverExistence F G D.reductive_of_chart
  obtain ⟨e, he⟩ := HasseChart.lift_iso hr hc D.groupIso
  have hC := hr.isSimplyConnectedCover.isSimplyConnected
  have : IsFinite p.hom.hom.left := hc.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion d.hom.hom.left := hc.isDerivedSubgroup.1
  have : IsFinite (p ≫ d).hom.hom.left := by
    change IsFinite (p.hom.hom.left ≫ d.hom.hom.left)
    infer_instance
  refine diagonal_twisted_coboundary hC (HasseChart.wideIso e) (geomIso e)
    (HasseChart.wideIso_diagonal e) U (fun σ => HasseChart.wideIso_action e σ (U σ) ?_) X hX
  apply HasseChart.galConj_eq e hC.isSemisimple.isConnectedReductive hc.isConnectedReductive (p ≫ d)
  intro x
  obtain ⟨z, hz, hσ⟩ := hu σ
  rw [onPoints_smul, InnerComparison.square he, InnerComparison.square he,
    onPoints_smul, D.group_descent, hσ]
  have hz' := InnerFormTransport.commute_of_isCentralPoint hz
    (σ • geomIso D.groupIso (onPoints (r ≫ i) x))
  rw [mul_assoc _ z, hz'.eq]
  group

namespace Enlargement.Factorization

variable {D} {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {x : WidePoints P.H} (A : P.Factorization D x)

/-- The discrepancy on the ambient cover for the chosen lift of `D.u`. -/
def coverDiscrepancy (Y : WidePoints R.CG) (σ : Gal F) : WidePoints R.CG :=
  Y * diagonal R.CG (A.U σ) * (action R.CG σ Y)⁻¹

/-- The Hasse principle for the specific lift in a factorization. -/
theorem inner_hasse (Y : WidePoints R.CG)
    (hY : ∀ σ, A.coverDiscrepancy Y σ ∈ (diagonal R.CG).range) :
    ∃ y : Geom R.CG, ∀ σ, A.coverDiscrepancy Y σ =
      diagonal R.CG (y * A.U σ * (σ • y)⁻¹) :=
  D.inner_hasse R.coverG A.U (fun σ => ⟨A.z σ, A.central σ, A.twist_eq σ⟩) Y hY

/-- A transporter in the original group with discrepancy lifted geometrically
up to a geometric change of chart has the required product form. -/
theorem exists_prenormTransporter_of_diagonal_lift {h : WidePoints P.H}
    (hh : h ∈ (wideMap P.j).range) (t : Geom L.group) (Y : WidePoints R.CG)
    (hY : ∀ σ, A.coverDiscrepancy Y σ ∈ (diagonal R.CG).range)
    (hd : ∀ σ, P.discrepancy D h σ = P.constantPoint t *
      wideMap P.ambientCover (A.coverDiscrepancy Y σ) *
      P.constantPoint (A.z σ * (σ • t)⁻¹)) :
    ∃ (y₀ : Geom R.CG) (y : Lie.AffinePoints G 𝔸[F]),
      h = P.prenormTransporter D (t * onPoints (R.πG ≫ R.dG) y₀) y := by
  obtain ⟨y₀, hy₀⟩ := A.inner_hasse Y hY
  refine ⟨y₀, P.exists_prenormTransporter_of_discrepancy D hh (fun σ => ?_)⟩
  have hp (w : Geom R.CG) : wideMap P.ambientCover (diagonal R.CG w) =
      P.constantPoint (onPoints (R.πG ≫ R.dG) w) := by
    rw [ambientCover, ← Category.assoc, wideMap_comp, wideMap_diagonal]
    rfl
  have ht : D.u σ = onPoints (R.πG ≫ R.dG) (A.U σ) * A.z σ := A.twist_eq σ
  rw [hd, hy₀, hp, ← map_mul, ← map_mul]
  apply congrArg P.constantPoint
  rw [TwistedInnerForm.translatedCochain, ht, map_mul, map_mul, map_inv,
    onPoints_smul, smul_mul', mul_inv_rev]
  have hz := InnerFormTransport.commute_of_isCentralPoint (A.central σ)
    (σ • onPoints (R.πG ≫ R.dG) y₀)⁻¹
  simp only [mul_assoc]
  rw [← mul_assoc (A.z σ), hz.eq, mul_assoc]

end Enlargement.Factorization

end Langlands.Stabilization.TwistedElliptic
