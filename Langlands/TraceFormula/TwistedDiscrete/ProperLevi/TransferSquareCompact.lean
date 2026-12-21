import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.Global.AdelicEisensteinStandardizationReduction
import Langlands.Global.AdelicSquareIntegrableCompactTwists
import Langlands.Global.AdelicSquareIntegrablePresentationTransport
import Langlands.Global.InfiniteAdelicMaximalCompactConjugacy

/-! # Changing the compact of a transported inducing form -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquare

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

set_option maxHeartbeats 1800000 in
/-- After a fixed right translation, changing the maximal compact gives a finite sum
of twists of square-integrable forms, with exponential coefficients. -/
theorem compactChange (Y : InducingParabolic D M) (L : Subgroup (AdelicGroupPoints F G))
    (hL : IsIwasawaCompact Y.p L) (hLmax : IsMaximalCompactSubgroup F G L)
    (v : AdelicGroupPoints F G → ℂ)
    (hv : IsSquareIntegrableInducedForm L hL.isCompact D.rho D.hsmooth D.hcalc Y.p Y.iU Y.l v) :
    ∃ (t : AdelicGroupPoints F G) (m : ℕ) (u : Fin m → AdelicGroupPoints F G → ℂ)
      (ell : Fin m → ComplexCharacterParameter F Y.P →ₗ[ℂ] ℂ),
      (∀ i, Y.IsForm (u i)) ∧ ∀ lam g, hL.parameterTwist v lam (g * t) =
        ∑ i, Complex.exp (ell i lam) * Y.hK.parameterTwist (u i) lam g := by
  let fam := StandardParabolicFamily.ofMaximalSplitTorus D.hG Y.r.data.i
    Y.r.isCompatible.maximalSplit Y.r.data.ν Y.r.isCompatible.generic
  let I : StandardIndex F G fam.i fam.ν := ⟨Y.r.data.J, Y.r.isCompatible.subset_simpleRoots⟩
  have hP := Y.r.isCompatible.parabolic.isClosedSubgroup
  have hPI := (fam.isCompatible I).parabolic.isClosedSubgroup
  have hPrange : SubgroupFunctor.range (fam.p I) = SubgroupFunctor.range Y.p :=
    (fam.isCompatible I).parabolic_eq.trans Y.r.isCompatible.parabolic_eq.symm
  let eP : fam.P I ≅ Y.P := hPI.sourceIsoOfRangeEq hP hPrange
  have heP : eP.hom ≫ Y.p = fam.p I := hPI.sourceIsoOfRangeEq_hom_comp hP hPrange
  have hM := Y.r.isCompatible.levi.isClosedSubgroup.comp hP
  have hMI := (fam.isCompatible I).levi.isClosedSubgroup.comp hPI
  have hMrange : SubgroupFunctor.range (fam.l I ≫ fam.p I) = SubgroupFunctor.range (Y.l ≫ Y.p) :=
    (fam.isCompatible I).levi_eq.trans Y.r.isCompatible.levi_eq.symm
  let eM : fam.M I ≅ M := hMI.sourceIsoOfRangeEq hM hMrange
  have heM : eM.hom ≫ Y.l ≫ Y.p = fam.l I ≫ fam.p I := hMI.sourceIsoOfRangeEq_hom_comp hM hMrange
  have hLevi : fam.l I ≫ eP.hom = eM.hom ≫ Y.l := by
    let : Mono Y.p.hom.hom.left := hP.mono
    let : Mono Y.p.hom.hom := Over.mono_of_mono_left _
    let : Mono Y.p := (Grp.forget _).mono_of_mono_map (f := Y.p) ‹Mono Y.p.hom.hom›
    apply (cancel_mono Y.p).mp
    rw [Category.assoc, heP, Category.assoc, heM]
  have hU : SubgroupFunctor.range (fam.iU I ≫ fam.p I) = SubgroupFunctor.range (Y.iU ≫ Y.p) :=
    (IsUnipotentRadical.range_comp_eq_of_iso eP heP Y.hUR.1 (fam.isUnipotentRadical I).1).symm
  let hLI := hL.of_range_eq hPrange.symm
  let hKI := Y.hK.of_range_eq hPrange.symm
  have hvI := squareIntegrablePresentationTransport Y.p (fam.p I) Y.iU (fam.iU I) Y.l (fam.l I)
    eP eM heP.symm hLevi hU L hL.isCompact D.rho D.hsmooth D.hcalc v hv
  obtain ⟨b, hb⟩ := InfiniteAdelicGroupPoints.infiniteAdelicMaximalCompactConjugacy F G
    (L.comap (ofInfinite F G).toMonoidHom) (D.K.comap (ofInfinite F G).toMonoidHom) D.hG
    hLmax.isMaximalCompact_comap_ofInfinite D.hmax.isMaximalCompact_comap_ofInfinite
  obtain ⟨m, u, ell, hu, htwist⟩ := fam.squareIntegrableCompactTwistComparison I L D.K hLI hKI
    hLmax D.hmax b hb D.rho D.hsmooth D.hcalc v hvI
  refine ⟨ofInfinite F G b, m, u, fun i => (ell i).comp (parameterRestrict eP.hom), ?_, ?_⟩
  · have hp' : Y.p = eP.inv ≫ fam.p I := by rw [← heP, Iso.inv_hom_id_assoc]
    have hl' : Y.l ≫ eP.inv = eM.inv ≫ fam.l I := by
      apply (cancel_mono eP.hom).mp
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hLevi,
        Iso.inv_hom_id_assoc]
    exact fun i => squareIntegrablePresentationTransport (fam.p I) Y.p (fam.iU I) Y.iU
      (fam.l I) Y.l eP.symm eM.symm hp' hl' hU.symm D.K Y.hK.isCompact
      D.rho D.hsmooth D.hcalc (u i) (hu i)
  · intro lam g
    rw [hL.parameterTwist_restrict_of_comp_eq hLI eP.hom heP, htwist]
    apply Finset.sum_congr rfl
    intro i _
    rw [Y.hK.parameterTwist_restrict_of_comp_eq hKI eP.hom heP]
    rfl

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquare
