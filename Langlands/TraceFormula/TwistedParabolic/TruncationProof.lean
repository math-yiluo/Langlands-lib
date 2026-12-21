import Langlands.TraceFormula.TwistedParabolic.BasedProof
import Langlands.TraceFormula.TwistedParabolic.RationalProof
import Langlands.TraceFormula.TwistedParabolic.ProjectionProof
import Langlands.TraceFormula.TwistedParabolic.CutoffProof
import Langlands.TraceFormula.TwistedParabolic.TruncationStatement
import Langlands.Representation.LanglandsClassification.StandardParabolicDatum
import Langlands.Global.AdelicIwasawaProof

/-! # The sign and projected height on rational parabolic cosets -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace Global Global.AdelicGroupPoints
  Global.ArthurParabolicSpaces Global.ArthurTruncation

private theorem retract_of_bijective {U Y : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Y] [Module ℝ Y] (L : U →ₗ[ℝ] Y) (W : Submodule ℝ U)
    (h : Function.Bijective (L.domRestrict W)) :
    ∃ π : U →ₗ[ℝ] W, (∀ w : W, π w.val = w) ∧ ∀ v : U, L (π v).val = L v := by
  let e := LinearEquiv.ofBijective (L.domRestrict W) h
  exact ⟨e.symm.toLinearMap.comp L, fun w => e.symm_apply_apply w,
    fun v => e.apply_symm_apply (L v)⟩

private theorem finrank_sub_of_sum {U : Type*} [AddCommGroup U] [Module ℝ U] [Module.Finite ℝ U]
    {A W B : Submodule ℝ U} (hd : Disjoint A W) (hs : A ⊔ W = B) :
    Module.finrank ℝ W = Module.finrank ℝ B - Module.finrank ℝ A := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A W
  rw [hd.eq_bot, finrank_bot, add_zero, hs] at h
  rw [h, Nat.add_sub_cancel_left]

/-- Geometric truncation data from the four structural comparisons. -/
private theorem truncation_of_comparisons (ha : BasedStatement.{u}) (hr : RationalStatement.{u,v})
    (hp : ProjectionStatement.{u}) (hc : CutoffStatement.{u}) : TruncationStatement.{u,v} := by
  intro F _ _ G _ hG T i _ hi ν hν X B hB
  obtain ⟨b⟩ := (ha F G hG T i hi ν hν B.theta hB).1
  obtain ⟨_, hnorm, hindex⟩ := hr F G hG T i hi ν hν X B hB
  obtain ⟨e, n, he, hn⟩ := (hindex b).2
  let E := e.trans n
  let := indices hG hi b.perm
  refine ⟨Finite.of_surjective E E.surjective, ?_⟩
  obtain ⟨⟨D⟩, hproj⟩ := hp F G hG T i hi ν hν
  have hP := (Standard.parabolicStructure i ν hG hi hν ∅ (Set.empty_subset _)).1
  obtain ⟨K, hK'⟩ := AdelicGroupPoints.parabolicIwasawaStatement F G hG _ _ hP
  have hK := hK'.isIwasawaCompact
  have hcut := (hc F G hG T i hi ν hν D).1 b.perm
  obtain ⟨hρ, _⟩ := hcut ∅ K hK
  refine ⟨b, D, K, hK, hρ, E, ?_⟩
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  let Δ := simpleRelativeRoots i ν
  have himage : b.image Δ = Δ := by
    refine Set.Subset.antisymm (b.image_subset (Set.Subset.refl _)) ?_
    intro a haΔ
    obtain ⟨c, hca⟩ := b.perm.surjective ⟨a, haΔ⟩
    exact ⟨c.val, c.property, congrArg Subtype.val hca⟩
  intro I
  let J := roots b.perm I
  let W := b.fixedRelative D J Δ
  let L := project hG hi D b.perm I
  have hnormal : (E I).val = B.normalizer (e I).val := hn (e I)
  have hpar : (E I).val = B.parabolic i ν J := by
    rw [hnormal, he I]
    rfl
  have htranslate := (hnorm _ (e I).property.1).2 (e I).property.2
  rw [he I] at htranslate
  obtain ⟨hsum, hdim, hbij, _, htest⟩ := (hproj D B.theta b).2 I
  obtain ⟨hd, hs⟩ := hsum Δ (roots_subset b.perm I) (Set.Subset.refl _) himage
  refine ⟨hpar, hpar.trans htranslate, hdim.symm.trans (finrank_sub_of_sum hd hs), ?_⟩
  obtain ⟨π, hπ, hL⟩ := retract_of_bijective L W hbij
  refine ⟨π, hπ, hL, ?_⟩
  intro p x r
  let v := height hi hK hρ (r.val * x) - p
  obtain ⟨_, hval⟩ := hcut I K hK
  obtain ⟨hheight, hcone⟩ := hval p x r
  exact ⟨hheight.trans (hL v).symm,
    hcone.trans (htest v (π v).val (π v).property (hL v)).2.1⟩

/-- The sign exponent and strict cutoff on rational twisted parabolic cosets. -/
theorem truncationStatement : TruncationStatement.{u,v} :=
  truncation_of_comparisons based rational projection cutoffStatement

end Langlands.TraceFormula.TwistedParabolic
