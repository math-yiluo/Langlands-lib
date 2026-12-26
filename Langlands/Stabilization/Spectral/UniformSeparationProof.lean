import Langlands.Stabilization.Spectral.UniformSeparation
import Langlands.Stabilization.Spectral.GeometricFamilyProof
import Langlands.Stabilization.Spectral.TraceCriterionProof
import Langlands.GroupScheme.GeneralLinearRelativeDimension

/-! # Reusing the ordinary sources under a geometric twist -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u v z

namespace UniformSeparation

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {D : InductionData F G} {B₀ : Datum D.hG A} {κ : Type}
  {C : Type v} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]

omit [IsAffineHom G.X.hom] in
private theorem geometric {hG : IsConnectedReductive G} (B : Datum hG C) (σ : G ≅ G)
    (hσ : ∀ g, B.θ g = AdelicGroupPoints.map F G G σ.hom g) :
    LeviHeight.IsGeometricTwist B.θ := by
  obtain ⟨n, hn, hp⟩ := B.periodic
  refine ⟨⟨σ, hσ⟩, n, hn, ?_⟩
  intro x hx
  have hi (j : ℕ) : B.θ^[j] x ∈ canonicalSubgroup F G ∧
      characterLog F G (B.θ^[j] x) = (B.θa ^ j) (characterLog F G x) := by
    induction j with
    | zero => exact ⟨hx, by simp⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rw [hσ]
        exact map_mem_canonicalSubgroup σ ih.1
      · rw [B.log_θ, ih.2, pow_succ', Module.End.mul_apply]
  have eq : (⟨_, (hi n).1⟩ : canonicalSubgroup F G) = ⟨_, hx⟩ := by
    apply (positiveCentreLogEquiv F G hG).injective
    rw [positiveCentreLogEquiv_apply, positiveCentreLogEquiv_apply]
    exact congrArg Multiplicative.ofAdd (by rw [(hi n).2, hp, Module.End.one_apply])
  exact congrArg Subtype.val eq

private theorem reuse [m : Fintype κ] [MeasurableSpace C] [BorelSpace C]
    (R : ProperFamily D B₀ κ) (h : ProperInputs.{0}) (hK : HasCommonIwasawa D)
    (B : Datum D.hG C) (hθ : LeviHeight.IsGeometricTwist B.θ) (hc : Continuous B.ω)
    (hΓ : ∀ g ∈ AdelicGroupPoints.rationalSubgroup F G, B.ω g = 1) :
    SameSourceSeparation.{u,v,z} R h B := by
  let target (l : κ) (i : RegularClass (leviDatum (R.P l) B.θ)) :=
    inducingTargets hK (R.P l) hθ i.val.out i.val.out.property
  have ht (l : κ) : R.groupP l ≤ B.ω.ker := by
    let Y := R.P l
    have hr := (adelicRadicalCharacter F G Y.P Y.U Y.p Y.iU B.ω D.hG
      Y.r.isCompatible.parabolic Y.hUR hc).1
    apply sup_le
    · exact (LeviHeight.parabolicLeviRationalImage_le Y).trans (fun {x} hx => hΓ x hx)
    · rintro _ ⟨u, rfl⟩
      exact hr u
  let T : ProperFamily D B κ := {
    geometric := hθ
    continuous := hc
    rational := hΓ
    M := R.M
    P := R.P
    proper := R.proper
    covers := R.covers
    Q := fun i => (target i.1 i.2).choose
    transport := fun i => (target i.1 i.2).choose_spec.1.some
    conjugate := fun i => (target i.1 i.2).choose_spec.2
    normOne := R.normOne
    trivial := fun l _ hx => ht l hx }
  obtain ⟨h', m', n, hs⟩ := traceCriterion.{v,0,z} T
  have eq : m' = m := Subsingleton.elim _ _
  subst m'
  exact ⟨T, n, rfl, HEq.rfl, fun _ => HEq.rfl, hs⟩

private theorem allTwists : UniformTwists.{u,v,z} := by
  intro F _ _ G _ _ _ hG d hd A _ _ _ _ _ e
  obtain ⟨D, hD, hK⟩ := inducingSources.1 hG hd
  have hg : LeviHeight.IsGeometricTwist (ordinaryDatum hG e).θ :=
    ⟨⟨Iso.refl _, fun x => (Category.comp_id _).symm⟩, 1, one_pos, fun _ _ => rfl⟩
  obtain ⟨κ, ⟨R⟩⟩ := geometricFamily (B := ordinaryDatum hG e) hK hg continuous_const (fun _ _ => rfl)
  obtain ⟨h, m, n, hsep⟩ := traceCriterion.{u,0,z} R
  refine ⟨D, κ, R, h, m, n, hD, hK, ?_, ?_⟩
  · intro hc hi
    refine ⟨hsep hc hi, (nonempty_countedSpectrum_iff_canonicalTraceClass D.hsmooth).mpr hc, ?_⟩
    obtain ⟨K, b, X, I, hK', hX⟩ := exists_compact_adaptedFrame D.hG D.hsmooth
    intro l
    exact ⟨(hi l).countedSpectrum D.hG (R.source h l).right.norm
      (R.source h l).right.continuous (inducedCentre (R.P l) (R.source h l).right) hX hK'⟩
  · intro C _ _ _ _ _ B σ hσ hc hΓ
    exact reuse R h hK B (geometric B σ hσ) hc hΓ

end UniformSeparation

/-- Select the ordinary sources once. The pinned specialization uses the determinant
coordinate and the algebraic pinned automorphism. -/
theorem uniformSeparation : UniformSeparationStatement.{u,v,z} := by
  refine ⟨UniformSeparation.allTwists, ?_⟩
  intro F _ _ n hn G
  let : FiniteDimensional ℝ (RealCharacterDual F (Pinned.group F n)) :=
    (Pinned.determinantLine F n hn).symm.finiteDimensional
  let e := (Pinned.determinantLine F n hn).toContinuousLinearEquiv
  have hd := GeneralLinear.smoothOfRelativeDimensionStatement (Fin n) (CommRingCat.of F)
  obtain ⟨D, κ, R, h, m, r, hD, hK, hs, ht⟩ := UniformSeparation.allTwists.{0,0,z}
    (Pinned.reductive F n) hd e
  refine ⟨D, e, κ, R, h, m, r, ?_, hK, hs, ?_⟩
  · simpa [Nat.card_eq_fintype_card] using hD
  · exact ht (Pinned.datum F n hn) (Langlands.Endoscopy.Truncation.pinnedIso (CommRingCat.of F) n)
      (fun _ => rfl) continuous_const (fun _ _ => rfl)

end Langlands.Stabilization.Spectral
