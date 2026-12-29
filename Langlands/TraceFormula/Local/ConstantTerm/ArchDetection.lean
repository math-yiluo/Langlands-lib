import Langlands.TraceFormula.Local.ConstantTerm.ArchPerturbation
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction
import Langlands.Endoscopy.SimultaneousTransfer.StableSeparation
import Langlands.Endoscopy.Transfer.ArchimedeanOrbitalProof

/-! # Detection of full Levi orbital classes by common regular points -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Function Set
open scoped CategoryTheory.MonObj Topology ContDiff Manifold

namespace Langlands.TraceFormula.Local.ConstantTerm.ArchLevi

open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Transfer.Archimedean Langlands.QuotientIntegration Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology LeviPerturbation
open scoped PointInstances Langlands.Endoscopy.Transfer.Archimedean
open private translate from Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation
open private chooseParameter from Langlands.Endoscopy.SimultaneousTransfer.StableSeparation
open private proper self_finite from Langlands.Endoscopy.Transfer.ArchimedeanOrbitalProof

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

private theorem continuous_orbital_translate {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] {dg : Measure A}
    (B : TwistedSpace A A) (p : A) (m : OrbitMeasure dg (B.centralizer p))
    (hp : IsProperMap (cosetOrbit B p le_rfl)) (χ : A →* ℂˣ)
    (hχ : Continuous (fun x => (χ x : ℂ))) (f : A → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ContinuousAt (fun z => orbital B p le_rfl m χ (fun x => f (z * x))) 1 := by
  classical
  let H := B.centralizer p
  let := leftQuotient_t2Space H m.closed
  have : m.ν.Regular := m.compat.regular
  let π : LeftQuotient H → A := cosetOrbit B p le_rfl
  let w : LeftQuotient H → ℂ := weightedOrbit B p le_rfl χ (fun _ => 1)
  have hw : Continuous w := by
    apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    unfold w weightedOrbit
    split
    · exact hχ.mul continuous_const
    · exact continuous_const
  let F := fun (z : A) (x : LeftQuotient H) => w x * f (z * π x)
  have hF : Continuous (uncurry F) := (hw.comp continuous_snd).mul
    (hf.comp (continuous_fst.mul (hp.continuous.comp continuous_snd)))
  have he (z : A) : weightedOrbit B p le_rfl χ (fun x => f (z * x)) = F z := by
    funext q
    induction q using Quotient.inductionOn with
    | _ g =>
      unfold F w weightedOrbit
      split
      · change _ = (χ g : ℂ) * 1 * f (z * B.conj g p)
        rw [mul_one]
        rfl
      · exact (zero_mul _).symm
  obtain ⟨K,hK',hK⟩ := exists_compact_mem_nhds (1 : A)
  let S := (fun x : A × A => x.1⁻¹ * x.2) '' (K ×ˢ tsupport f)
  have hS : IsCompact S := (hK'.prod hs).image (continuous_fst.inv.mul continuous_snd)
  have hoff (z : A) (q : LeftQuotient H) (hz : z ∈ K) (hq : q ∉ π ⁻¹' S) : F z q = 0 := by
    by_contra h
    exact hq ⟨(z, z * π q), ⟨hz,subset_tsupport _ (right_ne_zero_of_mul h)⟩, inv_mul_cancel_left _ _⟩
  simp only [orbital, he]
  exact (continuousOn_integral_of_compact_support (hp.isCompact_preimage hS)
    hF.continuousOn hoff).continuousAt hK

variable {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M} (L : ArchLevi α β)
  (D : SourceData α) (R : SourceData β)

private theorem many_units : ¬ Countable (rationalPoints (Gm (Spec (CommRingCat.of F))).toGrp) := by
  intro hc
  let φ : rationalPoints (Gm (Spec (CommRingCat.of F))).toGrp ≃* Fˣ :=
    Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))
  have hu : Countable Fˣ := φ.surjective.countable
  have : Countable F := by
    apply Set.countable_univ_iff.mp
    apply ((Set.countable_range (Units.val : Fˣ → F)).insert 0).mono
    intro x _
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨Units.mk0 x hx, rfl⟩
  exact not_countable ((algebraMap ℝ F).injective.countable)

include D in
/-- Vanishing on the common regular locus implies vanishing at every strongly regular Levi
point, with the chosen full stabilizer measures. -/
theorem detect [IsAffineHom M.X.hom] (f : rationalPoints M → ℂ)
    (hf : Continuous f) (hs : HasCompactSupport f)
    (hz : ∀ (p : Regular β) (q : Regular α), L.j p.val = q.val →
      orbital (rationalTwist β) p.val le_rfl (R.orbit p) R.ω f = 0) (p : Regular β) :
    orbital (rationalTwist β) p.val le_rfl (R.orbit p) R.ω f = 0 := by
  let := rationalPoint_t2Space F M
  let := rationalPoint_locallyCompactSpace F M
  by_contra hn
  let B := rationalTwist β
  let A := fun z => orbital B p.val le_rfl (R.orbit p) R.ω (fun x => f (z * x))
  have hπ := proper R.reductive β R.finiteOrder p.val p.property.some.semisimple le_rfl (self_finite _)
  have hc : ContinuousAt A 1 := continuous_orbital_translate B _ _ hπ _ R.continuous f hf hs
  have hn' : A 1 ≠ 0 := by simpa only [A, B, one_mul] using hn
  have hv : ∀ᶠ z in 𝓝 1, A z ≠ 0 := hc.eventually_ne hn'
  obtain ⟨ψ,hψ,hg⟩ := generic L D R p
  obtain ⟨t,ht,ht'⟩ := chooseParameter many_units (rationalPoints.map ψ) hg hv
  let a := rationalPoints.map ψ t
  let p' := translate p ψ hψ t
  have ha : ∀ g, B.conj g p'.val = a * B.conj g p.val := by
    intro g
    exact rationalTwist_conj_mul β (hψ _ t) g p.val
  have he : B.centralizer p'.val = B.centralizer p.val := by
    ext g
    change B.conj g p'.val = a * p.val ↔ B.conj g p.val = p.val
    rw [ha, mul_right_inj]
  exact ht' (orbital_eq_zero_of_eq B he le_rfl le_rfl (R.orbit p) (R.orbit p') R.ω
    (f := fun x => f (a * x)) (f' := f) (fun g => congrArg f (ha g))
    (hz p' ⟨L.j p'.val,ht⟩ rfl))

end Langlands.TraceFormula.Local.ConstantTerm.ArchLevi
