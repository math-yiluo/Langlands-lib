import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceSections
import Langlands.Stabilization.Spectral.MaximalRadial

/-! # Coefficient equations on all maximal faces for a single adapted frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓓 : InductionData F G} {n : ℕ}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
set_option quotPrecheck false in
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG

section Expansion

variable {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (Y : InducingParabolic 𝓓 M)
local notation "B" => normOneSubgroup F M × 𝓓.K

/-- A normalized profile is an exponential polynomial with coefficients in the
inducing forms at the given level, satisfying the radial elliptic recurrence. -/
def HasInducingRadialExpansion (X : Fin n → smoothModel F 𝓓.d) (U : OpenSubgroup Hf)
    (s : ℝ) (p : B → ℝ → ℂ) : Prop :=
  ∃ (r : Finset ℂ) (m : ℕ) (a : r → ℕ → inducingForms Y),
    (∀ j k, m < k → a j k = 0) ∧
    (∀ j k, ∀ u ∈ U, ∀ g, (a j k).val (g * ofFinite F G u) = (a j k).val g) ∧
    (∀ j k, inducingEllipticOperator Y (Z ∘ X) (a j k) =
      ((s : ℂ) + j.val ^ 2) • (a j k).val - (2 * j.val) • (a j (k+1)).val +
        (a j (k+2)).val) ∧
    ∀ y, p y = radialExpansion (fun j : r => j.val) (fun _ => m)
      (fun j k => Y.boundaryRestriction (a j k).val y)

variable {Y}

/-- Extraction within the span of the height sections retains the level
condition for every coefficient, including those of positive degree. -/
theorem HasRadialFamily.inducing_expansion {X : Fin n → smoothModel F 𝓓.d}
    {U : OpenSubgroup Hf} {s : ℝ} {p : B → ℝ → ℂ}
    {r : Finset ℂ} {m : ℕ} {u : ℝ → inducingForms Y}
    (h : HasRadialFamily (fun j : r => j.val) m u)
    (hU : ∀ t, ∀ v ∈ U, ∀ g, (u t).val (g * ofFinite F G v) = (u t).val g)
    (he : ∀ t g, inducingEllipticOperator Y (Z ∘ X) (u t) g =
      (s : ℂ) * (u t).val g + deriv (deriv (fun a => (u a).val g)) t)
    (hp : ∀ t y, p y t = Y.boundaryRestriction (u t).val y) :
    HasInducingRadialExpansion Y X U s p := by
  obtain ⟨a, hspan, hn, hu, hrec⟩ :=
    h.exists_recurrence (inducingEllipticOperator Y (Z ∘ X)) (s := (s : ℂ))
      (fun g => Eventually.of_forall fun t => he t g)
  refine ⟨r, m, a, hn, ?_, hrec, ?_⟩
  · intro j k v hv g
    suffices ∀ x ∈ Submodule.span ℂ (Set.range u),
        x.val (g * ofFinite F G v) = x.val g from this _ (hspan j k)
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨t, rfl⟩ := hx; exact hU t v hv g
    | zero => rfl
    | add x y _ _ hx hy => simp only [Submodule.coe_add, Pi.add_apply, hx, hy]
    | smul c x _ hx => simp only [Submodule.coe_smul, Pi.smul_apply, hx]
  · intro y
    exact (funext fun t => hp t y).trans (hu _)

end Expansion

section Standard

variable (fam : StandardParabolicFamily F G) (Q : Langlands.Global.StandardIndex F G fam.i fam.ν)
  (hK : IsIwasawaCompact (fam.p Q) 𝓓.K)
local notation "P" => InducingParabolic.ofStandard 𝓓 fam Q hK
local notation "H" => (fam.relativeSimpleRoots Q → ℝ)
local notation "ι" => AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q)

/-- Apply a height equation to a line all of whose sections are inducing forms. -/
theorem inducing_radial_expansion_of_height_equation
    {X : Fin n → smoothModel F 𝓓.d} {w : ℝ}
    (he : MaximalHeightEquation (D := 𝓓) X fam Q hK w)
    {U : OpenSubgroup Hf} (hU : finiteLevel U ≤ 𝓓.K) {x : Lp ℂ 2 (canonicalMeasure F G)}
    {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G}
    (hf : RepresentsEigenrow 𝓓 X U x s f)
    (hm : ∀ b, heightSection fam Q hK (fam.constantTerm Q (evaluate F G f.val)) b ∈
      inducingForms P) (b : ℝ) :
    HasInducingRadialExpansion P X U s (fun y t =>
      Real.sqrt (fam.relativeSplitCoordinateDensity Q (fun _ => b + w * t)).toReal •
        fam.constantTerm Q (evaluate F G f.val) (fam.relativeSplitAdelicPoint Q
          (fun _ => b + w * t) * (ι y.1.val * y.2.val))) := by
  let ψ := fam.constantTerm Q (evaluate F G f.val)
  let c : ℝ → H := fun t => (fun _ => b) + t • (fun _ => w)
  let u : ℝ → inducingForms P := fun t =>
    ⟨heightSection fam Q hK ψ (corootHeight fam Q (c t)), hm _⟩
  obtain ⟨⟨_, hE⟩, -, hlev, hval, hrad⟩ := he (fun _ => b) hf
  obtain ⟨r, m, hr⟩ := hrad (inducingForms P) (fun t => (u t).property)
  refine HasRadialFamily.inducing_expansion (Y := P) (u := u) (X := X) hr ?_ hE ?_
  · exact fun t v hv => hlev t v hv (hU ⟨v, hv, rfl⟩)
  · intro t y
    let := fam.isClosedImmersion_p Q
    rw [InducingParabolic.ofStandard_boundaryRestriction]
    have hc : c t = fun _ => b + w * t := by
      funext a
      change b + t * w = _
      rw [mul_comm t]
    have ht : (u t).val (ι y.1.val * y.2.val) =
        Real.sqrt (fam.relativeSplitCoordinateDensity Q (c t)).toReal •
          ψ (fam.relativeSplitAdelicPoint Q (c t) * (ι y.1.val * y.2.val)) := hval t y
    rw [hc] at ht
    exact ht.symm

end Standard

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
  (h : IsMaximalFaceCompact hi hν 𝓓)
set_option quotPrecheck false in
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "Faces" => ↥(maximalCutoffFaces ν 𝓓.hG hi)

/-- One adapted frame for the ambient group and one positive speed per face.
They are chosen independently of the level, eigenrow, and base height. -/
theorem IsMaximalFaceCompact.exists_frame (hr : MaximalRadialStatement) :
    ∃ (n : ℕ) (X : Fin n → smoothModel F 𝓓.d) (L : Finset (Fin n)),
      AdaptedFrame 𝓓.hsmooth (𝓓.K.comap (ofInfinite F G).toMonoidHom) X L ∧
      ∀ S : Faces, ∃ w : ℝ, 0 < w ∧
        MaximalHeightEquation (D := 𝓓) X (𝓕) (maximalFaceIndex 𝓓.hG hi S) (h.iwasawa S) w := by
  obtain ⟨m, X, L, hX, hQ⟩ := hr 𝓓
  refine ⟨m, X, L, hX, fun S => ?_⟩
  let := maximalFaceUnique 𝓓.hG hi hν S
  obtain ⟨w, hw, -, he⟩ := hQ (𝓕) (maximalFaceIndex 𝓓.hG hi S) (h.iwasawa S)
    inferInstance inferInstance (isIwasawaCompact_familyBot 𝓓.hG hi hν h.1) h.2.2.2
  exact ⟨w, hw, he⟩

/-- For a row with vanishing lower terms, the normalized boundary has a
pointwise expansion at every height in the same inducing space. -/
theorem IsMaximalFaceCompact.radial_expansion (hs : CuspidalHeightSectionStatement) (S : Faces)
    {X : Fin n → smoothModel F 𝓓.d} {w : ℝ}
    (he : MaximalHeightEquation (D := 𝓓) X (𝓕) (maximalFaceIndex 𝓓.hG hi S) (h.iwasawa S) w)
    {U : OpenSubgroup Hf} (hU : finiteLevel U ≤ 𝓓.K) {x : Lp ℂ 2 (canonicalMeasure F G)}
    {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G}
    (hf : RepresentsEigenrow 𝓓 X U x s f)
    (hz : VanishingLowerConstantTerms 𝓓.hG hi (ν := ν) (evaluate F G f.val)) (b : ℝ) :
    let J := maximalFaceIndex 𝓓.hG hi S
    let Y := InducingParabolic.ofStandard 𝓓 (𝓕) J (h.iwasawa S)
    HasInducingRadialExpansion Y X U s (fun y t =>
      Real.sqrt (maximalFaceDensity 𝓓.hG hi hν S (b + w * t)) •
        (𝓕).constantTerm J (evaluate F G f.val)
          (maximalBoundaryPoint 𝓓.hG hi hν S (K := 𝓓.K) (b + w * t) y)) := by
  intro J Y
  exact inducing_radial_expansion_of_height_equation (𝓕) J (h.iwasawa S) he hU hf
    (h.section_mem hs S hf hz) b

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
