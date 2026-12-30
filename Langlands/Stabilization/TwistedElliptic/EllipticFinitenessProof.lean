import Langlands.Stabilization.TwistedElliptic.CompactBasedClasses
import Langlands.Stabilization.TwistedElliptic.RationalExpansionInputs
import Langlands.Stabilization.TwistedElliptic.AdelicCosetEndpointProof
import Langlands.Global.AdelicSiegelSetupExistence
import Langlands.GroupScheme.Rational.GenericMinimalParabolicProof
import Langlands.GroupScheme.Rational.MinimalParabolicConjugacyProof
import Langlands.GroupScheme.Rational.MinimalParabolicSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport
import Langlands.GroupScheme.Rational.ParabolicConjugacyTransport
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom

/-! Finiteness of rational elliptic classes meeting a compact set modulo the fixed split centre. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise Classical

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints TraceFormula.TwistedParabolic
  TraceFormula.GeometricKernel Global.AdelicSiegelFactors Endoscopy.SimultaneousTransfer

namespace CompactClasses

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Stability of a represented image supplies the isomorphism on its source. -/
theorem iso_of_stable_range {H : GroupScheme (Spec (CommRingCat.of F))}
    {i : H ⟶ G} (hi : IsClosedSubgroup i) (a : G ≅ G)
    (h : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i) :
    ∃ e : H ≅ H, i ≫ a.hom = e.hom ≫ i := by
  have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  have hr' : (SubgroupFunctor.range i).IsRepresentedBy (i ≫ a.hom) :=
    ⟨(hi.comp_iso a).mono_overHom, h⟩
  exact ⟨hr'.isoOfIsRepresentedBy hr, (hr'.isoOfIsRepresentedBy_hom_comp hr).symm⟩

/-- Interpret the two stable images in the geometric Borel pair as a pair of squares. -/
theorem semisimple_of_quasi {θ : G ≅ G} {p : rationalPoints G}
    (h : IsQuasiSemisimple θ p) : TwistedSemisimple θ p := by
  obtain ⟨B, T, b, t, hbt, hb, ht⟩ := h
  let a := (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso (adjointAt θ p)
  obtain ⟨e, he⟩ := iso_of_stable_range hbt.1.isClosedSubgroup a hb
  obtain ⟨d, hd⟩ := iso_of_stable_range hbt.2.1.2.1 a ht
  exact ⟨B, T, b, t, hbt, e, d, he, hd⟩

/-- A rational inner correction makes the automorphism preserve the chosen
minimal parabolic and the centralizer of its maximal split torus. -/
theorem based_origin [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
    (θ : G ≅ G) : ∃ c : rationalPoints G, FixesPair i ν (adjointAt θ c) := by
  let P := Standard.parabolicScheme i ν ∅
  let j : P ⟶ G := Standard.parabolicHom i ν ∅
  let f : T.toGrp ⟶ P := torusToStandardParabolic F G T i ν
  have hf : f ≫ j = i := torusToStandardParabolic_comp F G T i ν
  have hj : IsMinimalParabolicSubgroup j :=
    Standard.isMinimalParabolicSubgroup_parabolicHom_of_genericMinimal i ν
      genericMinimalParabolic hG hi hν
  obtain ⟨x, e, he⟩ := minimalParabolicConjugacy F G hG P P (j ≫ θ.hom) j (hj.comp_iso θ) hj
  have hfac : (f ≫ e.hom) ≫ j = (i ≫ θ.hom) ≫ (G.innerIso x).hom := by
    rw [Category.assoc, ← he, ← Category.assoc, ← Category.assoc, hf]
  obtain ⟨y, d, hd⟩ := minimalParabolicSplitTorusConjugacy F G hG P j hj T T
    ((i ≫ θ.hom) ≫ (G.innerIso x).hom) i ((hi.comp_iso θ).comp_iso (G.innerIso x)) hi
    (f ≫ e.hom) f hfac hf
  let c := (y ≫ j.hom.hom) * x
  let a := adjointAt θ c
  let b := e ≪≫ P.innerIso y
  have hP : j ≫ a.hom = b.hom ≫ j := by
    change j ≫ θ.hom ≫ (G.innerIso ((y ≫ j.hom.hom) * x)).hom = (e.hom ≫ (P.innerIso y).hom) ≫ j
    rw [innerIso_mul_hom, ← Category.assoc, ← Category.assoc, he, Category.assoc,
      ← innerIso_hom_comp, Category.assoc]
  have hT : i ≫ a.hom = d.hom ≫ i := by
    calc
      _ = f ≫ b.hom ≫ j := by rw [← hP, ← Category.assoc, hf]
      _ = ((f ≫ e.hom) ≫ (P.innerIso y).hom) ≫ j := by simp only [b, Iso.trans_hom, Category.assoc]
      _ = _ := by rw [hd, Category.assoc, hf]
  refine ⟨c, ?_, ?_⟩
  · have hj' : (standardParabolic i ν ∅).IsRepresentedBy j :=
      Standard.isRepresentedBy_parabolicHom i ν ∅
    apply (SubgroupFunctor.eq_comap_iso_iff a).mpr
    rw [← (hj'.comp_iso a).2, hP, SubgroupFunctor.range_iso_comp, hj'.2]
  · unfold Preserves
    rw [(standardParabolicEndpoints F G hG T i hi ν hν).2.1]
    exact torusCentralizer_eq_comap_of_iso_square i i d a hT

/-- Changing the origin preserves the automorphism attached to a point. -/
theorem move_semisimple (θ : G ≅ G) (c p : rationalPoints G) (hp : TwistedSemisimple θ p) :
    TwistedSemisimple (adjointAt θ c) (p * c⁻¹) := by
  have he : adjointAt (adjointAt θ c) (p * c⁻¹) = adjointAt θ p := by
    apply Iso.ext
    simp only [adjointAt, Iso.trans_hom, Category.assoc, ← innerIso_mul_hom, inv_mul_cancel_right]
  unfold TwistedSemisimple
  rw [he]
  exact hp

variable [NumberField F]

local notation "Gₐ" => AdelicGroupPoints F G

theorem principal_eq_adelicPoint (p : rationalPoints G) : principal F G p = adelicPoint p := by
  have h := AdelicCoset.comp_adelicPoint p (𝟙 (adelicSpec F))
  rw [Category.id_comp] at h
  exact (rational_basePointEquiv p).trans h.symm

/-- The translated adelic endpoint differs by right multiplication by a
single principal point, independently of the conjugating point. -/
theorem move_endpoint (θ : G ≅ G) (c p : rationalPoints G) (x : Gₐ) :
    x⁻¹ * principal F G (p * c⁻¹) * adelicPointsIso F (adjointAt θ c) x =
      adelicEndpoint θ p x * (principal F G c)⁻¹ := by
  have ha : adelicPointsIso F (adjointAt θ c) x =
      principal F G c * map F G G θ.hom x * (principal F G c)⁻¹ := by
    rw [adelicPointsIso_apply, adjointAt, Iso.trans_hom, map_comp_apply_of_hom]
    change (map F G G θ.hom x ≫ (G.innerIso c).hom.hom.hom) = _
    rw [comp_innerIso_hom]
    change _ = rational F G (basePointEquiv c) * _ * (rational F G (basePointEquiv c))⁻¹
    rw [rational_basePointEquiv]
  rw [ha, map_mul, map_inv, adelicEndpoint, ← principal_eq_adelicPoint]
  group

set_option maxHeartbeats 800000 in
/-- Finitely many rational twisted conjugacy classes of quasi-semisimple
points meet a compact set up to the entire positive split centre. -/
theorem finite_semisimple (hG : IsConnectedReductive G) (θ : G ≅ G)
    {Ω : Set Gₐ} (hΩ : IsCompact Ω) :
    ∃ S : Set (rationalPoints G), S.Finite ∧ ∀ p : rationalPoints G, IsQuasiSemisimple θ p →
      ∀ z ∈ positiveCentre G, ∀ x : Gₐ, z * adelicEndpoint θ p x ∈ Ω →
      ∃ s ∈ S, ∃ r : rationalPoints G, p = r⁻¹ * s * rationalPoints.mapEquiv θ r := by
  let := hG.isAffineHom
  let := isAffine_of_isAffineHom G.X.hom
  let := hG.smooth
  obtain ⟨T, i, hi⟩ := exists_maximalSplitTorus G
  let := hi.isSplitSubtorus.mono
  obtain ⟨ν, hν⟩ := hi.isSplitSubtorus.1.exists_genericCocharacter i
  obtain ⟨c, hc⟩ := based_origin hG hi hν θ
  let B := Ω * {(principal F G c)⁻¹}
  have hB : IsCompact B := hΩ.mul isCompact_singleton
  obtain ⟨S, hS, hmain⟩ := finite_based hG hi hν hc hB
  refine ⟨_, hS.image (fun s => s * c), ?_⟩
  intro p hp z hz x hx
  obtain ⟨s, hs, r, hr⟩ := hmain _ (move_semisimple θ c p (semisimple_of_quasi hp)) z hz x (by
    rw [move_endpoint, ← mul_assoc]
    exact Set.mul_mem_mul hx (Set.mem_singleton _))
  refine ⟨s * c, ⟨s, hs, rfl⟩, r, ?_⟩
  change p * c⁻¹ = r⁻¹ * s * rationalPoints.map (adjointAt θ c).hom r at hr
  rw [rationalPoints_map_adjointAt_hom] at hr
  calc
    p = p * c⁻¹ * c := (inv_mul_cancel_right _ _).symm
    _ = _ := by rw [hr]; group

end CompactClasses

/-- Finiteness on the rational elliptic locus modulo the fixed split centre. -/
theorem ellipticFiniteness : EllipticFinitenessStatement.{u} := by
  intro F _ _ G hG θ _ _ Γ hΓ Ω hΩ
  obtain ⟨S, hS, hmain⟩ := CompactClasses.finite_semisimple hG θ hΩ
  let R (s : rationalPoints G) := {p : Γ | ∃ r : rationalPoints G,
    p.val.val = r⁻¹ * s * rationalPoints.mapEquiv θ r}
  have hR (s : rationalPoints G) : (R s).Subsingleton := by
    rintro p ⟨a, ha⟩ q ⟨b, hb⟩
    apply (hΓ p.val).unique
    · refine ⟨1, trivial, ?_⟩
      change (1 : rationalPoints G)⁻¹ * p.val.val * rationalPoints.mapEquiv θ 1 = p.val.val
      simp
    · refine ⟨a⁻¹ * b, trivial, ?_⟩
      change (a⁻¹ * b)⁻¹ * p.val.val * rationalPoints.mapEquiv θ (a⁻¹ * b) = q.val.val
      rw [ha, hb, map_mul, map_inv]
      group
  apply (hS.biUnion (fun s _ => (hR s).finite)).subset
  rintro p ⟨z, x, hx⟩
  obtain ⟨s, hs, hps⟩ := hmain p.val.val p.val.property.1 z.val z.property.1 x hx
  exact Set.mem_biUnion hs hps

end Langlands.Stabilization.TwistedElliptic
