import Langlands.Stabilization.TwistedElliptic.EndoscopicExpansion
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Mathlib.MeasureTheory.Integral.Prod

/-! # Passing the split average through orbital integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisH1 StableIndexCount

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {p : A.M.FPoints D}

/-- An adjoint automorphism at a rational origin acts trivially on the split centre. -/
theorem EllipticEndoscopy.Origin.fixed (o : A.Origin D p) :
    positiveTwistedCentre o.φ = positiveCentre A.M.group := by
  let _ := A.M.reductive.isAffineHom
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  apply inf_eq_left.mpr
  unfold positiveCentre
  refine iSup_le fun T => iSup_le fun i => iSup_le fun hi => ?_
  have e : i.hom.hom ≫ o.φ.hom.hom.hom = i.hom.hom := by
    apply hi.1.1.hom_ext_kpoints
    intro x
    rw [← Category.assoc]
    change rationalPoints.map o.φ.hom (rationalPoints.map i x) = rationalPoints.map i x
    apply geometricPoint_injective
    rw [geometricPoint_map, o.adjoint, geometricPoint_map]
    have hc : IsCentralPoint (onPoints i (geometricPoint x)) :=
      hi.2 _ (geometricPoint x)
    rw [← (commute_of_mem_center hc p.val).eq, mul_inv_cancel_right]
  rintro _ ⟨x,_,rfl⟩
  change (x ≫ i.hom.hom) ≫ o.φ.hom.hom.hom = x ≫ i.hom.hom
  rw [Category.assoc, e]

namespace OrbitalAverage

private theorem swap {Z : Type*} {X : Type*} {Y : Type*} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Z] [MeasurableSpace X] [BorelSpace Z] [BorelSpace X]
    [T2Space Z] [T2Space X] [LocallyCompactSpace Z] [LocallyCompactSpace X]
    [SecondCountableTopology Z] [SecondCountableTopology X]
    (dz : Measure Z) (dx : Measure X) [IsFiniteMeasureOnCompacts dz] [IsFiniteMeasureOnCompacts dx]
    (w : X → ℂ) (e : Z × X → Y) (f : Y → ℂ) (hw : Continuous w) (he : IsProperMap e)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ x, w x * (∫ z, f (e (z,x)) ∂dz) ∂dx) = ∫ z, ∫ x, w x * f (e (z,x)) ∂dx ∂dz := by
  have hs : HasCompactSupport (f ∘ e) := by
    apply HasCompactSupport.of_support_subset_isCompact (he.isCompact_preimage hc.isCompact)
    exact fun _ ht => subset_tsupport f ht
  have h : Integrable (Function.uncurry fun z x => w x * f (e (z,x))) (dz.prod dx) :=
    ((hw.comp continuous_snd).mul (hf.comp he.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hs)
  simp_rw [← integral_const_mul]
  exact (integral_integral_swap h).symm

/-- Translation of the original test function in the rational chart. -/
def translate (z : positiveTwistedCentre θ) (f : Test G) : Test G := fun g => f (z.val * g)

/-- Translation on the endoscopic central form itself. -/
def shift (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L) (z : positiveCentre A.M.group)
    (f : A.FunctionSpace D) : A.FunctionSpace D := fun y => f (A.chart D y z.val)

theorem shift_one (f : A.FunctionSpace D) : shift A D 1 f = f := by
  funext y
  have hy : A.chart D y 1 = y := by
    apply Subtype.ext
    simp only [EllipticEndoscopy.chart, map_one, one_mul]
  exact congrArg f hy

theorem translate_one (f : Test G) : translate (θ := θ) 1 f = f := by
  funext g
  exact congrArg f (one_mul g)

set_option maxHeartbeats 1500000 in
theorem special (hs : SplitCentreStatement.{u}) (hm : SpecialMeasureStatement.{u})
    (ho : SpecialOrbitalStatement.{u}) (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1)
    (hr : SplitRegular θ) (M : EllipticMeasures hG θ) (B : AdmissiblePair D)
    (f : Test G) (hf : IsTest hG f) :
    B.orbital (fixedAverage M.dz f) = ∫ z, B.orbital (translate z f) ∂M.dz := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : LocallyCompactSpace (positiveTwistedCentre θ) := (closed_twistedCentre hs hG θ).locallyCompactSpace
  let : SecondCountableTopology (positiveTwistedCentre θ) :=
    TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints F G)
      (fun z : positiveTwistedCentre θ => z.val)
  let _ := M.split.1
  let X := B.base
  let _ := X.dx.topology
  let _ := borel (X.P.Space D)
  let : BorelSpace (X.P.Space D) := ⟨rfl⟩
  have hx := ((hm hG D X.P X.special).2 X.dx X.normalized).1
  let _ := hx.1
  let _ := hx.2.1
  let _ := hx.2.2.1
  let _ := hx.2.2.2.2.1
  have hg := (ho hG D X.P X.special hθ hr X.dx X.normalized).1
  exact swap M.dz X.dx.measure
    (fun a => ((X.P.sign D a).val : ℂ) * (X.P.pairing D B.character a : ℂ))
    (fun t : positiveTwistedCentre θ × X.P.Space D => t.1.val * X.P.endpoint D t.2) f
    ((hg.2.2.2.1.comp (fun u : ℤˣ => (u.val : ℂ))).continuous.mul
      (continuous_subtype_val.comp (hg.2.2.2.2 B.character))) hg.2.1 hf.1.1 hf.2.1

set_option maxHeartbeats 1500000 in
theorem stable (hs : SplitCentreStatement.{u}) (hm : HomogeneousMeasureStatement.{u})
    (ho : KappaOrbitalStatement.{u}) (m : A.OrbitalData D p) (dz : SplitMeasure A.M.group)
    (hz : IsSplitHaar dz) (f : A.FunctionSpace D) (hf : A.TestFunction D f) :
    m.orbital (A.average D dz f) = ∫ z, m.orbital (shift A D z f) ∂dz := by
  let _ := A.M.reductive.isAffineHom
  let _ := A.M.reductive.smooth
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  have hcl := closed_twistedCentre hs A.M.reductive m.origin.φ
  rw [m.origin.fixed] at hcl
  let : LocallyCompactSpace (positiveCentre A.M.group) := hcl.locallyCompactSpace
  let : SecondCountableTopology (positiveCentre A.M.group) :=
    TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints F A.M.group)
      (fun z : positiveCentre A.M.group => z.val)
  let _ := hz.1
  let _ := m.dx.topology
  let _ := borel (Kappa.Space m.unitPoint)
  let : BorelSpace (Kappa.Space m.unitPoint) := ⟨rfl⟩
  have hx := ((hm A.M.reductive m.origin.φ 1 m.origin.elliptic.1).2 m.dx m.normalized).1
  let _ := hx.1
  let _ := hx.2.1
  let _ := hx.2.2.1
  let _ := hx.2.2.2.2.1
  have hg := ho A.M.reductive m.origin.φ m.origin.elliptic.1 m.origin.regular m.unitPoint
    m.dx m.normalized
  have he := hg.1.2.1
  rw [m.origin.fixed] at he
  have hw : Continuous (Kappa.weight m.unitPoint m.R 1) :=
    (hg.1.2.2.comp (fun u : ℤˣ => (u.val : ℂ))).continuous.mul
      (continuous_subtype_val.comp (hg.2 m.R 1).1)
  have h := swap dz m.dx.measure _ _ (A.pull D p f) hw he (hf _).1.1 (hf _).2.1
  simpa only [EllipticEndoscopy.OrbitalData.orbital, Kappa.orbital, Kappa.integrand,
    EllipticEndoscopy.pull, Function.comp_apply, EllipticEndoscopy.average, shift,
    EllipticEndoscopy.chart_mul] using h

/-- The unaveraged comparison at rational conorms, allowing transport of the marked pair. -/
def MatchesAtConorms (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L) (f : Test G)
    (g : A.FunctionSpace D) : Prop :=
  ∀ (U : AdmissibleTriple D) (q : A.M.FPoints D), U.A.Links A D U.point q →
    ∀ r : A.OrbitalData D q, r.orbital g = U.pair.orbital f

variable {ha : EndoscopicAutomorphismStatement.{u}} {hG : IsConnectedReductive G}
    {Q : Set (EllipticEndoscopy L)} {ω : Character G} {Γ : Set (EllipticPoint hG θ)}

/-- The comparison imposed simultaneously for corresponding split central translates. -/
def MatchesTranslates (m : A.Measures D ha) (f : Test G) (g : A.FunctionSpace D) : Prop :=
  ∀ z : positiveTwistedCentre θ, MatchesAtConorms A D (translate z f) (shift A D (m.n z) g)

theorem at_one (m : A.Measures D ha) {f : Test G} {g : A.FunctionSpace D}
    (h : MatchesTranslates m f g) : MatchesAtConorms A D f g := by
  simpa only [translate_one, map_one, shift_one] using h 1

theorem of_trivial_centre [Subsingleton (positiveTwistedCentre θ)]
    (m : A.Measures D ha) {f : Test G} {g : A.FunctionSpace D}
    (h : MatchesAtConorms A D f g) : MatchesTranslates m f g := by
  intro z
  rwa [Subsingleton.elim z 1, translate_one, map_one, shift_one]

/-- Inputs to the two applications of Fubini. -/
structure Inputs : Prop where
  centre : SplitCentreStatement.{u}
  homogeneous : HomogeneousMeasureStatement.{u}
  kappa : KappaOrbitalStatement.{u}
  measure : SpecialMeasureStatement.{u}
  orbital : SpecialOrbitalStatement.{u}

theorem averaged (H : Inputs.{u}) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (M : EllipticMeasures hG θ) (m : A.Measures D ha) {f : Test G} {g : A.FunctionSpace D}
    (hf : IsTest hG f) (hg : A.TestFunction D g) (h : MatchesTranslates m f g) :
    m.AveragedMatching M g f := by
  intro z U hu
  rw [EllipticEndoscopy.Measures.value, stable H.centre H.homogeneous H.kappa _ _ m.split g hg,
    m.change_integral M H.centre, special H.centre H.measure H.orbital hG hθ hr M U.pair f hf]
  exact congrArg ((m.ratio M : ℂ) * ·) (integral_congr_ae
    (Filter.Eventually.of_forall fun a => h a U _ hu (m.stable z)))

/-- The elliptic identity conditional on the geometric comparisons, the pair expansion
and matching of all corresponding translates. -/
theorem expansion (H : Inputs.{u}) (K : EndoscopicPartition.Inputs.{u})
    (hi : EndoscopicIndexStatement.{u}) (hy : EndoscopicWeylStatement.{u})
    (hp : PairExpansionStatement.{u}) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (M : EllipticMeasures hG θ) (N : StableMeasures hG θ) (m : (B : Q) → B.val.Measures D ha)
    (hw : TrivialOnRational ω) (hΓ : IsGamma hG θ Γ) (hQ : IsEndoscopicSystem D ω Q)
    (f : Test G) (g : (B : Q) → B.val.FunctionSpace D) (hf : IsTest hG f)
    (hg : ∀ B : Q, B.val.TestFunction D (g B)) (h : ∀ B : Q, MatchesTranslates (m B) f (g B)) :
    EndoscopicExpansion.Identity M N m f g Γ ω :=
  EndoscopicExpansion.of_averaged_matching M N m f g K hi hy H.centre hp hθ hr hw hΓ hQ hf
    (fun B => averaged H hθ hr M (m B) hf (hg B) (h B))

end OrbitalAverage
end Langlands.Stabilization.TwistedElliptic
