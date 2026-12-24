import Langlands.Stabilization.TwistedElliptic.EndoscopicOrbital
import Langlands.Global.AdelicPositiveImageClosed
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Split conorm, endoscopic measure factor and stable elliptic distribution -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped NNReal ENNReal CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

/-- Restriction of the marked quotient torus map to the positive split components. -/
def EllipticEndoscopy.IsSplitConorm (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L)
    (n : positiveTwistedCentre θ ≃ₜ* positiveCentre A.M.group) : Prop :=
  ∀ z : positiveTwistedCentre θ, ∃ t : WidePoints A.E.torus.R.T.toGrp,
    wideMap A.E.torus.R.t t = D.linearPart z.val ∧
    wideMap (A.E.torus.norm ≫ A.H.i) t = extend A.M.group (n z).val

/-- The isomorphism used in the measure comparison of Labesse V.4. -/
def EndoscopicMeasureStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_ : IsConnectedReductive G) {θ : G ≅ G},
    SplitRegular θ → ∀ (D : TwistedInnerForm θ L) (A : EllipticEndoscopy L),
    ∃! n, A.IsSplitConorm D n

theorem closed_twistedCentre (hs : SplitCentreStatement.{u}) (hG : IsConnectedReductive G)
    (θ : G ≅ G) : IsClosed (positiveTwistedCentre θ : Set (AdelicGroupPoints F G)) := by
  let _ := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨⟨T,i,hi⟩,h⟩ := (hs hG θ).2.2.2
  let : IsClosedImmersion i.hom.hom.left := hi.1.2
  let : IsAffine T.X.left := isAffine_of_isAffineHom i.hom.hom.left
  rw [(h T i).2 hi]
  exact PositiveRealTorus.isClosed_imageSubgroup F G T i

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L)
    (ha : EndoscopicAutomorphismStatement.{u})

/-- Normalized measures on the endoscopic group and its stable orbits. -/
structure Measures where
  n : positiveTwistedCentre θ ≃ₜ* positiveCentre A.M.group
  conorm : A.IsSplitConorm D n
  dg : AdelicMeasure A.M.group
  ambient : IsConnectedTamagawa dg
  dz : SplitMeasure A.M.group
  split : IsSplitHaar dz
  stable : A.StableData D ha

theorem measures_exist (hG : IsConnectedReductive G) (hr : SplitRegular θ)
    (hc : EndoscopicMeasureStatement.{u}) (ht : ConnectedTamagawaStatement.{u})
    (hs : SplitMeasureStatement.{u}) (ho : EndoscopicOrbitalStatement.{u})
    (hm : HomogeneousMeasureStatement.{u}) : Nonempty (A.Measures D ha) := by
  obtain ⟨n,hn⟩ := (hc hG hr D A).exists
  obtain ⟨dg,hg⟩ := (ht A.M.reductive).2.2.2.exists
  obtain ⟨dz,hz⟩ := (hs A.M.reductive (Iso.refl _)).1.exists
  obtain ⟨m⟩ := A.stableData_exists D ha hG ho hm
  exact ⟨⟨n,hn,dg,hg,dz,hz,m⟩⟩

namespace Measures

variable {A D ha} (m : A.Measures D ha) {hG : IsConnectedReductive G}
  (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)

def tau : ℝ := m.ambient.choose_spec.choose

theorem covolume : IsCovolume m.dg m.tau := m.ambient.choose_spec.choose_spec.1

theorem tau_pos : 0 < m.tau := m.covolume.2.1

/-- The Haar scalar with the target measure in the numerator. -/
def ratio : ℝ≥0 :=
  letI := hG.isAffineHom
  letI := A.M.reductive.isAffineHom
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  letI := M.split.1
  letI := m.split.1
  Measure.haarScalarFactor m.dz (Measure.map m.n M.dz)

theorem ratio_spec (hs : SplitCentreStatement.{u}) :
    0 < m.ratio M ∧ m.dz = m.ratio M • Measure.map m.n M.dz := by
  let _ := hG.isAffineHom
  let _ := A.M.reductive.isAffineHom
  let _ := hG.smooth
  let _ := A.M.reductive.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  let : LocallyCompactSpace (positiveTwistedCentre θ) :=
    (closed_twistedCentre hs hG θ).locallyCompactSpace
  let : LocallyCompactSpace (positiveCentre A.M.group) :=
    m.n.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  let : SecondCountableTopology (positiveCentre A.M.group) :=
    TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints F A.M.group)
      (fun z : positiveCentre A.M.group => z.val)
  let _ := M.split.1
  let _ := m.split.1
  exact ⟨Measure.haarScalarFactor_pos_of_isHaarMeasure m.dz (Measure.map m.n M.dz),
    Measure.isMulLeftInvariant_eq_smul m.dz (Measure.map m.n M.dz)⟩

theorem change_integral (hs : SplitCentreStatement.{u}) (φ : positiveCentre A.M.group → ℂ) :
    (∫ z, φ z ∂m.dz) = (m.ratio M : ℂ) * ∫ z, φ (m.n z) ∂M.dz := by
  rw [(m.ratio_spec M hs).2, integral_smul_nnreal_measure]
  have e : (∫ z, φ z ∂Measure.map m.n M.dz) = ∫ z, φ (m.n z) ∂M.dz :=
    integral_map_equiv m.n.toHomeomorph.toMeasurableEquiv φ
  change (m.ratio M : ℝ) • (∫ z, φ z ∂Measure.map m.n M.dz) = _
  rw [e, Complex.real_smul]

/-- Labesse's `a(E)` for this representative and its measure normalizations. -/
def coefficient : ℝ := M.twistedTau N / (A.outerIndex * (m.ratio M : ℝ) * m.tau)

/-- The orbital integral at the chosen representative of a relevant stable class. -/
def value (f : A.FunctionSpace D) (z : A.ConormClasses D ha) : ℂ :=
  (m.stable z).orbital (A.average D m.dz f)

def term (f : A.FunctionSpace D) (z : A.ConormClasses D ha) : ℂ :=
  m.value f z / A.classIndex D ha z.val

/-- The stable elliptic expression restricted to conorm classes. -/
def ST (f : A.FunctionSpace D) : ℂ := (m.tau : ℂ) * ∑' z, m.term f z

theorem coefficient_pos (hs : SplitCentreStatement.{u}) (hw : EndoscopicWeylStatement.{u})
    (hr : SplitRegular θ) (hi : EllipticIndexStatement.{u}) : 0 < m.coefficient M N :=
  div_pos (M.twistedTau_pos N hr (N.index_pos hi)) (mul_pos
    (mul_pos (Nat.cast_pos.mpr (A.outerIndex_pos hw)) (m.ratio_spec M hs).1) m.tau_pos)

variable (r : A.Measures D ha)

theorem tau_eq (ht : ConnectedTamagawaStatement.{u}) : m.tau = r.tau := by
  have e := (ht A.M.reductive).2.2.2.unique m.ambient r.ambient
  exact m.covolume.unique (e.symm ▸ r.covolume : IsCovolume m.dg r.tau)

theorem ratio_eq (hr : SplitRegular θ) (hc : EndoscopicMeasureStatement.{u})
    (hs : SplitMeasureStatement.{u}) : m.ratio M = r.ratio M := by
  have en := (hc hG hr D A).unique m.conorm r.conorm
  have ez := (hs A.M.reductive (Iso.refl _)).1.unique m.split r.split
  cases m
  cases r
  dsimp only at en ez
  subst_vars
  rfl

theorem coefficient_eq (hr : SplitRegular θ) (hc : EndoscopicMeasureStatement.{u})
    (hs : SplitMeasureStatement.{u}) (ht : ConnectedTamagawaStatement.{u}) :
    m.coefficient M N = r.coefficient M N := by
  rw [coefficient, coefficient, m.ratio_eq M r hr hc hs, m.tau_eq r ht]

theorem ST_eq (hG : IsConnectedReductive G) (ho : EndoscopicOrbitalStatement.{u})
    (hs : SplitMeasureStatement.{u}) (ht : ConnectedTamagawaStatement.{u})
    (f : A.FunctionSpace D) (hf : A.TestFunction D f) : m.ST f = r.ST f := by
  rw [ST, ST, m.tau_eq r ht]
  apply congrArg (_ * ·)
  apply tsum_congr
  intro z
  have e := (hs A.M.reductive (Iso.refl _)).1.unique m.split r.split
  have he := (((ho hG D A).2 z.val.out).2 z.val.out ((ha D A).1.refl _)
    (m.stable z) (r.stable z) f hf).2 r.dz r.split
  rw [term, term, value, value, e, he.2]

end Measures
end EllipticEndoscopy

end Langlands.Stabilization.TwistedElliptic
