import Langlands.TraceFormula.TwistedDiscrete.LowRankTraceClass
import Langlands.Global.AdelicIntertwiningStandardizationProof
import Langlands.Global.AdelicGroupParabolicSpectrumReduction
import Langlands.Global.EisensteinConstantTerm.Points

/-! # The inducing Levis in relative semisimple rank at most one -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre hiding rationalSubgroup

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))} {p : P ⟶ G} {l : M ⟶ P}

/-- An isomorphism of the Levi with the ambient group gives the entire rational image. -/
theorem parabolicLeviRationalImage_eq_of_isIso [IsIso (l ≫ p)] :
    parabolicLeviRationalImage F p l = rationalSubgroup F G := by
  refine le_antisymm (rationalImage_le_rationalSubgroup (l ≫ p)) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, map_rational_inv_of_isIso (p := l ≫ p) x⟩

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  (fam : StandardParabolicFamily F G)

/-- Standardize both maps of a rational Levi pair. Properness of its rational image
excludes the full standard index. -/
theorem exists_proper_standardLevi_iso (hp : IsParabolicSubgroup p)
    (hl : IsRationalLeviSubgroup l) (hproper : parabolicLeviRationalImage F p l ≠ rationalSubgroup F G) :
    ∃ Q : StandardIndex F G fam.i fam.ν, Q ≠ fam.top ∧ Nonempty (fam.M Q ≅ M) := by
  obtain ⟨U, u, hu, -⟩ := hl.exists_unipotentRadical
  obtain ⟨Q, s, e, m, he, -, -⟩ := fam.exists_standardConjugate p u l hp hu hl
  refine ⟨Q, ?_, ⟨m⟩⟩
  intro hQ
  subst Q
  let : IsIso (fam.p fam.top) := fam.isIso_topParabolic
  let : IsIso (p ≫ (G.innerIso s).hom) := IsIso.of_isIso_fac_left he
  let : IsIso p := IsIso.of_isIso_comp_right p (G.innerIso s).hom
  let : IsIso l := hl.isIso_of_isIso_parabolic (p := p) fam.connectedReductive
  exact hproper parabolicLeviRationalImage_eq_of_isIso

/-- In relative semisimple rank at most one, any proper rational Levi is isomorphic
to the minimal standard Levi. -/
theorem nonempty_minimalLevi_iso_of_proper (hr : (simpleRelativeRoots fam.i fam.ν).Subsingleton)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hproper : parabolicLeviRationalImage F p l ≠ rationalSubgroup F G) :
    Nonempty (fam.M fam.bot ≅ M) := by
  obtain ⟨Q, hQ, hm⟩ := exists_proper_standardLevi_iso fam hp hl hproper
  have hbot : Q = fam.bot := by
    apply Subtype.ext
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro α hα
    exact hQ (Subtype.ext (Set.Subset.antisymm Q.property (fun β hβ =>
      (hr (Q.property hα) hβ) ▸ hα)))
  rwa [hbot] at hm

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

/-- Compactness passes through the actual Levi isomorphism and the identification
of the norm-one rational quotient with the canonical quotient. -/
theorem compactSpace_canonical_of_properLevi (hr : (simpleRelativeRoots fam.i fam.ν).Subsingleton)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hproper : parabolicLeviRationalImage F p l ≠ rationalSubgroup F G) :
    CompactSpace (CanonicalQuotient F M) := by
  obtain ⟨e⟩ := nonempty_minimalLevi_iso_of_proper fam hr hp hl hproper
  let := fam.compactSpace_normOneRationalQuotient_bot
  have hc : Continuous (normOneQuotientIso e) := by
    apply (LeftCosetSpace.continuous_iff (rationalNormOneSubgroup F (fam.M fam.bot))).mpr
    exact (LeftCosetSpace.continuous_mk (rationalNormOneSubgroup F M)).comp
      (normOnePointsIso e).continuous
  let := (normOneQuotientIso e).surjective.compactSpace hc
  let v := canonicalNormOneQuotientHomeomorph F M hl.isConnectedReductive
  exact v.surjective.compactSpace v.continuous

/-- The canonical discrete trace estimate for every proper inducing Levi in low rank. -/
theorem canonicalTraceClass_of_properLevi (hr : (simpleRelativeRoots fam.i fam.ν).Subsingleton)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hproper : parabolicLeviRationalImage F p l ≠ rationalSubgroup F G) :
    CanonicalDiscreteTraceClass hl.isConnectedReductive := by
  let := compactSpace_canonical_of_properLevi fam hr hp hl hproper
  exact canonicalDiscreteTraceClass_of_compact

/-- The ordinary discrete trace estimate on the groups inducing all proper terms,
with properness measured by principal rational images. -/
def ProperLeviTraceClass (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
  ∀ {P M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] {p : P ⟶ G} {l : M ⟶ P},
    IsParabolicSubgroup p → ∀ hl : IsRationalLeviSubgroup l,
    parabolicLeviRationalImage F p l ≠ rationalSubgroup F G →
      CanonicalDiscreteTraceClass hl.isConnectedReductive

/-- The proper terms in rank at most one require no analytic assumptions. -/
theorem properLeviTraceClass_of_subsingleton (hr : (simpleRelativeRoots fam.i fam.ν).Subsingleton) :
    ProperLeviTraceClass F G := by
  intro P M _ _ p l hp hl hproper
  exact canonicalTraceClass_of_properLevi fam hr hp hl hproper

/-- Count the canonical discrete spectrum of the inducing group at any fixed
smooth dimension, simultaneously for all compact open finite levels. -/
theorem nonempty_countedSpectrum_of_properLevi (hr : (simpleRelativeRoots fam.i fam.ν).Subsingleton)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hproper : parabolicLeviRationalImage F p l ≠ rationalSubgroup F G)
    {d : ℕ} (hs : SmoothOfRelativeDimension d M.X.hom) :
    Nonempty (CountedDiscreteSpectrum hs
      (canonicalL2RightAction F M centralSplitTorusCharacter hl.isConnectedReductive)) :=
  (nonempty_countedSpectrum_iff_canonicalTraceClass hs).mpr
    (canonicalTraceClass_of_properLevi fam hr hp hl hproper)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
