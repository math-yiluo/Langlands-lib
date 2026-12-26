import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm
import Langlands.Stabilization.TwistedElliptic.TorusResolutionReduction
import Langlands.Stabilization.TwistedElliptic.StableModelGenerationProof
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.GroupScheme.RelativeLevi.LeviCoverDescent
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.SubgroupFunctor.CentralizerBaseChange
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.FieldCentralizerRepresentabilityProof
import Langlands.GroupScheme.NormalizerRepresentability
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.Rational.EnvelopeCentralizerGeometry
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Absolute.MaximalRankRadicalTorusIntersectionOfComplement
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeGaloisExactnessProof

/-! # Torus resolutions of a closed model of the stable centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

/-- Base change preserves the stability of a subgroup under an endomorphism. -/
theorem range_baseChange_comp_eq {S S' : Scheme.{u}} (b : S' ⟶ S) {T G : GroupScheme S}
    (x : T ⟶ G) (a : G ⟶ G) (h : SubgroupFunctor.range (x ≫ a) = SubgroupFunctor.range x) :
    SubgroupFunctor.range ((GroupScheme.baseChange b).map x ≫ (GroupScheme.baseChange b).map a) =
      SubgroupFunctor.range ((GroupScheme.baseChange b).map x) := by
  rw [← Functor.map_comp, ← SubgroupFunctor.range_baseChange, ← SubgroupFunctor.range_baseChange,
    h]

section General

variable {S : Scheme.{u}}

/-- If `range c` is the inverse image of `X` under `i`, then `range (c ≫ i)` is
`range i ⊓ X`. -/
theorem range_comp_eq_inf {C H G : GroupScheme S} (c : C ⟶ H) (i : H ⟶ G)
    (X : SubgroupFunctor G) (h : SubgroupFunctor.range c = X.comap i) :
    SubgroupFunctor.range (c ≫ i) = SubgroupFunctor.range i ⊓ X := by
  apply SubgroupFunctor.ext
  intro T
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≫ c.hom.hom ∈ (X.comap i).carrier T := h ▸ ⟨y, rfl⟩
    exact ⟨⟨y ≫ c.hom.hom, rfl⟩, hy⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩
    have hz' : z ∈ (SubgroupFunctor.range c).carrier T := h ▸ hz
    obtain ⟨y, rfl⟩ := hz'
    exact ⟨y, rfl⟩

end General

section DerivedCover

variable {k : Type u} [Field k] {G G' D C : GroupScheme (Spec (CommRingCat.of k))}

/-- A simply connected derived cover transports along an isomorphism of the ambient
group. -/
theorem isSimplyConnectedDerivedCover_comp_iso {d : D ⟶ G} {π : C ⟶ D}
    (h : IsSimplyConnectedDerivedCover d π) (e : G ≅ G') :
    IsSimplyConnectedDerivedCover (d ≫ e.hom) π := by
  refine ⟨IsConnectedReductive.of_iso e.symm h.isConnectedReductive, ⟨?_, ?_⟩,
    h.isSimplyConnectedCover⟩
  · have := isIso_left_of_iso e
    have : IsClosedImmersion d.hom.hom.left := h.isDerivedSubgroup.1
    change IsClosedImmersion (d.hom.hom.left ≫ e.hom.hom.hom.left)
    infer_instance
  · rw [MultiplicativeTypeGaloisExactness.range_comp_iso_hom, h.isDerivedSubgroup.2]
    exact derivedSubgroup_comap_iso e.symm

end DerivedCover

/-- Base change of the subgroup `S` of IV.1. -/
theorem toralCentralizer_baseChange {S S' : Scheme.{u}} (b : S' ⟶ S) {I G A : GroupScheme S}
    (i : I ⟶ G) (a : A ⟶ I) :
    (SubgroupFunctor.range i ⊓ (SubgroupFunctor.range (a ≫ i)).centralizer).baseChange b =
      SubgroupFunctor.range ((GroupScheme.baseChange b).map i) ⊓
        (SubgroupFunctor.range ((GroupScheme.baseChange b).map a ≫
          (GroupScheme.baseChange b).map i)).centralizer := by
  rw [SubgroupFunctor.inf_baseChange, SubgroupFunctor.centralizer_baseChange,
    SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, Functor.map_comp]

section ToralCentralizer

variable {k : Type u} [Field k] {I G : GroupScheme (Spec (CommRingCat.of k))}

/-- A homomorphism whose image lies in a subgroup functor `X` composes into `X`. -/
theorem range_le_of_comp_le {H H' : GroupScheme (Spec (CommRingCat.of k))}
    (f : H' ⟶ H) (g : H ⟶ G) (X : SubgroupFunctor G)
    (h : SubgroupFunctor.range (f ≫ g) ≤ X) :
    SubgroupFunctor.range f ≤ X.comap g := by
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  change (y ≫ f.hom.hom) ≫ g.hom.hom ∈ X.carrier U
  rw [Category.assoc]
  exact h U (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)

end ToralCentralizer

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}

set_option maxHeartbeats 1600000 in
omit [NumberField F] in
/-- A geometric Borel pair preserved by `q θ*` makes `q θ*` quasi-semisimple over the
algebraic closure. -/
theorem isQuasiSemisimple_of_preservedPair (P : L.PreservedPair q) :
    IsQuasiSemisimple L.twistClosure ((geomEquiv L.group).symm q) := by
  let K := AlgebraicClosure F
  let φ := algebraMap K (AlgebraicClosure K)
  have hφ : Function.Bijective φ := bijective_algebraMap_algebraicClosure_algebraicClosure
  let bc := GroupScheme.baseChange (toAlgebraicClosure K)
  obtain ⟨hB, hT, f, hf⟩ := P.pair
  have := L.reductiveClosure.smooth
  have := L.reductiveClosure.isAffineHom
  refine ⟨bc.obj P.borel, (CommGroupScheme.baseChange (toAlgebraicClosure K)).obj P.torus,
    bc.map P.b, bc.map P.t, ⟨IsBorelSubgroup.baseChange_of_bijective φ hφ hB,
      (maximalTorusBaseChange K (AlgebraicClosure K) _ P.torus P.t hT.1 hT.2.1).mp hT,
      bc.map f, (bc.map_comp f P.b).symm.trans (congrArg bc.map hf)⟩, ?_, ?_⟩
  · exact range_baseChange_comp_eq _ P.b _ P.preservesBorel
  · exact range_baseChange_comp_eq _ P.t _ P.preservesTorus

namespace StableModel

variable (M : StableModel L q)

/-- The identity component of a closed model of the stable centralizer is connected
reductive. -/
theorem identityComponent_reductive (hR : StableIdentityReductiveStatement.{u})
    (hq : Nonempty (L.PreservedPair q)) : IsConnectedReductive (identityComponent M.I) := by
  apply IsConnectedReductive.of_fieldExtension (K := AlgebraicClosure F)
  exact IsConnectedReductive.of_iso M.identityGeometricIso
    (hR L.reductiveClosure L.twistClosure _ (isQuasiSemisimple_of_preservedPair hq.some))

set_option maxHeartbeats 1600000 in
/-- The subgroup `S` of IV.1 for a closed model is closed, and its centralizer is a
maximal torus containing it. -/
theorem exists_torus (hT : StableToralCentralizerStatement.{u})
    (hq : Nonempty (L.PreservedPair q))
    {DI CI : GroupScheme (Spec (CommRingCat.of F))} {dI : DI ⟶ identityComponent M.I}
    {πI : CI ⟶ DI} (coverI : IsSimplyConnectedDerivedCover dI πI)
    {Ssc : CommGroupScheme (Spec (CommRingCat.of F))} {s : Ssc.toGrp ⟶ CI}
    (hs : IsMaximalTorus s) :
    (toralCentralizer M.i (s ≫ πI ≫ dI ≫ identityComponentι M.I)).IsClosedRepresentable ∧
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ L.group),
      IsMaximalTorus t ∧
      toralCentralizer M.i (s ≫ πI ≫ dI ≫ identityComponentι M.I) ≤
        SubgroupFunctor.range t ∧
      SubgroupFunctor.range t =
        (toralCentralizer M.i (s ≫ πI ≫ dI ≫ identityComponentι M.I)).centralizer := by
  set a := s ≫ πI ≫ dI ≫ identityComponentι M.I with ha
  let K := AlgebraicClosure F
  let b := toAlgebraicClosure F
  let bc := GroupScheme.baseChange b
  have hCI := coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hCI.smooth
  have := hCI.isAffineHom
  have : IsAffineHom L.group.X.hom := L.quasiSplit.isConnectedReductive.isAffineHom
  have : IsAffine L.group.X.left := isAffine_of_isAffineHom L.group.X.hom
  have : Mono M.i.hom.hom := M.closed.mono_overHom
  -- Over the algebraic closure.
  let ε := M.identityGeometricIso
  have coverK : IsSimplyConnectedDerivedCover (bc.map dI ≫ ε.hom) (bc.map πI) :=
    isSimplyConnectedDerivedCover_comp_iso (coverI.fieldBaseChange K) ε
  have hsK : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj Ssc) (bc.map s) :=
    (maximalTorusBaseChange F K CI Ssc s hs.1 hs.2.1).mp hs
  obtain ⟨-, T', t', hmaxT', hleT', hcentT', -⟩ := hT L.reductiveClosure L.twistClosure _
    (isQuasiSemisimple_of_preservedPair hq.some) _ _ _ _ coverK _ _ hsK
  have hcomp : bc.map (identityComponentι M.I) ≫ bc.map M.i =
      ε.hom ≫ identityComponentι _ ≫ L.stableInclusion q := by
    rw [← Functor.map_comp, M.identityGeometricIso_hom_comp]
  have hSK : (toralCentralizer M.i a).baseChange b =
      toralCentralizer (L.stableInclusion q)
        (bc.map s ≫ bc.map πI ≫ (bc.map dI ≫ ε.hom) ≫ identityComponentι _) := by
    unfold toralCentralizer
    rw [toralCentralizer_baseChange, M.geometric]
    congr 3
    simp only [ha, bc, Functor.map_comp, Category.assoc, hcomp]
  -- Closedness of `S` over the ground field.
  have hSscAff : IsAffineHom Ssc.X.hom := by
    have : IsClosedImmersion s.hom.hom.left := hs.2.1
    rw [← Over.w s.hom.hom]
    infer_instance
  obtain ⟨C₀, c₀, hc₀, hc₀closed⟩ :=
    fieldCentralizerRepresentability F Ssc M.I hSscAff a
  have hS : SubgroupFunctor.range (c₀ ≫ M.i) = toralCentralizer M.i a := by
    rw [range_comp_eq_inf c₀ M.i (torusCentralizer (a ≫ M.i)), toralCentralizer,
      torusCentralizer_eq_centralizer_range]
    rw [hc₀.2]
    exact torusCentralizer_eq_comap_of_mono a M.i
  have hSclosed : IsClosedSubgroup (c₀ ≫ M.i) := by
    have : IsClosedImmersion c₀.hom.hom.left := hc₀closed
    have : IsClosedImmersion M.i.hom.hom.left := M.closed
    change IsClosedImmersion (c₀.hom.hom.left ≫ M.i.hom.hom.left)
    infer_instance
  -- The centralizer of `S` over the ground field.
  obtain ⟨C, c, hcclosed, hcrep⟩ :=
    (hasClosedRepresentative_normalizer_centralizer_range (c₀ ≫ M.i) hSclosed).2
  have hrange : SubgroupFunctor.range (bc.map c) = SubgroupFunctor.range t' := by
    rw [← SubgroupFunctor.range_baseChange, hcrep.2, hS, SubgroupFunctor.centralizer_baseChange,
      hSK]
    exact hcentT'.symm
  let e := RelativeLevi.subgroupIsoOfRangeEq (bc.map c) t' (hcclosed.baseChange _)
    hmaxT'.2.1 hrange
  have he : e.hom ≫ t' = bc.map c := RelativeLevi.subgroupIsoOfRangeEq_hom_comp _ _ _ _ _
  have htorus : IsTorus C := IsTorus.of_baseChange (K := K) (IsTorus.of_iso e hmaxT'.1)
  let T : CommGroupScheme (Spec (CommRingCat.of F)) := { toGrp := C, comm := htorus.isCommMonObj }
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc (k := F) (K := K)
  have : Mono c.hom.hom := hcclosed.mono_overHom
  refine ⟨⟨C₀, c₀ ≫ M.i, ⟨hSclosed.mono_overHom, hS⟩, hSclosed⟩, T, c, ?_, ?_, hcrep.2.trans (by rw [hS])⟩
  · apply IsMaximalTorus.of_baseChange (K := K) hcclosed
    exact IsMaximalTorus.of_eq_iso_comp_comp_iso (T' := (CommGroupScheme.baseChange b).obj T)
      hmaxT' e (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id]; exact he.symm)
  · refine SubgroupFunctor.le_range_of_baseChange_le b c ?_
    rw [SubgroupFunctor.range_baseChange, hrange, hSK]
    exact hleT'

set_option maxHeartbeats 1600000 in
/-- Every closed model of the stable centralizer admits a torus resolution, given
the inputs of IV.1. -/
theorem torusResolution_nonempty (hR : StableIdentityReductiveStatement.{u})
    (hT : StableToralCentralizerStatement.{u}) (hL : DerivedCoverLiftStatement.{u})
    (hC : DerivedCoverMaximalTorusComapStatement.{u}) (hQ : TorusClosedQuotientStatement.{u})
    (hq : Nonempty (L.PreservedPair q)) : Nonempty (TorusResolution M.i) := by
  have hI := M.identityComponent_reductive hR hq
  obtain ⟨DI, CI, dI, πI, coverI⟩ :=
    simplyConnectedDerivedCoverExistence F (identityComponent M.I) hI
  obtain ⟨DG, CG, dG, πG, coverG⟩ :=
    simplyConnectedDerivedCoverExistence F L.group L.quasiSplit.isConnectedReductive
  obtain ⟨lift, square⟩ := hL F _ L.group DI CI DG CG dI πI dG πG coverI coverG
    (identityComponentι M.I ≫ M.i)
  have hCI := coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hCI.smooth
  have := hCI.isAffineHom
  obtain ⟨Ssc, s, maxSsc⟩ := maximalTorusExistence F CI
  obtain ⟨hSclosed, T, t, maxT, contains, centralizes⟩ :=
    M.exists_torus hT hq coverI maxSsc
  obtain ⟨Tsc, tsc, maxTsc, preimage⟩ := hC F L.group DG CG dG πG coverG T t maxT
  set a := s ≫ πI ≫ dI ≫ identityComponentι M.I with ha
  have hsq : s ≫ lift ≫ πG ≫ dG = a ≫ M.i := by
    rw [square, ha]
    simp only [Category.assoc]
  -- The map `Ssc → Tsc`.
  have hf : SubgroupFunctor.range (s ≫ lift) ≤ SubgroupFunctor.range tsc := by
    rw [preimage]
    refine range_le_of_comp_le _ _ _ ?_
    rw [Category.assoc, hsq]
    exact (range_comp_le_toralCentralizer M.i a).trans contains
  let f := maxTsc.2.1.isRepresentedBy_range.liftOfLE (s ≫ lift) hf
  have f_spec : f ≫ tsc = s ≫ lift := maxTsc.2.1.isRepresentedBy_range.liftOfLE_comp _ hf
  -- The map `Tsc → T`.
  have hr : SubgroupFunctor.range (tsc ≫ πG ≫ dG) ≤ SubgroupFunctor.range t := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ tsc.hom.hom ∈ (SubgroupFunctor.range tsc).carrier U :=
      SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [preimage] at hy
    change y ≫ tsc.hom.hom ≫ (πG ≫ dG).hom.hom ∈ (SubgroupFunctor.range t).carrier U
    rw [← Category.assoc]
    exact hy
  let r := maxT.2.1.isRepresentedBy_range.liftOfLE (tsc ≫ πG ≫ dG) hr
  have r_spec : r ≫ t = tsc ≫ πG ≫ dG := maxT.2.1.isRepresentedBy_range.liftOfLE_comp _ hr
  -- The quotient `V = T/S`.
  have hN := isClosedRepresentable_comap_of_le maxT.2.1 hSclosed contains
  obtain ⟨V, v, torusV, quotient⟩ := hQ F T maxT.1 _ hN
  refine ⟨⟨M.closed, DI, CI, DG, CG, dI, πI, dG, πG, coverI, coverG, lift,
    square, Ssc, s, maxSsc, T, t, maxT, contains, centralizes, Tsc, tsc, maxTsc, preimage,
    f, f_spec, r, r_spec, V, torusV, v, quotient, ?_⟩⟩
  intro U x
  have hmem : x ≫ f.hom.hom ≫ r.hom.hom ∈
      (SubgroupFunctor.range (kernelι v)).carrier U := by
    rw [quotient.2.2.2]
    change (x ≫ f.hom.hom ≫ r.hom.hom) ≫ t.hom.hom ∈ (toralCentralizer M.i a).carrier U
    have : f.hom.hom ≫ r.hom.hom ≫ t.hom.hom = (a ≫ M.i).hom.hom := by
      rw [← hsq]
      change (f ≫ r ≫ t).hom.hom = (s ≫ lift ≫ πG ≫ dG).hom.hom
      rw [r_spec, ← Category.assoc, f_spec, Category.assoc]
    rw [Category.assoc, Category.assoc, this]
    exact range_comp_le_toralCentralizer M.i a U (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
  have := (mem_range_kernelι_iff v _).mp hmem
  change x ≫ f.hom.hom ≫ r.hom.hom ≫ v.hom.hom = 1
  simpa only [Category.assoc] using this

end StableModel

end Langlands.Stabilization.TwistedElliptic
