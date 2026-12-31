import Langlands.Stabilization.TwistedElliptic.CriterionTorusReduction
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof
import Langlands.ClassFieldTheory.Global.ArchimedeanLocalHerbrand

/-! # Cocharacter conditions through completion -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField NumberField.LiesOver

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme GroupScheme.TorusPointsTensorGalois GroupScheme.StarActionFiniteStage
open ClassFieldTheory.Global FundamentalClass Global.AdelicFunctoriality
open scoped Global.AdelicFunctoriality.FiniteExtension Global.AdelicFunctoriality.InfiniteExtension

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1000000

/-- Over an archimedean field, invariant cocharacters for nontrivial complex
conjugation must be norms. The condition is empty over a complex field. -/
def ArchimedeanNorm {K : Type u} [Field K] (S : CommGroupScheme (Spec (CommRingCat.of K))) : Prop :=
  ∀ (M : Type u) [Field M] [Algebra K M] [FiniteDimensional K M] [IsAlgClosed M]
    (τ : Gal(M/K)), τ ≠ 1 → ∀ x : cocharacterLattice (baseChanged K M S),
    cocharacterLattice.galoisRepresentation K M S τ x = x →
      ∃ y, y + cocharacterLattice.galoisRepresentation K M S τ y = x

/-- Compare the lattice over a splitting field with that of an isomorphic
local torus, over a common overfield of the splitting field and local field. -/
theorem lattice_comparison (F E K M : Type u) [Field F] [Field E] [Field K] [Field M]
    [Algebra F E] [Algebra F K] [Algebra F M] [Algebra E M] [Algebra K M]
    [IsScalarTower F E M] [IsScalarTower F K M]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {S : CommGroupScheme (Spec (CommRingCat.of K))}
    (hT : IsSplitTorus (baseChanged F E T).toGrp) (e : baseChanged F K T ≅ S) :
    ∃ f : (latticeRepresentation F E T) ≃+ cocharacterLattice (baseChanged K M S),
      ∀ (σ : Gal(E/F)) (τ : Gal(M/K)),
      (∀ a : E, τ (algebraMap E M a) = algebraMap E M (σ a)) →
      ∀ x, f ((latticeRepresentation F E T).ρ σ x) =
        cocharacterLattice.galoisRepresentation K M S τ (f x) := by
  let i := AddEquiv.ofBijective (cocharacterLattice.towerExtension F E M T)
    (cocharacterLattice.towerExtension_bijective F E M T hT)
  let j := cocharacterLattice.congr (towerIsoOf (algebraBaseMap F K) (algebraBaseMap K M)
    T (algebraBaseMap F M) Lie.algebraBaseMap_tower)
  let k := cocharacterLattice.congr ((CommGroupScheme.baseChange (algebraBaseMap K M)).mapIso e)
  refine ⟨(i.trans j).trans k, fun σ τ h x => ?_⟩
  have hi := cocharacterLattice.towerExtension_galois F E M T hT σ (τ.restrictScalars F) h x
  have hj := cocharacterLattice.galoisRepresentation_scalarExtension F K M T
    (hT.baseChange_fieldTower F E M T.toGrp) τ (i x)
  exact (congrArg k ((congrArg j hi).trans hj)).trans
    (cocharacterLattice.galoisRepresentation_postcompose K M e.hom τ (j (i x))).symm

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Local anisotropy in cocharacter form kills the decomposition invariants. -/
theorem finite_cocharacters [IsGalois F E] (hT : IsSplitTorus (baseChanged F E T).toGrp)
    (v : HeightOneSpectrum (𝓞 F)) (q : HeightOneSpectrum (𝓞 E)) [q.asIdeal.LiesOver v.asIdeal]
    {S : CommGroupScheme (Spec (CommRingCat.of (v.adicCompletion F)))}
    (hS : IsTorus S.toGrp) (e : baseChanged F (v.adicCompletion F) T ≅ S)
    (h : ∀ y : cocharacterLattice S, y = 0)
    (x : latticeRepresentation F E T)
    (hx : ∀ d : CompletionGalois v q, (latticeRepresentation F E T).ρ (decompositionHom v q d) x = x) :
    x = 0 := by
  have : IsGalois (v.adicCompletion F) (q.adicCompletion E) := isGalois_adicCompletion v q
  have : IsAffineHom S.X.hom := hS.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨f,hf⟩ := lattice_comparison F E (v.adicCompletion F) (q.adicCompletion E) hT e
  have hy : f x ∈ (cocharacterLattice.galoisRepresentation (v.adicCompletion F)
      (q.adicCompletion E) S).invariants := by
    intro d
    rw [← hf (decompositionHom v q d) d (fun a => (algebraMap_decompositionHom v q d a).symm), hx]
  obtain ⟨y,hy'⟩ := (galoisInvariantLattices (v.adicCompletion F) (q.adicCompletion E) S).2.2 ⟨f x,hy⟩
  rw [h y, map_zero] at hy'
  apply f.injective
  exact (congrArg Subtype.val hy'.symm).trans f.map_zero.symm

omit [NumberField F] [NumberField E] in
open IdeleGaloisDescentProof in
private theorem extend_stabilizer (v : InfinitePlace F) (w : InfinitePlace E) [w.LiesOver v]
    (s : MulAction.stabilizer Gal(E/F) w) :
    ∃ τ : Gal(w.Completion/v.Completion), ∀ a : E,
      τ (algebraMap E w.Completion a) = algebraMap E w.Completion (s.val a) := by
  have h := (infinitePlaceEquiv_eq_self_iff s.val w).2 s.property
  have h' : (infinitePlaceEquiv s.val.toRingEquiv w).LiesOver v := h.symm ▸ inferInstanceAs (w.LiesOver v)
  have aux : ∀ (p : InfinitePlace E) [p.LiesOver v], p = w → ∀ r : p.Completion ≃+* w.Completion,
      (∀ a : E, r (algebraMap E p.Completion a) = algebraMap E w.Completion (s.val a)) →
      (∀ x : v.Completion, r (algebraMap v.Completion p.Completion x) =
        algebraMap v.Completion w.Completion x) →
      ∃ τ : Gal(w.Completion/v.Completion), ∀ a : E,
        τ (algebraMap E w.Completion a) = algebraMap E w.Completion (s.val a) := by
    rintro _ _ rfl r hr hc
    exact ⟨{ r with commutes' := hc }, hr⟩
  exact aux _ h (infiniteTransport s.val w) (infiniteTransport_coe s.val w)
    (infiniteTransport_completionMap s.val v w)

omit [NumberField F] [NumberField E] in
/-- A nonidentity element of the stabilizer gives a nonidentity automorphism
of the complex completion. Transfer its norm equation through the lattice comparison. -/
theorem infinite_cocharacters (hT : IsSplitTorus (baseChanged F E T).toGrp)
    (v : InfinitePlace F) (w : InfinitePlace E) [w.LiesOver v]
    {S : CommGroupScheme (Spec (CommRingCat.of v.Completion))}
    (e : baseChanged F v.Completion T ≅ S) (h : ArchimedeanNorm S)
    (s : MulAction.stabilizer Gal(E/F) w) (hs : s ≠ 1) (x : latticeRepresentation F E T)
    (hx : (latticeRepresentation F E T).ρ s.val x = x) :
    ∃ y, y + (latticeRepresentation F E T).ρ s.val y = x := by
  have hs' : s.val ≠ 1 := fun h => hs (Subtype.ext h)
  have hc := (eq_one_or_isConj_of_mem_stabilizer s.property).resolve_left hs'
  have hw := InfinitePlace.isComplex_iff.2 ((ComplexEmbedding.isConj_ne_one_iff hc).1 hs')
  let r := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  let : IsAlgClosed w.Completion := ⟨fun f => Polynomial.Splits.of_splits_map
    r.toRingHom (IsAlgClosed.splits _) (fun a _ => r.surjective a)⟩
  obtain ⟨τ,hτ⟩ := extend_stabilizer v w s
  have hn : τ ≠ 1 := by
    intro h1
    apply hs'
    ext a
    apply (algebraMap E w.Completion).injective
    rw [← hτ, h1]
    rfl
  have : IsScalarTower F E w.Completion := .of_algebraMap_eq fun a => by
    apply InfinitePlace.Completion.ext
    simp [InfinitePlace.Completion.algebraMap_toCompletion,
      UniformSpace.Completion.algebraMap_def, WithAbs.algebraMap_right_apply]
  obtain ⟨f,hf⟩ := lattice_comparison F E v.Completion w.Completion hT e
  obtain ⟨y,hy⟩ := h w.Completion τ hn (f x) ((hf s.val τ hτ x).symm.trans (congrArg f hx))
  obtain ⟨z,rfl⟩ := f.surjective y
  exact ⟨z, f.injective (by rw [map_add, hf s.val τ hτ, hy])⟩

end Langlands.Stabilization.TwistedElliptic.Adelic
