module

public import StacksFrontier.Homology.Perfect.MinimalRepresentative.TrivialSummands
public import StacksFrontier.Homology.Perfect.MinimalRepresentative.LocalRing
public import StacksFrontier.Homology.Perfect.MinimalRepresentative.HomEquations
import all StacksFrontier.Homology.Perfect.MinimalRepresentative.ElementarySplitting
import all StacksFrontier.Homology.Perfect.MinimalRepresentative.TrivialSummands
import all StacksFrontier.Homology.Perfect.MinimalRepresentative.LocalRing
import all StacksFrontier.Homology.Perfect.MinimalRepresentative.HomEquations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Minimal representatives on a principal neighbourhood of a prime

The minimal free model over the local ring at a prime `p` descends to a principal neighbourhood of
`p`: a perfect object has there a bounded free representative whose ranks are the dimensions of
the cohomology of its derived fibre at `p` (`exists_away_bounded_free_complex_representing`,
[stacks 0BCD]), and a bounded below pseudo-coherent object whose derived fibre at `p` has no
cohomology below `a` is perfect there, with such a representative concentrated in degrees `≥ a`
(`exists_away_bounded_free_complex_representing_of_fibre_vanishing_below`, [stacks 0BYP]). Both
have general forms, suffixed `_of_datum`, for arbitrary total derived extension-of-scalars data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

open scoped TensorProduct ChangeOfRings

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace StacksDraft.Perfect

/-! ### Minimal free representatives near a prime -/

/-- The comparison between localization of modules and extension of scalars to the localized
ring, as a chosen isomorphism of functors. -/
private noncomputable def localizedModuleFunctorIsoExtendScalars
    {R : Type u} [CommRing R] (S : Submonoid R) :
    ModuleCat.localizedModuleFunctor.{max v u} S ≅
      ModuleCat.extendScalars.{u, u, max v u} (algebraMap R (Localization S)) :=
  (exists_extendScalars_iso_localizedModuleFunctor.{u, v} S).some.symm

set_option backward.isDefEq.respectTransparency false in
/-- Localizing a standard finite free module gives the standard finite free module of the same
rank over the localized ring. -/
private theorem localized_finite_free_iso {R : Type u} [CommRing R] (S : Submonoid R) (n : ℕ) :
    Nonempty (((ModuleCat.localizedModuleFunctor.{max v u} S).obj
      (ModuleCat.of R (ULift.{v} (Fin n → R)))) ≅
        ModuleCat.of (Localization S) (ULift.{v} (Fin n → Localization S))) := by
  let M := ModuleCat.of R (ULift.{v} (Fin n → R))
  let b : Module.Basis (Fin n) R M := (Pi.basisFun R (Fin n)).map ULift.moduleEquiv.symm
  have : IsLocalizedModule S (M.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule M S
  let bS := b.ofIsLocalizedModule (Localization S) S (M.localizedModuleMkLinearMap S)
  exact ⟨(bS.equivFun.trans ULift.moduleEquiv.symm).toModuleIso⟩

/-- Transport a complex along a termwise isomorphism, recording the transported differentials. -/
private theorem exists_complex_of_termwise_iso
    {C : Type*} [Category C] [Preadditive C]
    (P : CochainComplex C ℤ) (X : ℤ → C) (e : ∀ i, X i ≅ P.X i) :
    ∃ (d : ∀ i, X i ⟶ X (i + 1)) (hd : ∀ i, d i ≫ d (i + 1) = 0),
      Nonempty (CochainComplex.of X d hd ≅ P) := by
  let d (i : ℤ) := (e i).hom ≫ P.d i (i + 1) ≫ (e (i + 1)).inv
  have hd (i : ℤ) : d i ≫ d (i + 1) = 0 := by simp [d]
  refine ⟨d, hd, ⟨HomologicalComplex.Hom.isoOfComponents e ?_⟩⟩
  intro i j hij
  change i + 1 = j at hij
  subst j
  simp [CochainComplex.of_d, d]

/-- A bounded above complex of projectives computes derived extension of scalars to a
localization, so its termwise localization represents the derived localization. -/
private theorem localized_complex_represents_derivedExtensionScalars
    {R : Type u} [CommRing R] (S : Submonoid R)
    (Dloc : TotalDerivedExtensionScalars.{u, v, u}
      (algebraMap R (Localization S)))
    (P : CochainComplex (ModuleCat.{max v u} R) ℤ) (b : ℤ)
    [P.IsStrictlyLE b] [∀ i, Projective (P.X i)] :
    Nonempty (DerivedCategory.Q.obj
      (((ModuleCat.localizedModuleFunctor.{max v u} S).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) ≅ Dloc.functor.obj (DerivedCategory.Q.obj P)) := by
  have hc : IsIso (Dloc.comparison.app P) := Dloc.comparison_isIso_of_projective P b
  exact ⟨DerivedCategory.Q.mapIso
    ((NatIso.mapHomologicalComplex (localizedModuleFunctorIsoExtendScalars.{u, v} S)
      (ComplexShape.up ℤ)).app P) ≪≫ (@asIso _ _ _ _ (Dloc.comparison.app P) hc).symm⟩

/-- The standard finite free module of rank zero is a zero object. -/
private theorem isZero_standard_free_of_rank_zero {R : Type u} [CommRing R] (n : ℕ) (h : n = 0) :
    IsZero (ModuleCat.of R (ULift.{v} (Fin n → R))) := by
  subst h
  exact ModuleCat.isZero_of_subsingleton _

/-- A zero module over a field has dimension zero. -/
private theorem finrank_eq_zero_of_isZero {k : Type u} [Field k] {M : ModuleCat.{max v u} k}
    (h : IsZero M) : Module.finrank k M = 0 :=
  have := ModuleCat.subsingleton_of_isZero h
  Module.finrank_zero_of_subsingleton

/-- Outside a pair of bounds, the homology of a strictly bounded complex vanishes. -/
private theorem homology_isZero_of_not_mem_bounds
    {k : Type u} [Ring k] (Dc : CochainComplex (ModuleCat.{max v u} k) ℤ)
    (a b i : ℤ) (ha : Dc.IsStrictlyGE a) (hb : Dc.IsStrictlyLE b)
    (hi : i ∉ Set.Icc a b) : IsZero (Dc.homology i) := by
  rw [Set.mem_Icc, not_and_or, not_le] at hi
  rcases hi with hi | hi
  · exact (HomologicalComplex.ExactAt.of_isZero
      (Dc.isZero_of_isStrictlyGE a i hi)).isZero_homology
  · exact (HomologicalComplex.ExactAt.of_isZero
      (Dc.isZero_of_isStrictlyLE b i (by omega))).isZero_homology

/-- Over a field, a perfect object has finite-dimensional cohomology, nonzero in only finitely
many degrees. -/
private theorem finite_homology_and_support_of_isPerfect
    {k : Type u} [Field k] (Kk : DerivedCategory (ModuleCat.{max v u} k)) (hK : IsPerfect Kk) :
    (∀ i, Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) i).obj Kk)) ∧
      ∃ a b : ℤ, ∀ i, i ∉ Set.Icc a b →
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) i).obj Kk) := by
  obtain ⟨Dc, a, b, ha, hb, hfin, _, ⟨e⟩⟩ := hK
  let eH (i : ℤ) : Dc.homology i ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) i).obj Kk :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{max v u} k) i).app Dc).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) i).mapIso e.symm
  refine ⟨fun i => ?_, a, b, fun i hi => ?_⟩
  · let := finite_homology_of_finite_term.{u, v} Dc i (hfin i)
    exact Module.Finite.equiv (eH i).toLinearEquiv
  · exact (homology_isZero_of_not_mem_bounds.{u, v} Dc a b i ha hb hi).of_iso (eH i).symm

/-- The fibre of a perfect object at a prime has finite-dimensional cohomology, nonzero in only
finitely many degrees. -/
private theorem finite_fibre_homology_and_support
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (Dk : TotalDerivedExtensionScalars.{u, v, u} (algebraMap R p.ResidueField))
    (K : DerivedCategory (ModuleCat.{max v u} R)) (hK : IsPerfect K) :
    (∀ i, Module.Finite p.ResidueField
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} p.ResidueField) i).obj
        (Dk.functor.obj K))) ∧
      {i | Module.finrank p.ResidueField
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} p.ResidueField) i).obj
          (Dk.functor.obj K)) ≠ 0}.Finite := by
  obtain ⟨hfin, a, b, hab⟩ := finite_homology_and_support_of_isPerfect.{u, v}
    (Dk.functor.obj K) (isPerfect_totalDerived.{u, v} Dk hK)
  refine ⟨hfin, (Set.finite_Icc a b).subset ?_⟩
  intro i hi
  by_contra h
  exact hi (finrank_eq_zero_of_isZero.{u, v} (hab i h))

/-- Over a local ring a perfect object has a strictly bounded representative whose term in degree
`i` is free of rank the dimension of the `i`-th cohomology of its derived fibre. -/
private theorem exists_bounded_free_local_model
    {R : Type u} [CommRing R] [IsLocalRing R]
    (D : TotalDerivedExtensionScalars.{u, v, u} (IsLocalRing.residue R))
    (K : DerivedCategory (ModuleCat.{max v u} R)) (hK : IsPerfect K) :
    ∃ (P : CochainComplex (ModuleCat.{max v u} R) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
        (∀ i, Nonempty (P.X i ≅ ModuleCat.of R (ULift.{v} (Fin (Module.finrank
          (IsLocalRing.ResidueField R) ((DerivedCategory.homologyFunctor
            (ModuleCat.{max v u} (IsLocalRing.ResidueField R)) i).obj
              (D.functor.obj K))) → R)))) ∧
        Nonempty (DerivedCategory.Q.obj P ≅ K) := by
  obtain ⟨_, a, b, hab⟩ := finite_homology_and_support_of_isPerfect.{u, v}
    (D.functor.obj K) (isPerfect_totalDerived.{u, v} D hK)
  obtain ⟨_, c, _, P, hPc, ⟨hPX, hPK⟩, _⟩ :=
    exists_unique_boundedAbove_free_complex_representing_of_datum.{u, v} D K
      ((isPerfect_iff_pseudoCoherent_and_finiteTorDimension.{u, v} K).1.mp hK).1
  refine ⟨P, a, c, (CochainComplex.isStrictlyGE_iff P a).2 ?_, hPc, hPX, hPK⟩
  intro i hi
  have hz := hab i (by simp only [Set.mem_Icc]; omega)
  exact IsZero.of_iso (isZero_standard_free_of_rank_zero.{u, v} _
    (finrank_eq_zero_of_isZero.{u, v} hz)) (hPX i).some

/-- Over the local ring at a prime, a perfect object has a strictly bounded representative whose
term in degree `i` is free of rank the dimension of the `i`-th cohomology of the fibre at that
prime. -/
private theorem exists_bounded_free_atPrime_model
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (Dk : TotalDerivedExtensionScalars.{u, v, u} (algebraMap R p.ResidueField))
    (Dp : TotalDerivedExtensionScalars.{u, v, u}
      (algebraMap R (Localization.AtPrime p)))
    (Dres : TotalDerivedExtensionScalars.{u, v, u}
      (IsLocalRing.residue (Localization.AtPrime p)))
    (K : DerivedCategory (ModuleCat.{max v u} R)) (hK : IsPerfect K) :
    ∃ (P : CochainComplex (ModuleCat.{max v u} (Localization.AtPrime p)) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
        (∀ i, Nonempty (P.X i ≅ ModuleCat.of (Localization.AtPrime p)
          (ULift.{v} (Fin (Module.finrank p.ResidueField
            ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} p.ResidueField) i).obj
              (Dk.functor.obj K))) → Localization.AtPrime p)))) ∧
        Nonempty (DerivedCategory.Q.obj P ≅ Dp.functor.obj K) := by
  obtain ⟨P, a, b, ha, hb, hPX, hPK⟩ := exists_bounded_free_local_model.{u, v} Dres
    (Dp.functor.obj K) (isPerfect_totalDerived.{u, v} Dp hK)
  obtain ⟨e⟩ := totalDerived_comp_of_isPerfect.{u, v} Dp Dres
    (show TotalDerivedExtensionScalars.{u, v, u}
      ((IsLocalRing.residue (Localization.AtPrime p)).comp
        (algebraMap R (Localization.AtPrime p))) from Dk) hK
  refine ⟨P, a, b, ha, hb, fun i => ?_, hPK⟩
  have hr := ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} p.ResidueField) i).mapIso
    e).toLinearEquiv.finrank_eq
  rw [← hr]
  exact hPX i

set_option backward.isDefEq.respectTransparency false in
/-- The general form of [stacks 0BCD], for arbitrary total derived extension-of-scalars data: let
`R` be a commutative ring, `p` a prime of `R` and `K` a perfect object of `D(R)`. The dimensions
`dᵢ = dim_{κ(p)} Hⁱ(Dk.functor.obj K)` are finite and only finitely many of them are nonzero, and
there is an `f ∈ R` outside `p` together with a strictly bounded complex over `R_f` whose term in
degree `i` is free of rank exactly `dᵢ` and which represents `Df.functor.obj K` for every datum
`Df` along `R → R_f`.

The data `Dp` and `Dres` along `R → R_p` and `R_p → κ(p)` are used in the proof and do not appear
in the conclusion. The source statement, for the canonical data, is
`StacksDraft.Perfect.exists_away_bounded_free_complex_representing`. -/
theorem exists_away_bounded_free_complex_representing_of_datum
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (Dk : TotalDerivedExtensionScalars.{u, v, u} (algebraMap R p.ResidueField))
    (Dp : TotalDerivedExtensionScalars.{u, v, u}
      (algebraMap R (Localization.AtPrime p)))
    (Dres : TotalDerivedExtensionScalars.{u, v, u}
      (IsLocalRing.residue (Localization.AtPrime p)))
    (K : DerivedCategory (ModuleCat.{max v u} R)) (hK : IsPerfect K) :
    let k := p.ResidueField
    let H := fun i : ℤ =>
      (DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) i).obj (Dk.functor.obj K)
    (∀ i, Module.Finite k (H i)) ∧
      {i | Module.finrank k (H i) ≠ 0}.Finite ∧
      ∃ f : R, f ∉ p ∧
        ∀ Df : TotalDerivedExtensionScalars.{u, v, u}
            (algebraMap R (Localization.Away f)),
          ∃ (P : CochainComplex (ModuleCat.{max v u} (Localization.Away f)) ℤ) (a b : ℤ),
            P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
              (∀ i, Nonempty (P.X i ≅ ModuleCat.of (Localization.Away f)
                (ULift.{v} (Fin (Module.finrank k (H i)) → Localization.Away f)))) ∧
              Nonempty ((DerivedCategory.Q).obj P ≅ Df.functor.obj K) := by
  classical
  dsimp only
  let k := p.ResidueField
  let H (i : ℤ) := (DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) i).obj
    (Dk.functor.obj K)
  let r (i : ℤ) := Module.finrank k (H i)
  obtain ⟨hfin, hsupp⟩ := finite_fibre_homology_and_support.{u, v} p Dk K hK
  refine ⟨hfin, hsupp, ?_⟩
  obtain ⟨P, aP, bP, hPa, hPb, hPX, ⟨hPK⟩⟩ :=
    exists_bounded_free_atPrime_model.{u, v} p Dk Dp Dres K hK
  obtain ⟨L, aL, bL, hLa, hLb, hLfin, hLproj, ⟨hKL⟩⟩ := hK
  let := hLa
  let := hLb
  let := hPb
  let := hLfin
  let := hLproj
  have hLprojc (i : ℤ) : Projective (L.X i) := inferInstance
  let := hLprojc
  have hLfp (i : ℤ) : Module.FinitePresentation R (L.X i) :=
    Module.finitePresentation_of_projective R (L.X i)
  let := hLfp
  let S := p.primeCompl
  let F := ModuleCat.localizedModuleFunctor.{max v u} S
  let FL := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
  let X (i : ℤ) := ModuleCat.of R (ULift.{v} (Fin (r i) → R))
  have hXfp (i : ℤ) : Module.FinitePresentation R (X i) :=
    Module.finitePresentation_of_projective R (X i)
  let := hXfp
  have hPproj (i : ℤ) : Projective (P.X i) :=
    Projective.of_iso (hPX i).some.symm inferInstance
  let := hPproj
  have hFLproj (i : ℤ) : Projective (FL.X i) := by
    let e := (localizedModuleFunctorIsoExtendScalars.{u, v} S).app (L.X i)
    apply Projective.of_iso e.symm
    exact (ModuleCat.extendRestrictScalarsAdj _).map_projective (L.X i) inferInstance
  let := hFLproj
  have hFLLE : CochainComplex.IsStrictlyLE FL bL := by dsimp only [FL]; infer_instance
  let := hFLLE
  have hPKp : P.IsKProjective := CochainComplex.isKProjective_of_projective P bP
  let := hPKp
  have hFLKp : CochainComplex.IsKProjective FL := CochainComplex.isKProjective_of_projective FL bL
  let := hFLKp
  obtain ⟨hFL⟩ := localized_complex_represents_derivedExtensionScalars.{u, v} S Dp L bL
  obtain ⟨e⟩ := homotopyEquivOfDerivedIso.{u, v} P FL
    (hPK ≪≫ Dp.functor.mapIso hKL ≪≫ hFL.symm)
  let eX (i : ℤ) : F.obj (X i) ≅ P.X i :=
    (localized_finite_free_iso.{u, v} S (r i)).some ≪≫ (hPX i).some.symm
  obtain ⟨d, hd, ⟨eP⟩⟩ := exists_complex_of_termwise_iso P (fun i => F.obj (X i)) eX
  let T : Set ℤ := Set.Icc aL bL ∪ {i | r i ≠ 0}
  have hT : T.Finite := (Set.finite_Icc aL bL).union hsupp
  have hX (i : ℤ) (hi : i ∉ T) : IsZero (X i) := by
    have hr : r i = 0 := by simpa [T] using (not_or.mp hi).2
    exact isZero_standard_free_of_rank_zero.{u, v} _ hr
  have hLz (i : ℤ) (hi : i ∉ T) : IsZero (L.X i) := by
    have hi' : i ∉ Set.Icc aL bL := fun h => hi (Or.inl h)
    simp only [Set.mem_Icc, not_and_or, not_le] at hi'
    rcases hi' with hi' | hi'
    · exact L.isZero_of_isStrictlyGE aL i hi'
    · exact L.isZero_of_isStrictlyLE bL i (by omega)
  obtain ⟨s, Q, hQX, ⟨eQ⟩⟩ := exists_away_homotopy_model.{u, max v u} S L X T hT hX hLz d hd
    ((HomotopyEquiv.ofIso eP).trans e)
  obtain ⟨a, ha⟩ := hT.bddBelow
  obtain ⟨b, hb⟩ := hT.bddAbove
  refine ⟨s, s.property, fun Df => ?_⟩
  let G := ModuleCat.localizedModuleFunctor.{max v u} (Submonoid.powers (s : R))
  refine ⟨Q, a, b, ?_, ?_, ?_, ?_⟩
  · apply (CochainComplex.isStrictlyGE_iff Q a).2
    intro i hi
    rw [hQX]
    exact G.map_isZero (hX i (fun h => (not_le_of_gt hi) (ha h)))
  · apply (CochainComplex.isStrictlyLE_iff Q b).2
    intro i hi
    rw [hQX]
    exact G.map_isZero (hX i (fun h => (not_le_of_gt hi) (hb h)))
  · intro i
    rw [hQX]
    exact localized_finite_free_iso.{u, v} (Submonoid.powers (s : R)) (r i)
  · obtain ⟨eGL⟩ := localized_complex_represents_derivedExtensionScalars.{u, v}
      (Submonoid.powers (s : R)) Df L bL
    exact ⟨asIso (DerivedCategory.Q.map eQ.hom) ≪≫ eGL ≪≫ (Df.functor.mapIso hKL).symm⟩

/-- **Stacks 0BCD.** Let `R` be a commutative ring, `p` a prime of `R` and `K` a perfect object of
`D(R)`. The dimensions `dᵢ = dim_{κ(p)} Hⁱ(K ⊗ᴸ_R κ(p))` are finite and only finitely many of them
are nonzero, and there is an `f ∈ R` outside `p` together with a strictly bounded complex over
`R_f` whose term in degree `i` is free of rank exactly `dᵢ` and which represents
`K ⊗ᴸ_R R_f`. -/
@[stacks 0BCD]
theorem exists_away_bounded_free_complex_representing
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (K : DerivedCategory (ModuleCat.{max v u} R)) (hK : IsPerfect K) :
    let k := p.ResidueField
    let H := fun i : ℤ =>
      (DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) i).obj
        ((totalDerivedExtensionScalars.{u, u, v} (algebraMap R k)).functor.obj K)
    (∀ i, Module.Finite k (H i)) ∧
      {i | Module.finrank k (H i) ≠ 0}.Finite ∧
      ∃ f : R, f ∉ p ∧
        ∃ (P : CochainComplex (ModuleCat.{max v u} (Localization.Away f)) ℤ) (a b : ℤ),
          P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
            (∀ i, Nonempty (P.X i ≅ ModuleCat.of (Localization.Away f)
              (ULift.{v} (Fin (Module.finrank k (H i)) → Localization.Away f)))) ∧
            Nonempty ((DerivedCategory.Q).obj P ≅
              (totalDerivedExtensionScalars.{u, u, v}
                (algebraMap R (Localization.Away f))).functor.obj K) := by
  obtain ⟨hfin, hsupp, f, hf, hcont⟩ :=
    exists_away_bounded_free_complex_representing_of_datum.{u, v} p
      (totalDerivedExtensionScalars.{u, u, v} (algebraMap R p.ResidueField))
      (totalDerivedExtensionScalars.{u, u, v} (algebraMap R (Localization.AtPrime p)))
      (totalDerivedExtensionScalars.{u, u, v}
        (IsLocalRing.residue (Localization.AtPrime p))) K hK
  exact ⟨hfin, hsupp, f, hf,
    hcont (totalDerivedExtensionScalars.{u, u, v} (algebraMap R (Localization.Away f)))⟩

/-! ### Bounded free representatives of bounded below pseudo-coherent complexes -/

end StacksDraft.Perfect
