import Langlands.TraceFormula.GroupSchemeCuspidalMultiPlaceTraceFactorizationStatement
import Langlands.TraceFormula.GroupSchemeCuspidalLocalOccurrenceProof
import Langlands.TraceFormula.MultiPlace.FiniteOccurrence
import Langlands.TraceFormula.MultiPlace.InfiniteOccurrence
import Langlands.TraceFormula.MultiPlace.SplitTrace

/-! # Simultaneous finite-place and archimedean trace factorization -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis Langlands.Archimedean

namespace Langlands.TraceFormula

open IsotypicTrace MultiPlace

open private isCompactOperator_fullAEL2CuspidalIntegratedAction
  from Langlands.TraceFormula.GroupSchemeCuspidalLocalOccurrenceProof

set_option maxHeartbeats 3000000 in
private theorem multiPlaceFactorization
    (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (places : Finset (Langlands.Global.FinitePlace F))
    [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    (μp : ∀ p : places, Measure (PlaceGroupPoints F G (.inr p.1))) [∀ p, (μp p).IsHaarMeasure]
    (μInf : Measure (InfiniteAdelicGroupPoints F G)) [μInf.IsHaarMeasure]
    (nu : Measure (AdelicGroupPoints F G)) [nu.IsHaarMeasure]
    {S : Type u} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
    (πc : AdelicGroupPoints F G →* (S →L[ℂ] S))
    (hcn : ∀ g x, ‖πc g x‖ = ‖x‖) (hcc : ∀ x, Continuous (fun a => πc a x))
    (P : Submodule ℂ S) [CompleteSpace P] (hP0 : P ≠ ⊥)
    (hPinv : ∀ g, ∀ x ∈ P, πc g x ∈ P)
    (hPirr : ∀ Q : Submodule ℂ S, Q ≤ P → IsClosed (Q : Set S) →
      (∀ g, ∀ x ∈ Q, πc g x ∈ Q) → Q = ⊥ ∨ Q = P)
    (hCompactS : ∀ (f : C_c(AdelicGroupPoints F G, ℂ))
      (hf : Integrable (f : AdelicGroupPoints F G → ℂ) Measure.haar),
      IsCompactOperator (Analysis.integratedIsometricAction Measure.haar πc hcn
        (fun x => (hcc x).aestronglyMeasurable) f hf))
    (hfinite : ∀ p : places, ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (PlaceGroupPoints F G (.inr p.1)) V) (_ : IsAdmissible ρ),
      ρ.IsIrreducible ∧ ∃ j₀ : V →ₗ[ℂ] S, j₀ ≠ 0 ∧ LinearMap.range j₀ ≤ P ∧
        ∀ y x, j₀ (ρ y x) = πc (ofPlace F G (.inr p.1) y) (j₀ x)) :
      ∃ (V : places → Type u) (_ : ∀ p, AddCommGroup (V p)) (_ : ∀ p, Module ℂ (V p))
        (ρ : ∀ p : places, Representation ℂ (PlaceGroupPoints F G (.inr p.1)) (V p))
        (hρ : ∀ p, IsAdmissible (ρ p))
        (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H)
        (σ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H))
        (hσnorm : ∀ g x, ‖σ g x‖ = ‖x‖)
        (hσmeas : ∀ x : H, AEStronglyMeasurable (fun g => σ g x) μInf),
        (∀ p, (ρ p).IsIrreducible) ∧
        (∀ p, ∃ j₀ : V p →ₗ[ℂ] S, j₀ ≠ 0 ∧ LinearMap.range j₀ ≤ P ∧
          ∀ y x, j₀ (ρ p y x) = πc (ofPlace F G (.inr p.1) y) (j₀ x)) ∧
        (∀ (p : places) (V' : Type u) [AddCommGroup V'] [Module ℂ V']
            (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr p.1)) V'),
          IsSmooth ρ' → ρ'.IsIrreducible →
          ∀ j : V' →ₗ[ℂ] S, j ≠ 0 → LinearMap.range j ≤ P →
            (∀ y x, j (ρ' y x) = πc (ofPlace F G (.inr p.1) y) (j x)) →
            ∃ E : V' ≃ₗ[ℂ] V p, ∀ y x, E (ρ' y x) = ρ p y (E x)) ∧
        Langlands.Archimedean.IsContinuousRepresentation σ ∧
        Langlands.Archimedean.IsTopologicallyIrreducible σ ∧
        (∃ jinf : H →ₗᵢ[ℂ] S, (∀ x, jinf x ∈ P) ∧
          ∀ g x, jinf (σ g x) = πc (ofInfinite F G g) (jinf x)) ∧
        (∀ (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
            (σ' : InfiniteAdelicGroupPoints F G →* (H' →L[ℂ] H')),
          Langlands.Archimedean.IsContinuousRepresentation σ' →
          (∀ g x, ‖σ' g x‖ = ‖x‖) →
          Langlands.Archimedean.IsTopologicallyIrreducible σ' →
          ∀ j : H' →L[ℂ] S, j ≠ 0 → (∀ x, j x ∈ P) →
            (∀ g x, j (σ' g x) = πc (ofInfinite F G g) (j x)) →
            ∃ E : H' ≃ₗᵢ[ℂ] H, ∀ g x, E (σ' g x) = σ g (E x)) ∧
        ∃ C : (AdelicGroupPoints F G → ℂ) → ℂ,
          ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μInf),
            let σf : H →L[ℂ] H :=
              Langlands.Analysis.integratedIsometricAction μInf σ hσnorm hσmeas finf hfinf
            IsTraceClass σf →
            ∀ (fs : ∀ p : places, SchwartzBruhat (PlaceGroupPoints F G (.inr p.1)))
              (fw : AdelicGroupPoints F G → ℂ),
              (∀ g y, fw (g * ofInfinite F G y) = fw g) →
              (∀ g (p : places) x, fw (g * ofPlace F G (.inr p.1) x) = fw g) →
              ∀ hf : Integrable (fun g => finf (infinite F G g) *
                  (∏ p : places, fs p (atPlace F G (.inr p.1) g)) * fw g) nu,
                let RPf : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L
                  Analysis.integratedIsometricAction nu πc hcn
                    (fun x => (hcc x).aestronglyMeasurable) _ hf ∘L
                    P.subtypeL
                IsTraceClass (E := (P : Submodule ℂ S)) RPf →
                  operatorTrace (E := (P : Submodule ℂ S)) RPf =
                    operatorTrace σf *
                      (∏ p : places, Character.distribution (μp p) (ρ p) (hρ p) (fs p)) *
                        C fw := by
  classical
  let act := restrictAction πc P hPinv
  let : SecondCountableTopologyEither (AdelicGroupPoints F G) P :=
    secondCountableTopologyEither_of_left _ _
  have hn (a : AdelicGroupPoints F G) (x : P) : ‖act a x‖ = ‖x‖ := hcn a x
  have hcont (x : P) : Continuous (fun a => act a x) := (hcc (x : S)).subtype_mk _
  have hirr := restrictAction_irreducible πc P hPinv hPirr
  have hinner (a : AdelicGroupPoints F G) (x y : P) :
      inner ℂ (act a x) (act a y) = inner ℂ x y :=
    (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (act a)).mp (hn a) x y
  have hcompress (m : Measure (AdelicGroupPoints F G)) (f : AdelicGroupPoints F G → ℂ)
      (hf : Integrable f m) :
      P.orthogonalProjectionOnto ∘L Analysis.integratedIsometricAction m πc hcn
          (fun x => (hcc x).aestronglyMeasurable) f hf
        ∘L P.subtypeL = Analysis.integratedIsometricAction m act hn
          (fun x => (hcont x).aestronglyMeasurable) f hf :=
    compression_integratedIsometricAction πc P hPinv m hcn
      (fun x => (hcc x).aestronglyMeasurable) hn (fun x => (hcont x).aestronglyMeasurable) f hf
  let haarG : Measure (AdelicGroupPoints F G) := Measure.haar
  have hcompact (f : C_c(AdelicGroupPoints F G, ℂ)) (hf : Integrable f haarG) :
      IsCompactOperator (Analysis.integratedIsometricAction haarG act hn
        (fun x => (hcont x).aestronglyMeasurable) f hf) := by
    rw [← hcompress haarG f hf]
    have h := hCompactS f hf
    exact (h.comp_clm P.subtypeL).clm_comp P.orthogonalProjectionOnto
  let : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP0
  obtain ⟨H, hH0, hHclosed, hHinv, hHirr⟩ :=
    exists_infiniteOccurrence F G act hn hcont μInf haarG hcompact
  let : CompleteSpace H := hHclosed.completeSpace_coe
  let : Nontrivial H := Submodule.nontrivial_iff_ne_bot.mpr hH0
  let actInf := act.comp (ofInfinite F G).toMonoidHom
  let σ := restrictAction actInf H hHinv
  have hσn (g : InfiniteAdelicGroupPoints F G) (x : H) : ‖σ g x‖ = ‖x‖ := hn _ x
  have hInfc (x : P) : Continuous fun g => actInf g x :=
    (hcont x).comp (ofInfinite F G).continuous
  have hσc (x : H) : Continuous fun g => σ g x := (hInfc (x : P)).subtype_mk _
  let : SecondCountableTopologyEither (InfiniteAdelicGroupPoints F G) H :=
    secondCountableTopologyEither_of_left _ _
  have hσm (x : H) : AEStronglyMeasurable (fun g => σ g x) μInf := (hσc x).aestronglyMeasurable
  have hirrσ : IsTopologicallyIrreducible σ :=
    ⟨inferInstance, restrictAction_irreducible actInf H hHinv hHirr⟩
  let Jinf : boundedIntertwiners σ actInf := ⟨H.subtypeL, fun _ _ => rfl⟩
  have hJinf : Jinf.val ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    intro h
    apply hx
    apply Subtype.ext
    exact congrArg (fun Z : H →L[ℂ] P => Z x) h
  have hInfSpan := span_boundedIntertwiners_eq_top act (ofInfinite F G).toMonoidHom σ
    (exists_infiniteSplit F G) hirr Jinf hJinf
  obtain ⟨Qinf, hQinf, htinf⟩ := exists_trace_replacement μInf actInf
    (fun g => hn (ofInfinite F G g)) hInfc σ hσn hσc hirrσ hInfSpan
  choose V addV modV ρ hρ hρi j hj0 hjP hj using hfinite
  let _ (p : places) : AddCommGroup (V p) := addV p
  let _ (p : places) : Module ℂ (V p) := modV p
  let actp (p : places) := act.comp (ofPlace F G (.inr p.1))
  have hpc (p : places) (x : P) : Continuous fun g => actp p g x :=
    (hcont x).comp (continuous_ofPlace F G _)
  let jP (p : places) : V p →ₗ[ℂ] P := (j p).codRestrict P (fun x => hjP p ⟨x, rfl⟩)
  have hjP0 (p : places) : jP p ≠ 0 := by
    intro h
    apply hj0 p
    ext1 x
    exact congrArg (fun D : V p →ₗ[ℂ] P => (D x : S)) h
  have hjPeq (p : places) (y : PlaceGroupPoints F G (.inr p.1)) (x : V p) :
      jP p (ρ p y x) = actp p y (jP p x) := Subtype.ext (hj p y x)
  have hFiniteTrace (p : places) :
      ∃ Q : P →L[ℂ] P, (∀ Y, (∀ g, Commute Y (actp p g)) → Commute Q Y) ∧
        ∀ f : SchwartzBruhat (PlaceGroupPoints F G (.inr p.1)),
          ReplacesLocalTrace (μp p) (actp p) (fun g => hn (ofPlace F G (.inr p.1) g))
            (hpc p) Q f (Character.distribution (μp p) (ρ p) (hρ p) f) :=
    exists_finite_trace_replacement act (ofPlace F G (.inr p.1)) hn (hpc p)
      (exists_split F G p.1) hirr (μp p) (ρ p) (hρ p) (hρi p) (jP p) (hjPeq p) (hjP0 p)
  choose Qp hQp htP using hFiniteTrace
  refine ⟨V, addV, modV, ρ, hρ, H, inferInstance, inferInstance, inferInstance, σ, hσn, hσm,
    hρi, fun p => ⟨j p, hj0 p, hjP p, hj p⟩, ?_, continuous_unitaryAction σ hσn hσc,
    hirrσ, ?_, ?_, ?_⟩
  · intro p V' _ _ ρ' hρ' hρ'i j' hj'0 hj'P hj'
    let J := j'.codRestrict P (fun x => hj'P ⟨x, rfl⟩)
    have hJ : J ≠ 0 := by
      intro h
      apply hj'0
      ext1 x
      exact congrArg (fun D : V' →ₗ[ℂ] P => (D x : S)) h
    exact isotypic_of_occurrence act (ofPlace F G (.inr p.1)) (ρ p) (μp p) hinner
      (hpc p) (exists_split F G p.1) hirr (hρ p) (hρi p) (jP p) (hjPeq p) (hjP0 p)
      ρ' hρ' hρ'i J (fun g x => Subtype.ext (hj' g x)) hJ
  · exact ⟨P.subtypeₗᵢ.comp H.subtypeₗᵢ, fun x => x.val.2, fun _ _ => rfl⟩
  · intro H' _ _ _ σ' _ hσ'n hirrσ' j' hj'0 hj'P hj'
    let J : boundedIntertwiners σ' actInf :=
      ⟨j'.codRestrict P hj'P, fun g x => Subtype.ext (hj' g x)⟩
    have hJ : J.val ≠ 0 := by
      intro h
      apply hj'0
      ext1 x
      exact congrArg (fun D : H' →L[ℂ] P => (D x : S)) h
    exact unitary_isotypy actInf σ σ' (fun g => hinner (ofInfinite F G g))
      (fun g => (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (σ g)).mp (hσn g))
      (fun g => (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (σ' g)).mp (hσ'n g)) hirrσ hirrσ' hInfSpan J hJ
  · let key := (Fintype.equivFin (Option places)).symm
    let proj (k : Fin (Fintype.card (Option places))) := selectedProjection (G := G) (key k)
    let inc (k : Fin (Fintype.card (Option places))) := selectedInsertion (G := G) (key k)
    let m (k : Fin (Fintype.card (Option places))) := selectedMeasure μInf μp (key k)
    let Q : Option places → P →L[ℂ] P
      | none => Qinf
      | some p => Qp p
    have hproj (k) (x : SelectedGroup (G := G) (key k)) (l) :
        proj l (inc k x) = Pi.mulSingle (M := fun j => SelectedGroup (G := G) (key j)) k x l := by
      by_cases eq : l = k
      · subst l
        rw [Pi.mulSingle_eq_same]
        exact selectedProjection_insert _ _
      · rw [Pi.mulSingle_eq_of_ne eq]
        exact selectedProjection_insert_of_ne (fun h => eq (key.injective h)) x
    have haway (k) (x : SelectedGroup (G := G) (key k)) (a : AdelicGroupPoints F G)
        (ha : proj k a = 1) : Commute (inc k x) a := selectedInsertion_commute_of_one _ _ _ ha
    have hQ (p : Option places) (Y : P →L[ℂ] P)
        (hY : ∀ g, Commute Y (act (selectedInsertion p g))) : Commute (Q p) Y := by
      cases p with
      | none => exact hQinf Y hY
      | some p => exact hQp p Y hY
    obtain ⟨C, hC⟩ := exists_splitTraceFunctional proj inc hproj haway m nu act hn hcont
      (Q ∘ key) (fun k => hQ (key k))
    refine ⟨C, ?_⟩
    intro finf hfinf
    dsimp only
    intro hfInf fs fw hfwInf hfwFin hf hTrace
    let weights : (p : Option places) → SelectedGroup (G := G) p → ℂ
      | none => finf
      | some p => fs p
    let chars : Option places → ℂ
      | none => operatorTrace (Analysis.integratedIsometricAction μInf σ hσn hσm finf hfinf)
      | some p => Character.distribution (μp p) (ρ p) (hρ p) (fs p)
    have hprod (g : AdelicGroupPoints F G) :
        (∏ k, weights (key k) (proj k g)) = finf (infinite F G g) *
          ∏ p : places, fs p (atPlace F G (.inr p.1) g) :=
      (key.prod_comp (fun p => weights p (selectedProjection p g))).trans (Fintype.prod_option _)
    have hchars : (∏ k, chars (key k)) = chars none * ∏ p : places, chars (some p) :=
      (key.prod_comp chars).trans (Fintype.prod_option chars)
    have hweight : (fun g => (∏ k, weights (key k) (proj k g)) * fw g) =
        fun g => finf (infinite F G g) * (∏ p : places, fs p (atPlace F G (.inr p.1) g)) * fw g :=
      funext fun g => congrArg (· * fw g) (hprod g)
    let test : AdelicGroupPoints F G → ℂ := fun g => (∏ k, weights (key k) (proj k g)) * fw g
    have hInt : Integrable test nu := by
      change Integrable (fun g => (∏ k, weights (key k) (proj k g)) * fw g) nu
      rwa [hweight]
    have hOp : Analysis.integratedIsometricAction nu act hn
        (fun x => (hcont x).aestronglyMeasurable) _ hf =
        integrate nu act hn (fun x => (hcont x).aestronglyMeasurable) test := by
      rw [integrate_eq nu act hn _ _ hInt]
      ext1 x
      simp only [Analysis.integratedIsometricAction_apply, test, congrFun hweight]
    have hR := (hcompress nu _ hf).trans hOp
    rw [hR] at hTrace ⊢
    have hLaw (p : Option places) :
        ReplacesLocalTrace (selectedMeasure μInf μp p) (act.comp (selectedInsertion p).toMonoidHom)
          (fun g => hn (selectedInsertion p g)) (fun x => (hcont x).comp (selectedInsertion p).continuous)
          (Q p) (weights p) (chars p) := by
      cases p with
      | none =>
        have ht := htinf finf
        change IsTraceClass (integrate μInf σ hσn hσm finf) → _ at ht
        rw [integrate_eq μInf σ hσn hσm finf hfinf] at ht
        exact ht hfInf
      | some p => exact htP p (fs p)
    have hInv (g : AdelicGroupPoints F G) (p : Option places)
        (x : SelectedGroup (G := G) p) : fw (g * selectedInsertion p x) = fw g := by
      cases p with
      | none => exact hfwInf g x
      | some p => exact hfwFin g p x
    have hh := hC (fun k => weights (key k)) (chars ∘ key) fw
      (fun k => hLaw (key k)) (fun g k => hInv g (key k)) hTrace
    rw [hh]
    exact congrArg (· * C fw) hchars

set_option maxHeartbeats 2500000 in
/-- The finite-place and archimedean characters split off simultaneously from the trace on
an irreducible cuspidal summand. -/
theorem groupSchemeCuspidalMultiPlaceTraceFactorization :
    GroupSchemeCuspidalMultiPlaceTraceFactorizationStatement.{u} := by
  intro F _ _ G _ _ hPD hG T i hi _ I _ e hc _ places _ _ _ _ μp _ μInf _ nu _
    S πc P _ hP0 hPinv hPirr
  let : SecondCountableTopologyEither (AdelicGroupPoints F G) S :=
    secondCountableTopologyEither_of_left _ _
  exact multiPlaceFactorization F G places μp μInf nu πc
    (norm_fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc)
    (fun x => (fullAEL2CuspidalOrbitMap F G hPD hG T i hi I e hc x).continuous)
    P hP0 hPinv hPirr
    (isCompactOperator_fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc)
    (fun p => groupSchemeCuspidalLocalOccurrence F G hPD hG T i hi I e hc p.1 P hP0 hPinv hPirr)

end Langlands.TraceFormula
