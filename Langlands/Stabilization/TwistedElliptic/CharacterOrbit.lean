import Langlands.Stabilization.TwistedElliptic.CharacterSection
import Langlands.Stabilization.StandardModel.TorusNormalizer

/-! # Equivalences after forgetting the pointwise marking -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Pointwise

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme AlgebraicFundamentalGroup GeometricRoot Elliptic Elliptic.DualRealization
  Elliptic.AdelicLocalization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
  ClassFieldTheory.Global TorusDual TorusClass Coefficient StandardModel
open Elliptic.GlobalTateNakayama TorusClass.AtLevel
open _root_.Langlands.Global
open private centralizer_iff from Langlands.Stabilization.TwistedElliptic.MarkedAmbient
open private refl from Langlands.Stabilization.TwistedElliptic.MatrixClasses

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A : EllipticEndoscopy L} {Idx : Type*} {V : Idx → Type*}
  [∀ j, Group (V j)] [∀ j, TopologicalSpace (V j)]

section General

variable {W : Type*} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) {i : ∀ j, V j →ₜ* W}
  {D E : GlobalEndoscopicDatum B b i}

private theorem dual_conj {x : ComplexGL B.n} (hx : D.IsEquivalence E x) (g : ComplexGL B.n) :
    g ∈ D.datum.dual ↔ x * g * x⁻¹ ∈ E.datum.dual := by
  change (g,(1 : W)) ∈ D.datum.group ↔ (x * g * x⁻¹,(1 : W)) ∈ E.datum.group
  rw [← hx.2.1, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv ConjAct.toConjAct,
    ConjAct.toConjAct_smul]
  simp only [MonoidHom.inl_apply, Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_inv, inv_one,
    mul_one, inv_mul_cancel, mul_assoc, inv_mul_cancel_left]

/-- An equivalence can be adjusted inside the target dual group to transport
one copy of the marking onto the other as a subgroup. -/
theorem equivalent_iff_normalizer
    (hd : D.datum.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) = P.mark.range)
    (he : E.datum.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) = P.mark.range)
    (ha : StandardModel.Algebraic E.datum.dual) :
    D.Equivalent E ↔ ∃ x ∈ Subgroup.normalizer (P.mark.range : Set _), D.IsEquivalence E x := by
  refine ⟨?_, fun ⟨x,_,hx⟩ => ⟨x,hx⟩⟩
  rintro ⟨x,hx⟩
  obtain ⟨hf, hn⟩ := A.H.isSplitTorus.free_finite_cocharacterLattice
  obtain ⟨p,w,hp⟩ := (P.target.model.isDual A.markedChoice).2.2.1
  have hS : IsMaximalMatrixTorus E.datum.dual (conjEmbed x P.mark).range :=
    isMaximalMatrixTorus_of_centralizer
      (isMatrixTorus_range (Module.finBasis ℤ (cocharacterLattice A.Mark)) _ _ w
        (conjEmbed_diag x P.mark p w hp)) (conjEmbed_centralizer x P.mark (dual_conj hx) hd)
  have hc : IsConnected (E.datum.dual : Set (ComplexGL B.n)) := by
    refine ⟨⟨1,E.datum.dual.one_mem⟩,?_⟩
    change IsPreconnected {g | MonoidHom.inl (ComplexGL B.n) W g ∈ E.datum.group}
    rw [E.datum.dual_eq]
    exact isPreconnected_connectedComponentIn
  obtain ⟨y,hy,hyS⟩ := matrixMaximalTorusConjugacy E.datum.dual ha hc _ _ hS
    (isMaximalMatrixTorus_of_centralizer P.maximal.1 he)
  have hy' : E.IsEquivalence E y := E.datum.dual_le_aut hy
  refine ⟨y*x, fun g => ?_, hx.trans hy'⟩
  change g ∈ P.mark.range ↔ y * x * g * (y * x)⁻¹ ∈ P.mark.range
  rw [show y * x * g * (y * x)⁻¹ = y * (x * g * x⁻¹) * y⁻¹ by group, ← hyS]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,conjEmbed_apply _ _ _⟩
  · rintro ⟨z,hz⟩
    rw [conjEmbed_apply] at hz
    exact ⟨z, mul_left_cancel (mul_right_cancel hz)⟩

theorem normalizes_fullMark (hP : P.AmbientMarking) {x : ComplexGL B.n} (hx : x ∈ B.dual)
    (hn : x ∈ Subgroup.normalizer (P.mark.range : Set _)) :
    x ∈ Subgroup.normalizer (P.fullMark.range : Set _) := by
  rw [← hP.centralizer]
  exact centralizer_iff hx hn

/-- The ambient Weyl set uses the full torus, whose centralizer in the dual
is itself. -/
theorem finite_fullWeyl : Finite (NormalizerEnumeration.classes B.dual P.fullMark.range) := by
  obtain ⟨hf, hn⟩ := (A.E.torus.choice.geometric_isSplitTorus
    (AlgebraicClosure F)).free_finite_cocharacterLattice
  let : Module.Free ℤ (cocharacterLattice (geometric A.E.torus.R.T)) := hf
  let : Module.Finite ℤ (cocharacterLattice (geometric A.E.torus.R.T)) := hn
  obtain ⟨p,w,hp⟩ := (P.ambient.model.isDual A.E.torus.choice).2.2.1
  have ht : IsMatrixTorus P.fullMark.range := isMatrixTorus_range
    (Module.finBasis ℤ (cocharacterLattice (geometric A.E.torus.R.T))) P.fullMark p w hp
  have hc := (P.ambient.model.isDual A.E.torus.choice).2.2.2.1
  rw [P.ambient.dual_eq] at hc
  apply TorusNormalizer.finite P.ambient.reductive.1 ht.chart.some
  exact (SigmaRecursion.neutral_le_self _).trans hc.le

end General

variable {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (hp : P.projection = S.toGalois.toMonoidHom)
  {K : Level F} (i : ∀ j, V j →ₜ* S.WeilGroup)
  (ht : SplitsAt A.E.torus.R.T K) (hP : P.AmbientMarking) (C : P.NormalSection)

local notation "D₀" => P.characterDatum S hp i ht hP C

theorem characterDatum_structure (χ : P.localCharacters S hp K i) :
    Reductive ((D₀) χ).val.datum.dual ∧
    ((D₀) χ).val.datum.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) = P.mark.range := by
  let R := P.liftCharacter S hp K χ.val
  have eq : ((D₀) χ).val.datum.dual = P.translatedH R.M :=
    P.translatedDatum_dual R.M hP (refl _) (R.sectionOfCharacter ht hP C)
  rw [eq]
  have hr := P.translatedH_reductive R.M hP
  exact ⟨hr, P.translated_centralizer R.M hP hr⟩

theorem characterDatum_equivalent_iff (χ ψ : P.localCharacters S hp K i) :
    ((D₀) χ).val.Equivalent ((D₀) ψ).val ↔ ∃ x ∈ Subgroup.normalizer (P.mark.range : Set _),
      ((D₀) χ).val.IsEquivalence ((D₀) ψ).val x := by
  have h := P.characterDatum_structure S hp i ht hP C
  exact P.equivalent_iff_normalizer (h χ).2 (h ψ).2 (h ψ).1.1

open NormalizerEnumeration

/-- Characters inducing the same unmarked global datum as `ψ`. -/
def characterFibre (ψ : P.localCharacters S hp K i) : Set (P.localCharacters S hp K i) :=
  {χ | ((D₀) χ).val.Equivalent ((D₀) ψ).val}

local notation "Fib" => P.characterFibre S hp i ht hP C

/-- Two transporters into one datum with the same ambient Weyl class
necessarily have the same source character. -/
theorem character_eq_of_coset_eq {χ χ' ψ : P.localCharacters S hp K i} {x y : ComplexGL B.n}
    (hx : ((D₀) χ).val.IsEquivalence ((D₀) ψ).val x)
    (hy : ((D₀) χ').val.IsEquivalence ((D₀) ψ).val y)
    (hxy : coset P.fullMark.range x = coset P.fullMark.range y) : χ = χ' := by
  have h := same.mp hxy
  rw [← hP.centralizer] at h
  exact ((P.characterDatum_marked_iff S hp i ht hP C C χ' χ).mp
    ⟨x⁻¹ * y, h.2, hy.trans hx.symm⟩).symm

/-- One choice of equivalence per source embeds the fibre in the finite
ambient Weyl set. -/
theorem characterFibre_bound (ψ : P.localCharacters S hp K i) :
    (Fib ψ).Finite ∧ Nat.card (Fib ψ) ≤ Nat.card (classes B.dual P.fullMark.range) := by
  let := P.finite_fullWeyl
  choose x hn hx using fun χ : Fib ψ =>
    (P.characterDatum_equivalent_iff S hp i ht hP C χ.val ψ).mp χ.property
  let f : Fib ψ → classes B.dual P.fullMark.range := fun χ =>
    ⟨coset P.fullMark.range (x χ), x χ, (hx χ).1, P.normalizes_fullMark hP (hx χ).1 (hn χ), rfl⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (P.character_eq_of_coset_eq S hp i ht hP C (hx _) (hx _) (congrArg Subtype.val h))
  exact ⟨Finite.of_injective f hf, Nat.card_le_card_of_injective f hf⟩

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
