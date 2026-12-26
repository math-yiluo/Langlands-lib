import Langlands.Stabilization.TwistedElliptic.CoefficientConversion
import Langlands.Stabilization.Coefficient.FixedCoordinatesProof
import Langlands.Stabilization.Coefficient.KerOneProof
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The two cohomological descriptions of the connected covolume -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.CoefficientConversion

open GroupScheme Endoscopy Endoscopy.Data Endoscopy.Parameter Endoscopy.LocalDuality Coefficient

universe u v

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {X : Type} [AddCommGroup X] [Module.Finite ℤ X]
  {ρ : Representation ℤ Gal(AlgebraicClosure F/F) X}
  {hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))}

/-- The Tate–Nakayama identification for one resolution and the global duality
pairing on the localization kernel. The latter uses only the underlying set on
the nonabelian side. -/
def CentreDuality (hG : IsConnectedReductive G)
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X)
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))) : Prop :=
  letI := hG.smooth
  letI := hG.isAffineHom
  (∃ R : TorusResolution (𝟙 G),
    Nonempty (R.AmbientClassH1 ≃* Multiplicative (TorsionCoinvariants ρ))) ∧
  Nonempty (ShaOne G ≃ (Multiplicative (kerOne ρ hρ) →* ℂˣ))

namespace CentreDuality

variable {hG : IsConnectedReductive G} (h : CentreDuality hG ρ hρ)

include h

theorem kernel_card : Nat.card (ShaOne G) = Nat.card (kerOne ρ hρ) := by
  let _ := (kerOneFacts ρ hρ).1
  exact (Nat.card_congr h.2.some).trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative (kerOne ρ hρ)) ℂ)

theorem component_card (ht : ConnectedTamagawaStatement.{0}) :
    letI := hG.smooth
    letI := hG.isAffineHom
    ∀ R : TorusResolution (𝟙 G), Nat.card R.AmbientClassH1 = Nat.card (Components ρ) := by
  let _ := hG.smooth
  let _ := hG.isAffineHom
  intro R
  obtain ⟨S,⟨e⟩⟩ := h.1
  obtain ⟨hf,_,d,_⟩ := componentDuality ρ
  exact ((ht hG).2.2.1 R).2 S |>.trans <| (Nat.card_congr e.toEquiv).trans
    ((Nat.card_congr d.toEquiv).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity
        (Multiplicative (TorsionCoinvariants ρ)) ℂ)).symm

theorem order (ht : ConnectedTamagawaStatement.{0}) {t : ℝ} (htau : HasConnectedOrder hG t) :
    t = (tauOne ρ hρ : ℝ) := by
  obtain ⟨R,rfl⟩ := htau
  rw [h.component_card ht R, h.kernel_card, tauOne, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

theorem tamagawa_iff (ht : ConnectedTamagawaStatement.{0}) (dg : AdelicMeasure G) :
    IsConnectedTamagawa dg ↔ IsCovolume dg (tauOne ρ hρ : ℝ) := by
  constructor
  · rintro ⟨_,t,hc,ho⟩
    rwa [← h.order ht ho]
  intro hc
  refine ⟨hG,_,hc,?_⟩
  obtain ⟨R,_⟩ := h.1
  refine ⟨R,?_⟩
  rw [h.component_card ht R, h.kernel_card, tauOne, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

end CentreDuality

variable {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b} {L : QuasiSplitChart F}
  {A : EllipticEndoscopy L} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {ha : EndoscopicAutomorphismStatement.{0}} {hG : IsConnectedReductive G}

/-- The normalized measures on the two groups in terms of the actual fixed
matrix centres, including the localization kernels for their character models. -/
theorem fixed_covolumes (C : GlobalData F U) (ht : ConnectedTamagawaStatement.{0})
    (g : CentreDuality hG C.G.ρ C.G.smooth) (e : CentreDuality A.M.reductive C.H.ρ C.H.smooth)
    (dg : AdelicMeasure G) (dh : AdelicMeasure A.M.group) :
    (IsConnectedTamagawa dg ↔ IsCovolume dg ((componentOrder (fixedG B) : ℝ) / C.G.kernelOrder)) ∧
    (IsConnectedTamagawa dh ↔ IsCovolume dh ((componentOrder (fixedH U) : ℝ) / C.H.kernelOrder)) := by
  obtain ⟨_,_,_,hg,hh,_⟩ := fixedCoordinates C
  rw [hg, hh, g.tamagawa_iff ht, e.tamagawa_iff ht]
  simp only [CentreModel.kernelOrder, tauOne, Rat.cast_div, Rat.cast_natCast, iff_self, and_self]

/-- Compatible lifts of geometric and matrix automorphisms. Only outer classes
need have representatives among the lifts on the matrix side. -/
structure AutomorphismLifts (A : EllipticEndoscopy L) (U : EndoscopicDatum B b)
    (P : Type v) [Group P] where
  geometric : P →* A.Aut
  matrix : P →* U.aut
  onto : Function.Surjective geometric
  generate : matrix.range ⊔ U.outKernel.subgroupOf U.aut = ⊤
  inner : ∀ p, (geometric p).val ∈ A.I.Weyl ↔ (matrix p).val ∈ U.outKernel

variable {P : Type v} [Group P]

theorem AutomorphismLifts.outer (a : AutomorphismLifts A U P) :
    A.outerIndex = Nat.card U.Out := by
  have he : A.inner.comap a.geometric = (U.outKernel.subgroupOf U.aut).comap a.matrix := by
    ext p
    exact a.inner p
  rw [EllipticEndoscopy.outerIndex, ← A.inner.index_comap_of_surjective a.onto,
    he, Subgroup.index_comap, ← Subgroup.relIndex_sup_right, a.generate,
    Subgroup.relIndex_top_right, Subgroup.index_eq_card]

theorem invariants (m : A.Measures D ha) (M : EllipticMeasures hG θ) (C : GlobalData F U)
    (ht : ConnectedTamagawaStatement.{0}) (g : CentreDuality hG C.G.ρ C.G.smooth)
    (e : CentreDuality A.M.reductive C.H.ρ C.H.smooth) (a : AutomorphismLifts A U P) :
    Invariants m M C :=
  ⟨g.order ht M.ambient.choose_spec.choose_spec.2,
   e.order ht m.ambient.choose_spec.choose_spec.2, a.outer⟩

end Langlands.Stabilization.TwistedElliptic.CoefficientConversion
