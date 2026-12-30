import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylRelated
import Langlands.Stabilization.TwistedElliptic.TransportCalculus

/-! # Reduction of the transport of the pre-endoscopic complex to its inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A geometric comparison of good indices admits lifts to the four tori. -/
def LiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (I J : PreIndex L),
    I.Good → J.Good → ∀ w : I.TorusMap J, I.Related J w → Nonempty (I.Lift J w)

/-- Every lift of a geometric comparison of good indices admits a correction. -/
def CorrectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (I J : PreIndex L),
    I.Good → J.Good → ∀ w : I.TorusMap J, I.Related J w →
      ∀ A : I.Lift J w, Nonempty A.Correction

/-- A lift and a correction induce a cochain transport of the complexes of adelic classes. -/
def InducedStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (I J : PreIndex L),
    I.Good → J.Good → ∀ w : I.TorusMap J, I.Related J w →
      ∀ (A : I.Lift J w) (B : A.Correction), ∃ φ, A.Induces B φ

/-- The composite of two induced transports is induced by the composite lift and some
correction of it. -/
def CompositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (I J K : PreIndex L),
    I.Good → J.Good → K.Good → ∀ (w : I.TorusMap J) (v : J.TorusMap K),
      I.Related J w → J.Related K v →
      ∀ (A : I.Lift J w) (A' : J.Lift K v) (B : A.Correction) (B' : A'.Correction)
        (φ : (preClasses I.P).Transport (preClasses J.P))
        (φ' : (preClasses J.P).Transport (preClasses K.P)),
        A.Induces B φ → A'.Induces B' φ' →
          ∃ B'' : (A.trans A').Correction, (A.trans A').Induces B'' (φ.comp φ')

/-- Every transport induced by a lift of an endoscopic Weyl element, with any
correction, is the identity on degree-zero classes. -/
def WeylTrivialStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (I : PreIndex L), I.Good →
    ∀ w ∈ I.Weyl, ∀ (A : I.Lift I w) (B : A.Correction)
      (φ : (preClasses I.P).Transport (preClasses I.P)), A.Induces B φ → ∀ z, φ.onH0 z = z

/-- Induced transports are continuous for the topologies coinduced by the edge maps. -/
def ContinuityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (I J : PreIndex L),
    I.Good → J.Good → ∀ w : I.TorusMap J, I.Related J w →
      ∀ (A : I.Lift J w) (B : A.Correction) (φ : (preClasses I.P).Transport (preClasses J.P)),
        A.Induces B φ → Continuous φ.onH0

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace PreIndex

/-- A composite of lifts whose comparison is an endoscopic Weyl element induces the
identity, so the second induced transport inverts the first. -/
theorem onH0_roundTrip (h6 : CompositionStatement.{u}) (h7 : WeylTrivialStatement.{u})
    {I J : PreIndex L} (hI : I.Good) (hJ : J.Good) {w : I.TorusMap J} {v : J.TorusMap I}
    (hw : I.Related J w) (hv : J.Related I v) (hm : w.trans v ∈ I.Weyl)
    (A : I.Lift J w) (A' : J.Lift I v) (B : A.Correction) (B' : A'.Correction)
    (φ : (preClasses I.P).Transport (preClasses J.P))
    (ψ : (preClasses J.P).Transport (preClasses I.P))
    (hφ : A.Induces B φ) (hψ : A'.Induces B' ψ) (z : I.Space) :
    ψ.onH0 (φ.onH0 z) = z := by
  obtain ⟨B'', h⟩ := h6 I J I hI hJ hI w v hw hv A A' B B' φ ψ hφ hψ
  have e := h7 I hI (w.trans v) hm (A.trans A') B'' (φ.comp ψ) h z
  rwa [CoeffComplex.Transport.onH0_comp] at e

omit [NumberField F] in
theorem self_trans_symm_mem {I J : PreIndex L} (w : I.TorusMap J) : w.trans w.symm ∈ I.Weyl := by
  rw [MulEquiv.self_trans_symm]
  exact one_mem _

end PreIndex

open PreIndex in
/-- The six inputs suffice once Weyl elements give comparisons of each good index with itself. -/
theorem endoscopicTransport_of_related
    (hR : ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (I : PreIndex L),
      I.Good → ∀ w ∈ I.Weyl, I.Related I w)
    (h3 : LiftStatement.{u})
    (h4 : CorrectionStatement.{u}) (h5 : InducedStatement.{u}) (h6 : CompositionStatement.{u})
    (h7 : WeylTrivialStatement.{u}) (h8 : ContinuityStatement.{u}) :
    EndoscopicTransportStatement.{u} := by
  intro F _ _ L I hI
  refine ⟨fun w hw => ?_, fun J hJ => ⟨fun w hw => ?_, fun w C hC => ?_, fun K hK w v C D hC hD => ?_⟩⟩
  · -- endoscopic Weyl elements
    have hr := hR I hI w hw
    refine ⟨hr, h3 I I hI hI w hr, fun A => ⟨h4 I I hI hI w hr A, fun B =>
      ⟨h5 I I hI hI w hr A B, fun φ hφ z => h7 I hI w hw A B φ hφ z⟩⟩⟩
  · -- existence of the canonical isomorphism
    obtain ⟨A⟩ := h3 I J hI hJ w hw
    obtain ⟨B⟩ := h4 I J hI hJ w hw A
    obtain ⟨φ, hφ⟩ := h5 I J hI hJ w hw A B
    have hw' := hw.symm
    obtain ⟨B'⟩ := h4 J I hJ hI w.symm hw' A.symm
    obtain ⟨ψ, hψ⟩ := h5 J I hJ hI w.symm hw' A.symm B'
    have h₁ := onH0_roundTrip h6 h7 hI hJ hw hw' (self_trans_symm_mem w) A A.symm B B' φ ψ hφ hψ
    have hm : w.symm.trans w ∈ J.Weyl := by
      rw [MulEquiv.symm_trans_self]
      exact one_mem _
    have h₂ := onH0_roundTrip h6 h7 hJ hI hw' hw hm A.symm A B' B ψ φ hψ hφ
    let C : I.Space ≃ₜ* J.Space :=
      { toFun := φ.onH0
        invFun := ψ.onH0
        left_inv := h₁
        right_inv := h₂
        map_mul' := map_mul φ.onH0
        continuous_toFun := h8 I J hI hJ w hw A B φ hφ
        continuous_invFun := h8 J I hJ hI w.symm hw' A.symm B' ψ hψ }
    refine ⟨C, ⟨A⟩, fun A₁ => ⟨h4 I J hI hJ w hw A₁, fun B₁ =>
      ⟨h5 I J hI hJ w hw A₁ B₁, fun φ₁ hφ₁ z => ?_⟩⟩⟩
    have e := onH0_roundTrip h6 h7 hI hJ hw hw' (self_trans_symm_mem w) A₁ A.symm B₁ B' φ₁ ψ
      hφ₁ hψ z
    change φ₁.onH0 z = φ.onH0 z
    rw [← h₂ (φ₁.onH0 z), e]
  · -- inverse
    obtain ⟨hw, hC⟩ := hC
    have hw' := hw.symm
    obtain ⟨A⟩ := hC.1
    obtain ⟨B⟩ := (hC.2 A).1
    obtain ⟨φ, hφ⟩ := ((hC.2 A).2 B).1
    have hφC := ((hC.2 A).2 B).2 φ hφ
    refine ⟨hw', ⟨A.symm⟩, fun A' => ⟨h4 J I hJ hI w.symm hw' A', fun B' =>
      ⟨h5 J I hJ hI w.symm hw' A' B', fun φ' hφ' z => ?_⟩⟩⟩
    have e := onH0_roundTrip h6 h7 hI hJ hw hw' (self_trans_symm_mem w) A A' B B' φ φ' hφ hφ'
      (C.symm z)
    rw [hφC, ContinuousMulEquiv.apply_symm_apply] at e
    exact e
  · -- composition
    obtain ⟨hw, hC⟩ := hC
    obtain ⟨hv, hD⟩ := hD
    have hw' := hw.symm
    have hv' := hv.symm
    obtain ⟨A⟩ := hC.1
    obtain ⟨B⟩ := (hC.2 A).1
    obtain ⟨φ, hφ⟩ := ((hC.2 A).2 B).1
    have hφC := ((hC.2 A).2 B).2 φ hφ
    obtain ⟨A'⟩ := hD.1
    obtain ⟨B'⟩ := (hD.2 A').1
    obtain ⟨φ', hφ'⟩ := ((hD.2 A').2 B').1
    have hφD := ((hD.2 A').2 B').2 φ' hφ'
    obtain ⟨Bi⟩ := h4 J I hJ hI w.symm hw' A.symm
    obtain ⟨ψ, hψ⟩ := h5 J I hJ hI w.symm hw' A.symm Bi
    obtain ⟨Bi'⟩ := h4 K J hK hJ v.symm hv' A'.symm
    obtain ⟨ψ', hψ'⟩ := h5 K J hK hJ v.symm hv' A'.symm Bi'
    have hm : v.symm.trans v ∈ K.Weyl := by
      rw [MulEquiv.symm_trans_self]
      exact one_mem _
    have r₁ := onH0_roundTrip h6 h7 hI hJ hw hw' (self_trans_symm_mem w) A A.symm B Bi φ ψ hφ hψ
    have r₂ := onH0_roundTrip h6 h7 hK hJ hv' hv hm A'.symm A' Bi' B' ψ' φ' hψ' hφ'
    have hwv := hw.trans hv
    refine ⟨hwv, ⟨A.trans A'⟩, fun A'' => ⟨h4 I K hI hK (w.trans v) hwv A'', fun B'' =>
      ⟨h5 I K hI hK (w.trans v) hwv A'' B'', fun φ'' hφ'' z => ?_⟩⟩⟩
    obtain ⟨B₁, k₁⟩ := h6 J I K hJ hI hK w.symm (w.trans v) hw' hwv A.symm A'' Bi B'' ψ φ''
      hψ hφ''
    obtain ⟨B₂, k₂⟩ := h6 J K J hJ hK hJ (w.symm.trans (w.trans v)) v.symm (hw'.trans hwv) hv'
      (A.symm.trans A'') A'.symm B₁ Bi' (ψ.comp φ'') ψ' k₁ hψ'
    have hm' : (w.symm.trans (w.trans v)).trans v.symm ∈ J.Weyl := by
      have e : (w.symm.trans (w.trans v)).trans v.symm = MulEquiv.refl _ := by
        apply MulEquiv.ext
        intro a
        simp
      rw [e]
      exact one_mem _
    have e := h7 J hJ _ hm' _ B₂ _ k₂ (φ.onH0 z)
    rw [CoeffComplex.Transport.onH0_comp, CoeffComplex.Transport.onH0_comp] at e
    change ψ'.onH0 (φ''.onH0 (ψ.onH0 (φ.onH0 z))) = φ.onH0 z at e
    rw [r₁] at e
    change φ''.onH0 z = D (C z)
    rw [← r₂ (φ''.onH0 z), e, hφC, hφD]

/-- The transport statement follows from the comparison of Weyl groups, the existence of
quasi-split realizations and the six inputs of this module. -/
theorem endoscopicTransport_of_inputs (hW : EndoscopicWeylStatement.{u})
    (hS : EndoscopicSpaceStatement.{u}) (h3 : LiftStatement.{u})
    (h4 : CorrectionStatement.{u}) (h5 : InducedStatement.{u}) (h6 : CompositionStatement.{u})
    (h7 : WeylTrivialStatement.{u}) (h8 : ContinuityStatement.{u}) :
    EndoscopicTransportStatement.{u} :=
  endoscopicTransport_of_related
    (fun _ hI _ hw => PreIndex.related_of_mem_weyl hW hS hI hw) h3 h4 h5 h6 h7 h8

/-- Conversely, the transport statement implies five of the six inputs. -/
theorem inputs_of_endoscopicTransport (h : EndoscopicTransportStatement.{u}) :
    LiftStatement.{u} ∧ CorrectionStatement.{u} ∧ InducedStatement.{u} ∧
      WeylTrivialStatement.{u} ∧ ContinuityStatement.{u} := by
  have canonical : ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
      (I J : PreIndex L), I.Good → J.Good → ∀ w : I.TorusMap J, I.Related J w →
        ∃ C, I.Canonical J w C := fun I J hI hJ w hw => ((h I hI).2 J hJ).1 w hw
  refine ⟨fun I J hI hJ w hw => ?_, fun I J hI hJ w hw A => ?_,
    fun I J hI hJ w hw A B => ?_, fun I hI w hw A B φ hφ z => ?_,
    fun I J hI hJ w hw A B φ hφ => ?_⟩
  · obtain ⟨C, hC⟩ := canonical I J hI hJ w hw
    exact hC.1
  · obtain ⟨C, hC⟩ := canonical I J hI hJ w hw
    exact (hC.2 A).1
  · obtain ⟨C, hC⟩ := canonical I J hI hJ w hw
    exact ((hC.2 A).2 B).1
  · exact (((h I hI).1 w hw).2.2 A).2 B |>.2 φ hφ z
  · obtain ⟨C, hC⟩ := canonical I J hI hJ w hw
    have e : (φ.onH0 : I.Space → J.Space) = C := funext (((hC.2 A).2 B).2 φ hφ)
    rw [e]
    exact C.continuous

end Langlands.Stabilization.TwistedElliptic
