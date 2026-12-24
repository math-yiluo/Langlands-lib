import Langlands.Stabilization.TwistedElliptic.AdmissibleTriple

/-! # Component indices in the endoscopic expansion -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L)

/-- Galois-fixed cosets of the stable centralizer in the full centralizer. -/
abbrev Components (p : Geom A.M.group) :=
  ComponentCount.Classes (A.stableGroup p) (fun y => y⁻¹ * p * y = p ∧
    ∀ σ : Gal F, y * (σ • y)⁻¹ ∈ A.stableGroup p)

def index (p : Geom A.M.group) : ℕ := Nat.card (A.Components p)

variable (D) (ha : EndoscopicAutomorphismStatement.{u})

def classIndex (z : A.Classes D ha) : ℕ := A.index z.out.val

end EllipticEndoscopy

namespace AdmissibleTriple

variable (U : AdmissibleTriple D)

/-- Inner automorphisms among the automorphisms at the conorm. -/
abbrev innerAt := U.A.inner.subgroupOf (U.A.autAt U.c)

/-- Restrict the Weyl group of the stable centralizer to the stabilizer. -/
def centralAt : Subgroup (U.A.autAt U.c) :=
  ((U.A.centralWeyl U.c).subgroupOf U.A.Aut).subgroupOf (U.A.autAt U.c)

/-- The two component identifications of Labesse IV.3.5. -/
def Compares : Prop :=
  U.centralAt ≤ U.innerAt ∧
  Nonempty ((U.A.autAt U.c ⧸ U.centralAt) ≃ U.pair.base.Fix U.pair.character) ∧
  Nonempty ((U.innerAt ⧸ U.centralAt.subgroupOf U.innerAt) ≃ U.A.Components U.point.val)

end AdmissibleTriple

/-- Weyl group comparison and transport of rational components for IV.3.5–6. -/
def EndoscopicIndexStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_ : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L),
    (∀ U : AdmissibleTriple D, U.Compares) ∧
    ∀ (A : EllipticEndoscopy L) (p : A.M.FPoints D),
      (∀ q : A.M.FPoints D, A.Stable p.val q.val → Nonempty (A.Components p.val ≃ A.Components q.val)) ∧
      ∀ (B : EllipticEndoscopy L) (e : A.M.group ≅ B.M.group),
        Nonempty (A.Components p.val ≃ B.Components (onPoints e.hom p.val))

namespace AdmissibleTriple

variable (hG : IsConnectedReductive G) (hi : EndoscopicIndexStatement.{u})
  (U : AdmissibleTriple D)

include hG hi

/-- The second identity of IV.3.5. -/
theorem index_factor : U.pair.base.pairIndex U.pair.character =
    U.A.outerAtIndex U.c * U.A.index U.point.val := by
  obtain ⟨hle,⟨e⟩,⟨f⟩⟩ := (hi hG D).1 U
  rw [SpecialData.pairIndex, EllipticEndoscopy.index, ← Nat.card_congr e, ← Nat.card_congr f,
    mul_comm, ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
  exact (Subgroup.relIndex_mul_index hle).symm

variable (B : EllipticEndoscopy L) (w : U.A.I.TorusMap B.I)
  (ha : EndoscopicAutomorphismStatement.{u})

theorem classIndex_eq (z : U.A.OrbitClasses B w D ha U.c) :
    B.classIndex D ha z.val = U.A.index U.point.val := by
  obtain ⟨_,p,⟨e,_,he⟩,hz⟩ := z.property
  have hp : B.Stable p.val z.val.out.val := Quotient.exact (hz.trans (Quotient.out_eq _).symm)
  obtain ⟨f⟩ := ((hi hG D).2 B p).1 z.val.out hp
  have h := ((hi hG D).2 U.A U.point).2 B e
  change Nonempty (_ ≃ B.Components (onPoints e.hom (U.A.M.incl U.c))) at h
  rw [he] at h
  exact Nat.card_congr (h.some.trans f).symm

omit hG hi in
theorem orbit_finite (ht : EndoscopicTransportStatement.{u}) (hy : EndoscopicWeylStatement.{u})
    (hs : EndoscopicEquivalenceStatement.{u}) (hw : U.A.Carries B w) :
    Finite (U.A.OrbitClasses B w D ha U.c) := by
  obtain ⟨e⟩ := U.A.orbit_bijection B w D ha ht hs hw U.rational
  let _ := U.A.aut_finite hy
  exact Finite.of_equiv _ e

/-- IV.3.6, transporting the orbit to any equivalent endoscopic pair. -/
theorem reciprocal_index (ht : EndoscopicTransportStatement.{u}) (hy : EndoscopicWeylStatement.{u})
    (hs : EndoscopicEquivalenceStatement.{u}) (hw : U.A.Carries B w) :
    (U.pair.base.pairIndex U.pair.character : ℂ)⁻¹ =
    (U.A.outerIndex : ℂ)⁻¹ * ∑' z : U.A.OrbitClasses B w D ha U.c,
      (B.classIndex D ha z.val : ℂ)⁻¹ := by
  let _ := U.orbit_finite B w ha ht hy hs hw
  let _ := Fintype.ofFinite (U.A.OrbitClasses B w D ha U.c)
  have hk := U.A.stable_class_count B w D ha ht hy hs hw U.rational
  have hm := Nat.pos_of_mul_pos_right (hk ▸ U.A.outerIndex_pos hy)
  have hn : (Nat.card (U.A.OrbitClasses B w D ha U.c) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [U.index_factor hG hi, hk, tsum_fintype]
  simp_rw [U.classIndex_eq hG hi B w ha]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]
  calc
    _ = ((U.A.outerAtIndex U.c : ℂ)⁻¹ * (U.A.index U.point.val : ℂ)⁻¹) * ((Nat.card (U.A.OrbitClasses B w D ha U.c) : ℂ)⁻¹ *
        (Nat.card (U.A.OrbitClasses B w D ha U.c) : ℂ)) := (by rw [inv_mul_cancel₀ hn, mul_one])
    _ = _ := by ring

end AdmissibleTriple

end Langlands.Stabilization.TwistedElliptic
