import Langlands.Stabilization.StandardModel.DoubledFamilies

/-! # Realizing the doubled pairs with their original labels -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Tempered MokComponents DoubledFamilies

universe u i w r t l k

section

variable {C : ComponentTerms.{0,0}} (Q : MokSummed.GlobalFamilies.{0,0,i,i} C)
    (H : PlaceExpansion.{0,0,0,0,t,l,k} C) (Cv : ComponentTerms.{0,0})
    (memberV : Q.Fam → Cv.H) (levi : Cv.H → ℂ)
    (hH : FamilyPlace.Ready (Q.spectralWith (extra Q Cv memberV levi)) H)
    (hsur : Function.Surjective memberV) (hl : ∀ f, Cv.endo 1 f = levi f)
    (hid : ∀ Y, (Q.spectralWith (extra Q Cv memberV levi)).lhs Y =
      (1 / 8 : ℂ) * C.signedSum C.ell (Q.member Y))

include hH hsur hl hid

/-- The Arthur pair: the singleton elliptic set, the companion component `1` and the
added piece at `none`. -/
private theorem arthur_double (hsub : Subsingleton Cv.S) (x : C.S) (hell : C.ell = {x}) :
    Arthur Q H Cv memberV levi := by
  have hu : (Finset.univ : Finset Cv.S) = {1} := by
    ext y
    exact ⟨fun _ => Finset.mem_singleton.mpr (hsub.elim y 1), fun _ => Finset.mem_univ y⟩
  refine ⟨{ C := C, generic := hH.generic, x₁ := x, ell_eq := hell, Cv := Cv, x₁v := 1,
            univ_eq := hu, levi := levi, endo_eq_levi := hl,
            L := Q.spectralWith (extra Q Cv memberV levi), embeds := hH.embeds,
            memberV := memberV, memberV_surjective := hsur, companion := none,
            companion_eq := fun _ => rfl, lhs_eq := ?_, place := H,
            factorizes := hH.factorizes, expands := hH.expands,
            trivialOnlyAtOne := hH.trivialOnlyAtOne, regular := hH.regular,
            vanishing := hH.supplementary }, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  intro Y
  refine (hid Y).trans ?_
  rw [ComponentTerms.signedSum, hell, Finset.sum_singleton, hH.generic.2, MonoidHom.one_apply,
    Units.val_one, Int.cast_one, one_mul]
  rfl

/-- The Mok pair, retaining both component isomorphisms. -/
private theorem mok_double (hv : Cv.Generic) (hi : ∀ e, Q.iota e = 1 / 2)
    (loc : Case1 1 1 ≃* C.S) (locV : Case2 1 ≃* Cv.S)
    (hell : C.ell = (ell1 1 1).map loc.toEquiv.toEmbedding) :
    Mok Q H Cv memberV levi loc locV := by
  exact ⟨{ C := C, generic := hH.generic, loc := loc, ell_eq := hell,
           Cv := Cv, genericV := hv, locV := locV, Q := Q, iota_eq := hi,
           memberV := memberV, memberV_surjective := hsur, leviTerm := levi,
           descent := hl, identity := hid, P := H, factorizes := hH.factorizes,
           expands := hH.expands, trivialOnlyAtOne := hH.trivialOnlyAtOne,
           regular := hH.regular, supplementary := hH.supplementary },
    rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end

set_option maxHeartbeats 600000 in
/-- Both doubled pairs from the critical identity on the augmented spectral side. -/
theorem doubledFamilies : DoubledFamiliesStatement.{u,i,w,r,t,l,k} := by
  intro F _ _ K _ _ _ A N Z E W _ _ L a B P C' J φ M hs ha h g d D D' R _ R' _ ψ ψ' p p'
    X X' U he H levi Q Cv memberV hne hg hd hw hw' huniq hu hsub hv hsur hl hi hoff hH
  have hid := hi.doubled d X' levi hne (hg.elliptic _ hw) (hd.full _ hw' hu) hoff hv hsub hl
  obtain ⟨x, hx⟩ := hg.unique huniq
  refine ⟨arthur_double Q H Cv memberV levi hH hsur hl hid hsub x hx, ?_⟩
  intro hhalf loc locV hell
  exact mok_double Q H Cv memberV levi hH hsur hl hid hv hhalf loc locV (hg.labels 1 1 loc hell)

end Langlands.Stabilization.StandardModel
