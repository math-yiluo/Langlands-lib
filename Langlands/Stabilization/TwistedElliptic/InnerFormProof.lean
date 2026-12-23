import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.Stabilization.TwistedElliptic.InnerFormPinning

/-! # Proof of the twisted inner form statement

Labesse III.2.1–III.2.2. `exists_closure_cochain` gives the quasi-split inner
form `H`, the isomorphism `e` over the algebraic closure and the cochain `u`;
`exists_pinnedTwist` gives the automorphism `ψ` of `H` preserving an
`F`-splitting and the point `r` with `e ∘ θ = Int(r) ∘ ψ ∘ e`;
`nonempty_twistedInnerForm_of_pinned` assembles the inner form, and
`twistedInnerForm_forall` proves the clause on every inner form.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- Every twisted chart of a connected reductive group over a field of
characteristic zero has a quasi-split chart with a twisted inner form, and every
twisted inner form is bijective on geometric points, intertwines both actions and
satisfies the descent equation. -/
theorem twistedInnerForm : TwistedInnerFormStatement.{u} := by
  intro F _ _ G hG θ
  refine ⟨?_, fun L D => twistedInnerForm_forall hG θ L D⟩
  obtain ⟨H, hH, e, u, hu_cont, hu⟩ := InnerFormCochain.exists_closure_cochain hG
  obtain ⟨ψ, r, d, i, hi, hc⟩ := exists_pinnedTwist hH θ e u hu
  exact ⟨⟨H, hH, ψ, ⟨d, i, hi⟩⟩,
    InnerFormCochain.nonempty_twistedInnerForm_of_pinned hH θ e u hu_cont hu ψ r
      ⟨d, i, hi⟩ hc⟩

end Langlands.Stabilization.TwistedElliptic
