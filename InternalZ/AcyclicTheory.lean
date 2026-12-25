/-
The acyclic theory: every object is acyclic, so that there is no universal set.
-/
import InternalZ.Pairs
namespace IZ
universe u

namespace Str
variable {U : Type u} (A : Str U)
def Trans (t : U) : Prop := ∀ x, A.mem x t → A.Sub x t
/-- `x D y`: `x` belongs to every transitive set that includes `y`. -/
def Desc (x y : U) : Prop := ∀ t, A.Trans t → A.Sub y t → A.mem x t
/-- `x` is acyclic. -/
def Acyc (x : U) : Prop := ∀ y, A.Desc y x → ¬ A.Desc y y
end Str

/-- The acyclic theory: the axioms of `H_Z` without A4, for all stratified formulas, together with
acyclicity of all objects and transitive exclusion for the tiers. -/
structure IsHZA {U : Type u} (A : Str U) : Prop extends A.Core where
  sep : ∀ φ : Fm, φ.Stratified → ∀ v, A.Sep φ v
  rep : ∀ φ : Fm, φ.Stratified → ∀ v, A.Rep φ v
  acyc : ∀ x, A.Acyc x
  excl : ∀ p x y, A.Tier p → A.mem x p → A.Desc y x → ¬ A.mem y p

section
variable {U : Type u} {A : Str U}
/-- All objects are acyclic iff each is omitted by some transitive set that includes it. -/
theorem acyc_iff : (∀ x, A.Acyc x) ↔ ∀ x, ∃ t, A.Trans t ∧ A.Sub x t ∧ ¬ A.mem x t := by
  constructor
  · intro h x
    refine Classical.byContradiction fun hn => ?_
    have : A.Desc x x := fun t h1 h2 => Classical.byContradiction fun h3 => hn ⟨t, h1, h2, h3⟩
    exact h x x this this
  · intro h x y _ hy
    obtain ⟨t, h1, h2, h3⟩ := h y
    exact h3 (hy t h1 h2)
/-- The first formulation: no `y` with `y D x` and `x D y`. -/
theorem acyc_iff' : (∀ x, A.Acyc x) ↔ ∀ x, ¬ ∃ y, A.Desc y x ∧ A.Desc x y := by
  constructor
  · rintro h x ⟨y, h1, h2⟩
    exact h x x (fun t ht hs => h2 t ht (ht y (h1 t ht hs))) fun t ht hs => h2 t ht (ht y (h1 t ht hs))
  · exact fun h x y _ hy => h y ⟨y, hy, hy⟩
/-- There is no universal set. -/
theorem no_univ (h : ∀ x, A.Acyc x) : ¬ ∃ V, ∀ x, A.mem x V := fun ⟨V, hV⟩ => by
  obtain ⟨t, _, h2, h3⟩ := acyc_iff.1 h V
  exact h3 (h2 V (hV V))
theorem no_self (h : ∀ x, A.Acyc x) (x : U) : ¬ A.mem x x := fun hx => by
  obtain ⟨t, _, h2, h3⟩ := acyc_iff.1 h x
  exact h3 (h2 x hx)
/-- No set includes its own power set. -/
theorem no_pow (h : ∀ x, A.Acyc x) (x : U) : ¬ ∀ z, A.Sub z x → A.mem z x :=
  fun hx => no_self h x (hx x fun _ h => h)
end
end IZ
