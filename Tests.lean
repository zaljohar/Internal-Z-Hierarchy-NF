/-
Semantic checks that the definitions say what they should.
-/
import InternalZ
open IZ

/-- `x ∉ x` is not stratified. -/
example : ¬ (Fm.imp (.mem 0 0) .fls).Stratified := fun ⟨σ, h, _⟩ => by
  simp only [Fm.Strat] at h; omega
/-- `x ∈ y` is stratified. -/
example : (Fm.mem 0 1).Stratified := ⟨fun n => n, by simp [Fm.Strat]⟩
/-- `∃ u ∈ q, ∃ v ∈ q', u ∈ x ∧ v ∈ x ∧ u ∈ v` (written with `→`, `⊥`, `∀`) is not stratified. -/
example : ¬ (Fm.all 1 (.imp (.mem 1 3) (.all 2 (.imp (.mem 2 4)
    (.imp (.mem 1 0) (.imp (.mem 2 0) (.imp (.mem 1 2) .fls))))))).Stratified := by
  rintro ⟨σ, k, h1, l, h2, h3, h4, h5, _⟩
  simp [Fm.Strat, upd] at *; omega
/-- An unbounded quantifier is not tier-bounded. -/
example (Q) : ¬ (Fm.all 1 (.mem 0 1)).TB Q := id
/-- A quantifier bounded by a tier variable is tier-bounded. -/
example : (Fm.all 1 (.imp (.mem 1 2) (.mem 1 0))).TB (fun n => n = 2) :=
  ⟨rfl, by decide, rfl, trivial⟩
/-- Dropping stratification from the comprehension of `NF` is inconsistent (Russell), so
`IsNF` cannot be satisfied through an accident of the encoding of formulas. -/
example {K : Type} (E : K → K → Prop) (k : K)
    (comp : ∀ φ : Fm, ∀ v : Nat → K, ∃ y, ∀ x, E x y ↔ φ.sat E (upd v 0 x)) : False := by
  obtain ⟨y, hy⟩ := comp (.imp (.mem 0 0) .fls) (fun _ => k)
  have := hy y
  simp only [Fm.sat, upd, ite_true] at this
  exact (iff_not_self this).elim
/-- `NF` has no one-element model, and in particular `IsNF` is not trivially satisfiable. -/
example (E : Unit → Unit → Prop) : ¬ IsNF Unit E := fun h => by
  obtain ⟨y, hy⟩ := h.comp .fls ⟨fun _ => 0, trivial⟩ (fun _ => ())
  obtain ⟨z, hz⟩ := h.comp (.imp .fls .fls) ⟨fun _ => 0, trivial, trivial⟩ (fun _ => ())
  exact (hy ()).1 ((hz ()).2 id)
/-- In `H_Z` the only memberless objects are `∅` and the values of `e`. -/
example {U : Type} {A : Str U} (h : IsHZ A) (x : U) (hx : ¬ A.NE x) :
    x = A.emp ∨ ∃ a, A.mem a A.J ∧ A.App A.e a x :=
  Classical.byCases .inl fun hh => .inr ((h.e_ur x).1 fun hs => hs.elim hh hx)

/-! Deductive systems and explicit theories. -/
open IZ.FOL IZ.Sx

/-- The empty theory is consistent, so `Proves` is not trivial. -/
example : Con (L := L0) (fun _ => False) :=
  con_iff.2 ⟨Unit, ⟨fun c => c.elim, fun c => c.elim, fun _ _ => True⟩, ⟨()⟩, fun _ h => h.elim⟩
/-- Everything is provable from an inconsistent axiom. -/
example (p : Fml L0) : Proves (fun q => q = .fls) p :=
  .raa (.thy (p := .fls) .var rfl)
/-- The comprehension axiom for `x ∈ z` with parameter `z` is `∃y ∀x (x ∈ y ↔ x ∈ z)`. -/
example : comprAx (.mem 0 1) = ex (.all (#0 ∊ #1 ⟺ #0 ∊ #2)) := rfl
/-- The Separation axiom for `x ∈ z` is `∀a ∃b (b is a set ∧ ∀x (x ∈ b ↔ x ∈ a ∧ x ∈ z))`. -/
example : HAx.sep (.mem 0 1) =
    .all (ex (HAx.IsSet #0 ⋏ .all (#0 ∊ #1 ⟺ #0 ∊ #2 ⋏ #0 ∊ #3))) := rfl
/-- `NF` proves that there is a universal set. -/
example : Proves NF (ex (.all (#0 ∊ #1))) := complete fun U M hM v => by
  haveI : Nonempty U := ⟨v 0⟩
  obtain ⟨y, hy⟩ := ((nf_models M).1 hM).comp (.imp .fls .fls) ⟨fun _ => 0, trivial, trivial⟩ v
  exact (sat_ex M v _).2 ⟨y, fun x => (hy x).2 id⟩
/-- The relativization used to interpret `NF`: `x ∈ y` becomes `a ∈ J → x, y ∈ P(a) → x ∈ F(y)`. -/
example : (#0 ∊ #1 : Fml L0).rel = (#2 ∊ HAx.J ⟹
    conj (fun n => dom #n #2) 2 ⟹ #0 ∊ HAx.F #1) := rfl

/-- Acyclicity is not vacuous: a one-element structure whose element is its own singleton has an
object that is not acyclic. -/
example : ∃ A : Str Unit, ¬ ∀ x, A.Acyc x :=
  ⟨⟨fun _ _ => True, (), (), (), (), id⟩, fun h => no_self h () trivial⟩
/-- For a single object the condition `¬ x D x` is weaker than acyclicity: for `Ω = {Ω}` and
`x = {Ω, ∅}` (here `0 = Ω`, `1 = ∅`, `2 = x`). -/
example : ∃ (A : Str (_root_.Fin 3)) (x : _root_.Fin 3), ¬ A.Desc x x ∧ ¬ A.Acyc x := by
  let A : Str (_root_.Fin 3) := ⟨fun a b => (a = 0 ∧ b = 0) ∨ (a ≠ 2 ∧ b = 2), 1, 1, 1, 1, id⟩
  refine ⟨A, 2, fun h => ?_, fun h => ?_⟩
  · have := h 2 (fun x hx z hz => by simp only [A] at *; grind) (fun _ h => h)
    simp [A] at this
  · refine h 0 (fun t _ hs => hs 0 (by simp [A])) fun t _ hs => hs 0 (by simp [A])

/-! The starting theory of the direct proof. -/
/-- It excludes an object that is its own only element. -/
example (S : Unit → Prop) (j : Unit → Unit) : ¬ IsBoffa (fun _ _ => True) S j := fun h =>
  h.core.irrefl () trivial
/-- The theory of version 3 yields the starting theory, with the same `∈` and `j`, and the hierarchy. -/
example {M : Type} {E lower : M → M → Prop} {j : M → M} (h : IsBoffaZF E lower j) :
    IsBoffa E (fun _ => True) j ∧ ∃ (U : Type) (A : Str U), IsHZA A := ⟨Dir.zf_boffa h, Dir.zf_to_hza h⟩
