/-
The theory `H_Z` (internally integer-indexed coherent power hierarchy) and its
tier-bounded fragment `H_Z^-`, as classes of structures.
-/
import InternalZ.Syntax
namespace IZ
universe u

/-- Structures for the language `∈, ∅, J, P, e, F`. -/
structure Str (U : Type u) where
  mem : U → U → Prop
  emp : U
  J : U
  P : U
  e : U
  F : U → U

namespace Str
variable {U : Type u} (A : Str U)

/-- `x` is nonempty. -/
def NE (x : U) : Prop := ∃ y, A.mem y x
/-- `x` is a set: `∅` or nonempty.  Other objects are urelements. -/
def IsSet (x : U) : Prop := x = A.emp ∨ A.NE x
def Sub (x y : U) : Prop := ∀ z, A.mem z x → A.mem z y
/-- `s = {a}`. -/
def Sing (s a : U) : Prop := ∀ z, A.mem z s ↔ z = a
/-- `s = {a, b}`. -/
def UPair (s a b : U) : Prop := ∀ z, A.mem z s ↔ z = a ∨ z = b
/-- `p` is the Kuratowski pair of `a` and `b`. -/
def OPair (p a b : U) : Prop := ∀ z, A.mem z p ↔ A.Sing z a ∨ A.UPair z a b
/-- `⟨a, y⟩ ∈ f`. -/
def App (f a y : U) : Prop := ∃ p, A.mem p f ∧ A.OPair p a y
/-- `f` is a function (a set of ordered pairs) with domain `J`. -/
def FunJ (f : U) : Prop := A.IsSet f ∧
  (∀ p, A.mem p f → ∃ a y, A.mem a A.J ∧ A.OPair p a y) ∧
  ∀ a, A.mem a A.J → ∃ y, A.App f a y ∧ ∀ y', A.App f a y' → y' = y
/-- Tarski's definition of finiteness. -/
def Finite (x : U) : Prop := ∀ Y, A.NE Y → (∀ y, A.mem y Y → A.IsSet y ∧ A.Sub y x) →
  ∃ y, A.mem y Y ∧ ∀ z, A.mem z Y → A.Sub z y → A.Sub y z
/-- `p` is a tier `P(a)`, `a ∈ J`. -/
def Tier (p : U) : Prop := ∃ a, A.mem a A.J ∧ A.App A.P a p
/-- `x` is hierarchical. -/
def Hier (x : U) : Prop := ∃ p, A.Tier p ∧ A.mem x p

/-- All axioms except Infinity (A4), Separation and Replacement. -/
structure Core : Prop where
  -- A1 Extensionality
  ext : ∀ x y, A.IsSet x → A.IsSet y → (∀ z, A.mem z x ↔ A.mem z y) → x = y
  -- A2 Empty set
  empty : ∀ x, ¬ A.mem x A.emp
  -- A3 Pairing, Union, Power Set
  pairing : ∀ x y, ∃ s, A.IsSet s ∧ A.UPair s x y
  union : ∀ x, ∃ s, A.IsSet s ∧ ∀ z, A.mem z s ↔ ∃ y, A.mem z y ∧ A.mem y x
  power : ∀ x, ∃ s, A.IsSet s ∧ ∀ z, A.mem z s ↔ A.Sub z x
  -- H1 Indices
  J_set : A.IsSet A.J
  J_ne : A.NE A.J
  J_pred : ∀ a, A.mem a A.J → ∃ b, A.mem b A.J ∧ A.Sing a b
  J_succ : ∀ a s, A.mem a A.J → A.Sing s a → A.mem s A.J
  -- H2 Integer chain
  J_chain : ∀ C, A.Sub C A.J → (∀ a s, A.mem a A.J → A.Sing s a → (A.mem a C ↔ A.mem s C)) →
    (∀ x, ¬ A.mem x C) ∨ A.Sub A.J C
  J_inf : ¬ A.Finite A.J
  -- H3 Empty objects
  e_fun : A.FunJ A.e
  e_inj : ∀ a b y, A.App A.e a y → A.App A.e b y → a = b
  e_ur : ∀ x, ¬ A.IsSet x ↔ ∃ a, A.mem a A.J ∧ A.App A.e a x
  -- H4 Powers
  P_fun : A.FunJ A.P
  P_set : ∀ p, A.Tier p → A.IsSet p
  P_step : ∀ a s p p' u, A.mem a A.J → A.Sing s a → A.App A.P a p → A.App A.P s p' →
    A.App A.e a u → ∀ x, A.mem x p' ↔ (A.NE x ∧ A.Sub x p) ∨ x = u
  -- H5 Disjointness
  P_disj : ∀ a b p q x, A.App A.P a p → A.App A.P b q → A.mem x p → A.mem x q → a = b
  P_emp : ¬ A.Hier A.emp
  P_J : ∀ a, A.mem a A.J → ¬ A.Hier a
  -- H6 Coherent shift
  F_bij : ∀ a s p p', A.mem a A.J → A.Sing s a → A.App A.P a p → A.App A.P s p' →
    (∀ x, A.mem x p → A.mem (A.F x) p') ∧
    (∀ x y, A.mem x p → A.mem y p → A.F x = A.F y → x = y) ∧
    (∀ y, A.mem y p' → ∃ x, A.mem x p ∧ A.F x = y)
  F_coh : ∀ x, A.Hier x → ∀ y, A.mem y (A.F x) ↔ ∃ u, A.mem u x ∧ y = A.F u
  -- H7 Outside identity
  F_out : ∀ x, ¬ A.Hier x → A.F x = x

/-- All axioms except Separation and Replacement. -/
structure Base : Prop extends A.Core where
  -- A4 Infinity
  infinity : ∃ s, A.IsSet s ∧ A.mem A.emp s ∧ ∀ x, A.mem x s →
    ∃ y, A.IsSet y ∧ (∀ z, A.mem z y ↔ A.mem z x ∨ z = x) ∧ A.mem y s

/-- The instance of Separation for `φ`, with variable `0` for the element and the
remaining variables as parameters. -/
def Sep (φ : Fm) (v : Nat → U) : Prop :=
  ∀ a, ∃ b, A.IsSet b ∧ ∀ x, A.mem x b ↔ A.mem x a ∧ φ.sat A.mem (upd v 0 x)
/-- The instance of Replacement for `φ`, with variables `0` (argument) and `1` (value). -/
def Rep (φ : Fm) (v : Nat → U) : Prop :=
  ∀ a, (∀ x, A.mem x a → ∀ y y', φ.sat A.mem (upd (upd v 0 x) 1 y) →
      φ.sat A.mem (upd (upd v 0 x) 1 y') → y = y') →
    ∃ b, A.IsSet b ∧ ∀ y, A.mem y b ↔ ∃ x, A.mem x a ∧ φ.sat A.mem (upd (upd v 0 x) 1 y)
end Str

/-- `φ` is tier-bounded, with `Q` the set of variables interpreted by tiers:
each quantifier has the form `∀ y ∈ q` with `Q q` (and `∃ y ∈ q` is `¬ ∀ y ∈ q ¬`). -/
def Fm.TB (Q : Nat → Prop) : Fm → Prop
  | .mem _ _ => True
  | .eq _ _ => True
  | .fls => True
  | .imp p q => p.TB Q ∧ q.TB Q
  | .all i (.imp (.mem k j) p) => k = i ∧ ¬ Q i ∧ Q j ∧ p.TB Q
  | .all _ _ => False

/-- `A` is a model of `H_Z`: Separation and Replacement for all stratified formulas of
`∈, =`, with arbitrary parameters. -/
structure IsHZ {U : Type u} (A : Str U) : Prop extends A.Base where
  sep : ∀ φ : Fm, φ.Stratified → ∀ v, A.Sep φ v
  rep : ∀ φ : Fm, φ.Stratified → ∀ v, A.Rep φ v

/-- The fragment `H_Z^-` without the axiom of Infinity. -/
structure IsHZbC {U : Type u} (A : Str U) : Prop extends A.Core where
  sep : ∀ (φ : Fm) (Q : Nat → Prop), φ.Stratified → φ.TB Q → ¬ Q 0 →
    ∀ v, (∀ n, n ≠ 0 → A.Hier (v n)) → (∀ n, Q n → A.Tier (v n)) → A.Sep φ v

/-- `A` is a model of the fragment `H_Z^-`: only stratified tier-bounded formulas whose
parameters are elements of the hierarchy. -/
structure IsHZb {U : Type u} (A : Str U) : Prop extends A.Base where
  sep : ∀ (φ : Fm) (Q : Nat → Prop), φ.Stratified → φ.TB Q → ¬ Q 0 →
    ∀ v, (∀ n, n ≠ 0 → A.Hier (v n)) → (∀ n, Q n → A.Tier (v n)) → A.Sep φ v
  rep : ∀ (φ : Fm) (Q : Nat → Prop), φ.Stratified → φ.TB Q → ¬ Q 0 → ¬ Q 1 →
    ∀ v, (∀ n, n ≠ 0 → n ≠ 1 → A.Hier (v n)) → (∀ n, Q n → A.Tier (v n)) → A.Rep φ v

theorem IsHZb.toC {U : Type u} {A : Str U} (h : IsHZb A) : IsHZbC A :=
  { h.toCore with sep := h.sep }
theorem IsHZ.toHZb {U : Type u} {A : Str U} (h : IsHZ A) : IsHZb A :=
  { h.toBase with
    sep := fun φ _ hs _ _ v _ _ => h.sep φ hs v
    rep := fun φ _ hs _ _ _ v _ _ => h.rep φ hs v }
end IZ
