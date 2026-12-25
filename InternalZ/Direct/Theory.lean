/-
The starting theory: Boffa's set theory with an automorphism `j`, without Foundation, with
Separation and Replacement for stratified formulas only, and with all sets acyclic.
-/
import InternalZ.Pairs
namespace IZ
universe u

section
variable {M : Type u} (E : M → M → Prop)
def STrans (t : M) : Prop := ∀ x, E x t → ∀ y, E y x → E y t
/-- `x D y`: `x` belongs to every transitive set that includes `y`. -/
def SDesc (x y : M) : Prop := ∀ t, STrans E t → (∀ z, E z y → E z t) → E x t
/-- `p` is the Kuratowski pair of `a` and `b`. -/
def SPair (p a b : M) : Prop :=
  ∀ z, E z p ↔ (∀ w, E w z ↔ w = a) ∨ (∀ w, E w z ↔ w = a ∨ w = b)
/-- `⟨a, b⟩ ∈ r`. -/
def SRel (r a b : M) : Prop := ∃ p, E p r ∧ SPair E p a b
end

/-- Stratified Boffa set theory without Foundation, with a primitive predicate `S` (`Set`).
Extensionality holds for sets only, so there may be many empty objects.  `j` occurs in no schema.
`Set` need not be mentioned in the schemata: `x` is a set iff it is nonempty or equal to the
parameter `∅`. -/
structure IsBoffa {M : Type u} (E : M → M → Prop) (S : M → Prop) (j : M → M) : Prop where
  ext : ∀ x y, S x → S y → (∀ z, E z x ↔ E z y) → x = y
  nonempty_set : ∀ x z, E z x → S x
  empty : ∃ x, S x ∧ ∀ z, ¬ E z x
  pairing : ∀ x y, ∃ s, S s ∧ ∀ z, E z s ↔ z = x ∨ z = y
  union : ∀ x, ∃ s, S s ∧ ∀ z, E z s ↔ ∃ y, E z y ∧ E y x
  power : ∀ x, ∃ s, S s ∧ ∀ z, E z s ↔ ∀ w, E w z → E w x
  sep : ∀ φ : Fm, φ.Stratified → ∀ (v : Nat → M) a,
    ∃ b, S b ∧ ∀ x, E x b ↔ E x a ∧ φ.sat E (upd v 0 x)
  rep : ∀ φ : Fm, φ.Stratified → ∀ (v : Nat → M) a,
    (∀ x, E x a → ∀ y y', φ.sat E (upd (upd v 0 x) 1 y) → φ.sat E (upd (upd v 0 x) 1 y') → y = y') →
    ∃ b, S b ∧ ∀ y, E y b ↔ ∃ x, E x a ∧ φ.sat E (upd (upd v 0 x) 1 y)
  /-- Every object is a subset of a transitive set. -/
  cover : ∀ x, ∃ t, STrans E t ∧ ∀ z, E z x → E z t
  acyc : ∀ x y, SDesc E y x → ¬ SDesc E y y
  j_set : ∀ x, S (j x) ↔ S x
  j_inj : ∀ x y, j x = j y → x = y
  j_surj : ∀ y, ∃ x, j x = y
  j_mem : ∀ x y, E (j x) (j y) ↔ E x y
  /-- Boffa's shift, as in version 3: a set `X` and a set-coded bijection `β` from `j(X)` onto the
  power set of `X`.  Infinity: some set-coded injection of `X` into itself misses a point. -/
  shift : ∃ X β, (∀ y, E y (j X) → ∃ s, S s ∧ (∀ q, E q s → E q X) ∧ ∀ s', SRel E β y s' ↔ s' = s) ∧
    (∀ s, S s → (∀ q, E q s → E q X) → ∃ y, E y (j X) ∧ SRel E β y s) ∧
    (∀ y y' s, E y (j X) → E y' (j X) → SRel E β y s → SRel E β y' s → y = y') ∧
    ∃ i c, E c X ∧ (∀ a, E a X → ∃ b, E b X ∧ b ≠ c ∧ SRel E i a b) ∧
      ∀ a a' b b', SRel E i a b → SRel E i a' b' → (a = a' ↔ b = b')

/-- The part of the starting theory that the general lemmas of the construction use. -/
structure IsBoffa0 {M : Type u} (E : M → M → Prop) (S : M → Prop) (j : M → M) : Prop where
  ext : ∀ x y, S x → S y → (∀ z, E z x ↔ E z y) → x = y
  nonempty_set : ∀ x z, E z x → S x
  empty : ∃ x, S x ∧ ∀ z, ¬ E z x
  pairing : ∀ x y, ∃ s, S s ∧ ∀ z, E z s ↔ z = x ∨ z = y
  union : ∀ x, ∃ s, S s ∧ ∀ z, E z s ↔ ∃ y, E z y ∧ E y x
  power : ∀ x, ∃ s, S s ∧ ∀ z, E z s ↔ ∀ w, E w z → E w x
  sep : ∀ φ : Fm, φ.Stratified → ∀ (v : Nat → M) a,
    ∃ b, S b ∧ ∀ x, E x b ↔ E x a ∧ φ.sat E (upd v 0 x)
  irrefl : ∀ x, ¬ E x x
  j_set : ∀ x, S (j x) ↔ S x
  j_inj : ∀ x y, j x = j y → x = y
  j_surj : ∀ y, ∃ x, j x = y
  j_mem : ∀ x y, E (j x) (j y) ↔ E x y

theorem IsBoffa.core {M : Type u} {E : M → M → Prop} {S : M → Prop} {j : M → M} (h : IsBoffa E S j) :
    IsBoffa0 E S j :=
  { h with irrefl := fun x hx => have : SDesc E x x := fun _ _ hs => hs _ hx; h.acyc x x this this }

namespace Boffa
variable {M : Type u} {E : M → M → Prop} {S : M → Prop} {j : M → M}

def it (j : M → M) : Nat → M → M
  | 0, x => x
  | n+1, x => j (it j n x)
theorem it_j (n : Nat) (x : M) : it j n (j x) = j (it j n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg j ih
theorem it_inj (h : IsBoffa0 E S j) (n : Nat) {x y : M} (e : it j n x = it j n y) : x = y := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (h.j_inj _ _ e)
theorem it_surj (h : IsBoffa0 E S j) (n : Nat) (y : M) : ∃ x, it j n x = y := by
  induction n generalizing y with
  | zero => exact ⟨y, rfl⟩
  | succ n ih =>
    obtain ⟨z, rfl⟩ := h.j_surj y
    obtain ⟨x, rfl⟩ := ih z
    exact ⟨x, rfl⟩
theorem it_mem (h : IsBoffa0 E S j) (n : Nat) (x y : M) : E (it j n x) (it j n y) ↔ E x y := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (h.j_mem _ _).trans ih
theorem it_eq (h : IsBoffa0 E S j) (n : Nat) (x y : M) : it j n x = it j n y ↔ x = y :=
  ⟨it_inj h n, fun e => e ▸ rfl⟩
theorem all_it (h : IsBoffa0 E S j) (n : Nat) {p : M → Prop} : (∀ x, p x) ↔ ∀ x, p (it j n x) :=
  ⟨fun H _ => H _, fun H y => by obtain ⟨x, rfl⟩ := it_surj h n y; exact H x⟩
theorem it_pair (h : IsBoffa0 E S j) (n : Nat) (p a b : M) :
    SPair E (it j n p) (it j n a) (it j n b) ↔ SPair E p a b := by
  unfold SPair
  rw [all_it h n]
  refine forall_congr' fun z => ?_
  rw [it_mem h, all_it h n, all_it h n (p := fun w => E w _ ↔ _ ∨ _)]
  simp only [it_mem h, it_eq h]
theorem it_rel (h : IsBoffa0 E S j) (n : Nat) (r a b : M) :
    SRel E (it j n r) (it j n a) (it j n b) ↔ SRel E r a b := by
  constructor
  · rintro ⟨p, h1, h2⟩
    obtain ⟨p, rfl⟩ := it_surj h n p
    exact ⟨p, (it_mem h n _ _).1 h1, (it_pair h n _ _ _).1 h2⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨_, (it_mem h n _ _).2 h1, (it_pair h n _ _ _).2 h2⟩
end Boffa
end IZ
