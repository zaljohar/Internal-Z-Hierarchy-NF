/-
Formulas in `∈, =`, satisfaction, stratification, and models of `NF`.
-/
namespace IZ
universe u

/-- Formulas in the language `∈, =`; variables are natural numbers. -/
inductive Fm where
  | mem (i j : Nat)
  | eq (i j : Nat)
  | fls
  | imp (p q : Fm)
  | all (i : Nat) (p : Fm)

/-- Update an assignment at one variable. -/
def upd {A : Type u} (v : Nat → A) (i : Nat) (x : A) : Nat → A :=
  fun j => if j = i then x else v j

/-- Satisfaction in a structure `(U, E)`. -/
def Fm.sat {U : Type u} (E : U → U → Prop) : (Nat → U) → Fm → Prop
  | v, .mem i j => E (v i) (v j)
  | v, .eq i j => v i = v j
  | _, .fls => False
  | v, .imp p q => p.sat E v → q.sat E v
  | v, .all i p => ∀ x, p.sat E (upd v i x)

/-- `φ.Strat σ`: the integers `σ` stratify `φ`.  Each quantifier may choose the type
of the variable it binds, so the notion is invariant under renaming bound variables. -/
def Fm.Strat : (Nat → Int) → Fm → Prop
  | σ, .mem i j => σ j = σ i + 1
  | σ, .eq i j => σ i = σ j
  | _, .fls => True
  | σ, .imp p q => p.Strat σ ∧ q.Strat σ
  | σ, .all i p => ∃ k, p.Strat (upd σ i k)

def Fm.Stratified (φ : Fm) : Prop := ∃ σ, φ.Strat σ

/-- `(K, E)` is a model of Quine's `NF`. -/
structure IsNF (K : Type u) (E : K → K → Prop) : Prop where
  nonempty : Nonempty K
  ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  comp : ∀ φ : Fm, φ.Stratified → ∀ v : Nat → K,
    ∃ y, ∀ x, E x y ↔ φ.sat E (upd v 0 x)

/-- The same notion with natural-number types. -/
def Fm.StratN : (Nat → Nat) → Fm → Prop
  | σ, .mem i j => σ j = σ i + 1
  | σ, .eq i j => σ i = σ j
  | _, .fls => True
  | σ, .imp p q => p.StratN σ ∧ q.StratN σ
  | σ, .all i p => ∃ k, p.StratN (upd σ i k)

theorem upd_comp {A B : Type _} (f : A → B) (v : Nat → A) (i x) :
    (fun n => f (upd v i x n)) = upd (fun n => f (v n)) i (f x) := by
  funext n; simp only [upd]; split <;> rfl

theorem Fm.StratN.toInt {φ : Fm} : ∀ {σ : Nat → Nat}, φ.StratN σ →
    φ.Strat (fun n => (σ n : Int)) := by
  induction φ with
  | mem i j => intro σ h; simp only [StratN, Strat] at *; omega
  | eq i j => intro σ h; simp only [StratN, Strat] at *; omega
  | fls => intros; trivial
  | imp p q hp hq => intro σ h; exact ⟨hp h.1, hq h.2⟩
  | all i p hp =>
    intro σ h; obtain ⟨k, h⟩ := h
    refine ⟨(k : Int), ?_⟩
    have := hp h
    rwa [upd_comp (fun n : Nat => (n : Int))] at this

theorem Fm.Strat.toNat {φ : Fm} : ∀ {σ : Nat → Int}, φ.Strat σ →
    ∃ c0 : Int, ∀ c, c0 ≤ c → φ.StratN (fun n => (σ n + c).toNat) := by
  induction φ with
  | mem i j =>
    intro σ h; simp only [StratN, Strat] at *
    exact ⟨- σ i, fun c hc => by omega⟩
  | eq i j => intro σ h; simp only [StratN, Strat] at *; exact ⟨0, fun c _ => by rw [h]⟩
  | fls => intros; exact ⟨0, fun _ _ => trivial⟩
  | imp p q hp hq =>
    intro σ h
    obtain ⟨a, ha⟩ := hp h.1; obtain ⟨b, hb⟩ := hq h.2
    exact ⟨max a b, fun c hc => ⟨ha c (by omega), hb c (by omega)⟩⟩
  | all i p hp =>
    intro σ h; obtain ⟨k, h⟩ := h
    obtain ⟨a, ha⟩ := hp h
    refine ⟨a, fun c hc => ⟨(k + c).toNat, ?_⟩⟩
    have := ha c hc
    rwa [upd_comp (fun n : Int => (n + c).toNat)] at this

/-- Renaming all variables. -/
def Fm.ren (r : Nat → Nat) : Fm → Fm
  | .mem i j => .mem (r i) (r j)
  | .eq i j => .eq (r i) (r j)
  | .fls => .fls
  | .imp p q => .imp (p.ren r) (q.ren r)
  | .all i p => .all (r i) (p.ren r)

theorem upd_ren {A : Type _} {r : Nat → Nat} (hr : ∀ a b, r a = r b → a = b)
    (v : Nat → A) (i x) : (fun n => upd v (r i) x (r n)) = upd (fun n => v (r n)) i x := by
  funext n; simp only [upd]
  by_cases h : n = i
  · simp [h]
  · have : r n ≠ r i := fun e => h (hr _ _ e)
    simp [h, this]

theorem sat_ren {U : Type u} {E : U → U → Prop} {r : Nat → Nat}
    (hr : ∀ a b, r a = r b → a = b) (φ : Fm) :
    ∀ v : Nat → U, (φ.ren r).sat E v ↔ φ.sat E (fun n => v (r n)) := by
  induction φ with
  | mem i j => intro v; exact Iff.rfl
  | eq i j => intro v; exact Iff.rfl
  | fls => intro v; exact Iff.rfl
  | imp p q hp hq => intro v; simp only [Fm.ren, Fm.sat, hp, hq]
  | all i p hp => intro v; simp only [Fm.ren, Fm.sat, hp, upd_ren hr]

theorem strat_ren {r : Nat → Nat} (hr : ∀ a b, r a = r b → a = b) (φ : Fm) :
    ∀ σ : Nat → Nat, (φ.ren r).StratN σ ↔ φ.StratN (fun n => σ (r n)) := by
  induction φ with
  | mem i j => intro v; exact Iff.rfl
  | eq i j => intro v; exact Iff.rfl
  | fls => intro v; exact Iff.rfl
  | imp p q hp hq => intro v; simp only [Fm.ren, Fm.StratN, hp, hq]
  | all i p hp => intro v; simp only [Fm.ren, Fm.StratN, hp, upd_ren hr]

/-- All variables of `φ` are `< N`. -/
def Fm.Lt (N : Nat) : Fm → Prop
  | .mem i j => i < N ∧ j < N
  | .eq i j => i < N ∧ j < N
  | .fls => True
  | .imp p q => p.Lt N ∧ q.Lt N
  | .all i p => i < N ∧ p.Lt N
theorem Fm.Lt.mono {N M : Nat} (h : N ≤ M) : ∀ {φ : Fm}, φ.Lt N → φ.Lt M := by
  intro φ; induction φ with
  | mem i j => intro h; simp only [Fm.Lt] at *; omega
  | eq i j => intro h; simp only [Fm.Lt] at *; omega
  | fls => exact id
  | imp p q hp hq => exact fun h => ⟨hp h.1, hq h.2⟩
  | all i p hp => intro h; exact ⟨by have := h.1; omega, hp h.2⟩
theorem Fm.lt_ex (φ : Fm) : ∃ N, φ.Lt N := by
  induction φ with
  | mem i j => exact ⟨i+j+1, by omega, by omega⟩
  | eq i j => exact ⟨i+j+1, by omega, by omega⟩
  | fls => exact ⟨0, trivial⟩
  | imp p q hp hq =>
    obtain ⟨n, hn⟩ := hp; obtain ⟨m, hm⟩ := hq
    exact ⟨max n m, hn.mono (Nat.le_max_left _ _), hm.mono (Nat.le_max_right _ _)⟩
  | all i p hp =>
    obtain ⟨n, hn⟩ := hp
    exact ⟨max n (i+1), by omega, hn.mono (Nat.le_max_left _ _)⟩
theorem Fm.sat_congr {U : Type u} {E : U → U → Prop} {N : Nat} (φ : Fm) : ∀ {v w : Nat → U},
    φ.Lt N → (∀ n, n < N → v n = w n) → (φ.sat E v ↔ φ.sat E w) := by
  induction φ with
  | mem i j => intro v w h e; simp only [Fm.sat, e _ h.1, e _ h.2]
  | eq i j => intro v w h e; simp only [Fm.sat, e _ h.1, e _ h.2]
  | fls => intro _ _ _ _; exact Iff.rfl
  | imp p q hp hq => intro v w h e; simp only [Fm.sat, hp h.1 e, hq h.2 e]
  | all i p hp =>
    intro v w h e
    refine forall_congr' fun x => hp h.2 fun n hn => ?_
    simp only [upd]; split
    · rfl
    · exact e n hn

end IZ
