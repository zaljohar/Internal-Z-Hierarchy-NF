/-
The starting theory: Boffa's set theory with an automorphism `j`, without Foundation, with
Separation and Replacement for stratified formulas only, and with all sets acyclic.
Every model of it yields a model of the acyclic theory with the integer sequence.

Draft: the last step (`boffa_to_acyclic`) still goes through the theorem on `NF`.  It is to be
replaced by a direct construction from membership and `j`.
-/
import InternalZ.Acyclic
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
  /-- Boffa's shift: a set `β` of ordered pairs matches the elements of `j(X)` with the subsets
  of `X`. -/
  shift : ∃ X β, (∀ s, (∀ q, E q s → E q X) → ∃ y, E y (j X) ∧ ∀ q, E q X → (E q s ↔ SRel E β q y)) ∧
    ∀ y y', E y (j X) → E y' (j X) → (∀ q, E q X → (SRel E β q y ↔ SRel E β q y')) → y = y'

namespace Boffa
variable {M : Type u} {E : M → M → Prop} {S : M → Prop} {j : M → M}

def it (j : M → M) : Nat → M → M
  | 0, x => x
  | n+1, x => j (it j n x)
theorem it_j (n : Nat) (x : M) : it j n (j x) = j (it j n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg j ih
theorem it_inj (h : IsBoffa E S j) (n : Nat) {x y : M} (e : it j n x = it j n y) : x = y := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (h.j_inj _ _ e)
theorem it_surj (h : IsBoffa E S j) (n : Nat) (y : M) : ∃ x, it j n x = y := by
  induction n generalizing y with
  | zero => exact ⟨y, rfl⟩
  | succ n ih =>
    obtain ⟨z, rfl⟩ := h.j_surj y
    obtain ⟨x, rfl⟩ := ih z
    exact ⟨x, rfl⟩
theorem it_mem (h : IsBoffa E S j) (n : Nat) (x y : M) : E (it j n x) (it j n y) ↔ E x y := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (h.j_mem _ _).trans ih
theorem it_eq (h : IsBoffa E S j) (n : Nat) (x y : M) : it j n x = it j n y ↔ x = y :=
  ⟨it_inj h n, fun e => e ▸ rfl⟩
theorem all_it (h : IsBoffa E S j) (n : Nat) {p : M → Prop} : (∀ x, p x) ↔ ∀ x, p (it j n x) :=
  ⟨fun H _ => H _, fun H y => by obtain ⟨x, rfl⟩ := it_surj h n y; exact H x⟩
theorem it_pair (h : IsBoffa E S j) (n : Nat) (p a b : M) :
    SPair E (it j n p) (it j n a) (it j n b) ↔ SPair E p a b := by
  unfold SPair
  rw [all_it h n]
  refine forall_congr' fun z => ?_
  rw [it_mem h, all_it h n, all_it h n (p := fun w => E w _ ↔ _ ∨ _)]
  simp only [it_mem h, it_eq h]
theorem it_rel (h : IsBoffa E S j) (n : Nat) (r a b : M) :
    SRel E (it j n r) (it j n a) (it j n b) ↔ SRel E r a b := by
  constructor
  · rintro ⟨p, h1, h2⟩
    obtain ⟨p, rfl⟩ := it_surj h n p
    exact ⟨p, (it_mem h n _ _).1 h1, (it_pair h n _ _ _).1 h2⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨_, (it_mem h n _ _).2 h1, (it_pair h n _ _ _).2 h2⟩

/-! ### Removing `j` from a stratified formula -/
def Not (p : Fm) : Fm := .imp p .fls
def Or (p q : Fm) : Fm := .imp (Not p) q
def And (p q : Fm) : Fm := Not (.imp p (Not q))
def Iff' (p q : Fm) : Fm := And (.imp p q) (.imp q p)
section
variable {v : Nat → M} {p q : Fm}
theorem sat_not : (Not p).sat E v ↔ ¬ p.sat E v := Iff.rfl
theorem sat_or : (Or p q).sat E v ↔ p.sat E v ∨ q.sat E v := by
  simp only [Or, Not, Fm.sat]; by_cases p.sat E v <;> simp_all
theorem sat_and : (And p q).sat E v ↔ p.sat E v ∧ q.sat E v := by
  simp only [And, Not, Fm.sat]; by_cases p.sat E v <;> simp_all
theorem sat_iff : (Iff' p q).sat E v ↔ (p.sat E v ↔ q.sat E v) := by
  rw [Iff', sat_and]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
end

/-- `⟨a, b⟩ ∈ r` as a formula; the bound variables are 3, 7 and 11. -/
def pairF (r a b : Nat) : Fm :=
  Not (.all 3 (.imp (.mem 3 r) (Not (.all 7 (Iff' (.mem 7 3)
    (Or (.all 11 (Iff' (.mem 11 7) (.eq 11 a)))
        (.all 11 (Iff' (.mem 11 7) (Or (.eq 11 a) (.eq 11 b))))))))))
theorem sat_pairF {r a b : Nat} (hr : r % 4 ≠ 3) (ha : a % 4 ≠ 3) (hb : b % 4 ≠ 3) (v : Nat → M) :
    (pairF r a b).sat E v ↔ SRel E (v r) (v a) (v b) := by
  have r3 : r ≠ 3 := by omega
  have a3 : a ≠ 3 := by omega
  have a7 : a ≠ 7 := by omega
  have a11 : a ≠ 11 := by omega
  have b3 : b ≠ 3 := by omega
  have b7 : b ≠ 7 := by omega
  have b11 : b ≠ 11 := by omega
  simp [pairF, SRel, SPair, sat_not, sat_iff, sat_or, Fm.sat, upd, r3, a3, a7, a11, b3, b7, b11]

/-- Types: elements 0, the sets `jᵏ X` 1, the relations `jᵏ β` 3, bound variables 2, 1, 0. -/
def ty (n : Nat) : Int :=
  if n = 3 then 2 else if n = 7 then 1 else if n = 11 then 0
  else if n % 4 = 1 then 1 else if n % 4 = 2 then 3 else 0
theorem ty_el (n : Nat) : ty (4*n) = 0 := by simp only [ty]; repeat' split <;> omega
theorem ty_X (n : Nat) : ty (4*n+1) = 1 := by simp only [ty]; repeat' split <;> omega
theorem ty_b (n : Nat) : ty (4*n+2) = 3 := by simp only [ty]; repeat' split <;> omega
theorem upd_same {A : Type _} (v : Nat → A) (i : Nat) (x : A) (h : v i = x) : upd v i x = v := by
  funext k; simp only [upd]; split
  · next e => rw [e, h]
  · rfl

/-- `u` at type `k`: quantifiers range over `jᵏ X`, membership is coded by `jᵏ β`. -/
def tr : (Nat → Nat) → (φ : Fm) → Fm → Prop
  | σ, .mem i k, ψ => ψ = pairF (4 * σ i + 2) (4*i) (4*k)
  | _, .eq i k, ψ => ψ = .eq (4*i) (4*k)
  | _, .fls, ψ => ψ = .fls
  | σ, .imp p q, ψ => ∃ p' q', tr σ p p' ∧ tr σ q q' ∧ ψ = .imp p' q'
  | σ, .all i p, ψ => ∃ k p', p.StratN (upd σ i k) ∧ tr (upd σ i k) p p' ∧
      ψ = .all (4*i) (.imp (.mem (4*i) (4*k+1)) p')

theorem tr_ex (φ : Fm) : ∀ σ, φ.StratN σ → ∃ ψ, tr σ φ ψ := by
  induction φ with
  | mem i k => exact fun _ _ => ⟨_, rfl⟩
  | eq i k => exact fun _ _ => ⟨_, rfl⟩
  | fls => exact fun _ _ => ⟨_, rfl⟩
  | imp p q hp hq =>
    intro σ h
    obtain ⟨p', h1⟩ := hp σ h.1
    obtain ⟨q', h2⟩ := hq σ h.2
    exact ⟨_, p', q', h1, h2, rfl⟩
  | all i p hp =>
    rintro σ ⟨k, h⟩
    obtain ⟨p', h1⟩ := hp _ h
    exact ⟨_, k, p', h, h1, rfl⟩

/-- The translation is stratified: this is why stratified Separation is enough. -/
theorem tr_strat (φ : Fm) : ∀ σ ψ, tr σ φ ψ → ψ.Strat ty := by
  induction φ with
  | mem i k =>
    rintro σ _ rfl
    have h1 := ty_el i
    have h2 := ty_el k
    have h3 := ty_b (σ i)
    have u3 : upd ty 3 2 = ty := upd_same _ _ _ rfl
    have u7 : upd ty 7 1 = ty := upd_same _ _ _ rfl
    have u11 : upd ty 11 0 = ty := upd_same _ _ _ rfl
    have t3 : ty 3 = 2 := rfl
    have t7 : ty 7 = 1 := rfl
    have t11 : ty 11 = 0 := rfl
    have hall : ∀ (i : Nat) (t : Int) (p : Fm), ty i = t → p.Strat ty → (Fm.all i p).Strat ty :=
      fun i t p h hp => ⟨t, by rw [upd_same _ _ _ h]; exact hp⟩
    refine ⟨hall 3 2 _ t3 ⟨by simp only [Fm.Strat]; omega, hall 7 1 _ t7 ?_, trivial⟩, trivial⟩
    have e1 : (Fm.all 11 (Iff' (.mem 11 7) (.eq 11 (4*i)))).Strat ty :=
      hall 11 0 _ t11 (by simp [Iff', And, Not, Fm.Strat, t7, t11, h1])
    have e2 : (Fm.all 11 (Iff' (.mem 11 7) (Or (.eq 11 (4*i)) (.eq 11 (4*k))))).Strat ty :=
      hall 11 0 _ t11 (by simp [Iff', And, Or, Not, Fm.Strat, t7, t11, h1, h2])
    have e0 : (Fm.mem 7 3).Strat ty := by simp only [Fm.Strat]; omega
    exact ⟨⟨⟨e0, ⟨e1, trivial⟩, e2⟩, ⟨⟨⟨e1, trivial⟩, e2⟩, e0⟩, trivial⟩, trivial⟩
  | eq i k =>
    rintro σ _ rfl
    exact (ty_el i).trans (ty_el k).symm
  | fls => rintro σ _ rfl; trivial
  | imp p q hp hq =>
    rintro σ _ ⟨p', q', h1, h2, rfl⟩
    exact ⟨hp _ _ h1, hq _ _ h2⟩
  | all i p hp =>
    rintro σ _ ⟨k, p', _, h1, rfl⟩
    refine ⟨0, ?_⟩
    rw [upd_same _ _ _ (ty_el i)]
    refine ⟨?_, hp _ _ h1⟩
    show ty _ = ty _ + 1
    rw [ty_el, ty_X]; rfl

variable (E j) in
/-- The type of the tiers' objects: the real elements of `X`. -/
def Car (X : M) : Type u := {x : M // E x X}
variable (E j) in
/-- `x` belongs to the subset of `X` that `β` assigns to `j(y)`. -/
def Rl (X β : M) (x y : Car E X) : Prop := SRel E β x.1 (j y.1)

theorem tr_sat (h : IsBoffa E S j) {X β : M} (φ : Fm) : ∀ σ ψ, φ.StratN σ → tr σ φ ψ →
    ∀ (v : Nat → Car E X) (w : Nat → M), (∀ n, w (4*n) = it j (σ n) (v n).1) →
      (∀ n, w (4*n+1) = it j n X) → (∀ n, w (4*n+2) = it j n β) →
      (ψ.sat E w ↔ φ.sat (Rl E j X β) v) := by
  induction φ with
  | mem i k =>
    rintro σ _ hs rfl v w h1 h2 h3
    rw [sat_pairF (by omega) (by omega) (by omega), h1, h1, h3]
    have hs : σ k = σ i + 1 := hs
    rw [hs]
    have e : it j (σ i + 1) (v k).1 = it j (σ i) (j (v k).1) := (it_j _ _).symm
    rw [e, it_rel h]
    exact Iff.rfl
  | eq i k =>
    rintro σ _ hs rfl v w h1 h2 h3
    have hs : σ i = σ k := hs
    show w _ = w _ ↔ v i = v k
    rw [h1, h1, hs, it_eq h]
    exact ⟨fun e => Subtype.ext e, fun e => e ▸ rfl⟩
  | fls => rintro σ _ hs rfl v w _ _ _; exact Iff.rfl
  | imp p q hp hq =>
    rintro σ _ hs ⟨p', q', a, b, rfl⟩ v w h1 h2 h3
    have e1 := hp _ _ hs.1 a v w h1 h2 h3
    have e2 := hq _ _ hs.2 b v w h1 h2 h3
    exact ⟨fun H x => e2.1 (H (e1.2 x)), fun H x => e2.2 (H (e1.1 x))⟩
  | all i p hp =>
    rintro σ _ _ ⟨k, p', hs, a, rfl⟩ v w h1 h2 h3
    have key : ∀ x : Car E X, p'.sat E (upd w (4*i) (it j k x.1)) ↔
        p.sat (Rl E j X β) (upd v i x) := fun x => by
      refine hp _ _ hs a _ _ (fun n => ?_) (fun n => ?_) (fun n => ?_)
      · by_cases e : n = i
        · subst e; simp [upd]
        · have : 4*n ≠ 4*i := by omega
          simp [upd, e, this, h1]
      · have : 4*n+1 ≠ 4*i := by omega
        simp [upd, this, h2]
      · have : 4*n+2 ≠ 4*i := by omega
        simp [upd, this, h3]
    have hX : ∀ y, (upd w (4*i) y) (4*k+1) = it j k X := fun y => by
      have : 4*k+1 ≠ 4*i := by omega
      simp [upd, this, h2]
    constructor
    · intro H x
      refine (key x).1 (H _ ?_)
      show E (upd w (4*i) _ (4*i)) _
      rw [hX]; simp only [upd, ite_true]
      exact (it_mem h k _ _).2 x.2
    · intro H y hy
      have hy : E (upd w (4*i) y (4*i)) (upd w (4*i) y (4*k+1)) := hy
      rw [hX] at hy; simp only [upd, ite_true] at hy
      obtain ⟨x, rfl⟩ := it_surj h k y
      exact (key ⟨x, (it_mem h k _ _).1 hy⟩).2 (H _)

/-- The subsets of `X`, named through `j` and `β`, satisfy stratified comprehension. -/
theorem compr (h : IsBoffa E S j) : ∃ X β, IsNF (Car E X) (Rl E j X β) := by
  obtain ⟨X, β, h1, h2⟩ := h.shift
  have mk : ∀ s, (∀ q, E q s → E q X) → ∃ y : Car E X, ∀ q : Car E X, Rl E j X β q y ↔ E q.1 s := by
    intro s hs
    obtain ⟨y, hy, e⟩ := h1 s hs
    obtain ⟨y, rfl⟩ := h.j_surj y
    exact ⟨⟨y, (h.j_mem _ _).1 hy⟩, fun q => (e _ q.2).symm⟩
  refine ⟨X, β, ?_, fun x y e => ?_, fun φ hφ v => ?_⟩
  · obtain ⟨y, _⟩ := mk X fun _ h => h
    exact ⟨y⟩
  · exact Subtype.ext (h.j_inj _ _ (h2 _ _ ((h.j_mem _ _).2 x.2) ((h.j_mem _ _).2 y.2)
      fun q hq => e ⟨q, hq⟩))
  · obtain ⟨σ, hσ⟩ := hφ
    obtain ⟨c, hc⟩ := hσ.toNat
    have hs := hc c (Int.le_refl _)
    generalize (fun n => (σ n + c).toNat) = τ at hs
    obtain ⟨ψ, hψ⟩ := tr_ex φ τ hs
    let w : Nat → M := fun n => if n % 4 = 1 then it j (n/4) X else if n % 4 = 2 then it j (n/4) β
      else it j (τ (n/4)) (v (n/4)).1
    obtain ⟨b, _, hb⟩ := h.sep ψ ⟨ty, tr_strat φ τ ψ hψ⟩ w (it j (τ 0) X)
    obtain ⟨s, rfl⟩ := it_surj h (τ 0) b
    have hb' : ∀ x, E x s ↔ E x X ∧ ψ.sat E (upd w 0 (it j (τ 0) x)) := fun x => by
      rw [← it_mem h (τ 0), hb, it_mem h]
    obtain ⟨y, hy⟩ := mk s fun q hq => ((hb' q).1 hq).1
    refine ⟨y, fun x => (hy x).trans ((hb' x.1).trans ?_)⟩
    rw [and_iff_right x.2]
    refine tr_sat h φ τ ψ hs hψ _ _ (fun n => ?_) (fun n => ?_) (fun n => ?_)
    · by_cases e : n = 0
      · subst e; simp [upd]
      · have e1 : 4*n ≠ 0 := by omega
        have e2 : 4*n % 4 = 0 := by omega
        have e3 : 4*n/4 = n := by omega
        simp [upd, e, e1, w, e2, e3]
    · have e1 : (4*n+1) % 4 = 1 := by omega
      have e3 : (4*n+1)/4 = n := by omega
      simp [upd, w, e1, e3]
    · have e1 : (4*n+2) % 4 = 2 := by omega
      have e3 : (4*n+2)/4 = n := by omega
      simp [upd, w, e1, e3]
end Boffa

/-- **Main theorem.**  If stratified Boffa set theory without Foundation has a model, then so has
the acyclic theory with the internal integer-indexed sequence. -/
theorem boffa_to_acyclic {M : Type u} {E : M → M → Prop} {S : M → Prop} {j : M → M} (h : IsBoffa E S j) :
    ∃ (U : Type u) (A : Str U), IsHZA A := by
  obtain ⟨X, β, hn⟩ := Boffa.compr h
  exact acyclic_iff_nf.2 ⟨_, _, hn⟩
end IZ
#print axioms IZ.boffa_to_acyclic
#print axioms IZ.Boffa.compr
