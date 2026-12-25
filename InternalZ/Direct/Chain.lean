/-
The two-sided chain.  `N` is a copy of the natural numbers, `θ` an automorphism of it, and `I`
the class of internal subsets, for which induction holds.  The step of the integers is
`S z = θ z + 1`.  It has no fixed point, by parity, and no internal set splits the chain.
-/
namespace IZ.Dir

structure CS (N : Type u) where
  z : N
  s : N → N
  θ : N → N
  I : (N → Prop) → Prop
  le : N → N → Prop
  ev : N → Prop
  ind : ∀ {p}, I p → p z → (∀ n, p n → p (s n)) → ∀ n, p n
  s_inj : ∀ {a b}, s a = s b → a = b
  s_ne : ∀ a, s a ≠ z
  θ_inj : ∀ {a b}, θ a = θ b → a = b
  θ_surj : ∀ b, ∃ a, θ a = b
  θ_z : θ z = z
  θ_s : ∀ a, θ (s a) = s (θ a)
  I_congr : ∀ {p q : N → Prop}, I p → (∀ n, p n ↔ q n) → I q
  I_not : ∀ {p}, I p → I fun n => ¬ p n
  I_and : ∀ {p q}, I p → I q → I fun n => p n ∧ q n
  I_all : ∀ {p}, I p → I fun n => ∀ k, le k n → p k
  I_s : ∀ {p}, I p → I fun n => p (s n)
  I_θ : ∀ {p}, I p → I fun n => p (θ n)
  I_le : ∀ a, I (le a)
  I_ge : ∀ a, I fun n => le n a
  I_eq : ∀ a, I fun n => n = a
  I_ev : I ev
  le_z : ∀ a, le a z ↔ a = z
  le_s : ∀ a b, le a (s b) ↔ le a b ∨ a = s b
  ev_z : ev z
  ev_s : ∀ a, ev (s a) ↔ ¬ ev a

namespace CS
variable {N : Type u} (C : CS N)
theorem I_or {p q} (h : C.I p) (h' : C.I q) : C.I fun n => p n ∨ q n :=
  C.I_congr (C.I_not (C.I_and (C.I_not h) (C.I_not h'))) fun n => by
    by_cases p n <;> by_cases q n <;> simp_all
theorem I_imp {p q} (h : C.I p) (h' : C.I q) : C.I fun n => p n → q n :=
  C.I_congr (C.I_or (C.I_not h) h') fun n => by by_cases p n <;> simp_all
theorem I_iff {p q} (h : C.I p) (h' : C.I q) : C.I fun n => p n ↔ q n :=
  C.I_congr (C.I_and (C.I_imp h h') (C.I_imp h' h)) fun n => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
theorem I_cst (P : Prop) : C.I fun _ => P := by
  by_cases h : P
  · exact C.I_congr (C.I_not (C.I_and (C.I_eq C.z) (C.I_not (C.I_eq C.z)))) fun n => by simp [h]
  · exact C.I_congr (C.I_and (C.I_eq C.z) (C.I_not (C.I_eq C.z))) fun n => by simp [h]

theorem cases (a : N) : a = C.z ∨ ∃ b, a = C.s b := by
  refine Classical.byContradiction fun h => ?_
  have h1 : a ≠ C.z := fun e => h (.inl e)
  exact C.ind (C.I_not (C.I_eq a)) (Ne.symm h1) (fun n _ e => h (.inr ⟨n, e.symm⟩)) a rfl
theorem le_rfl (a : N) : C.le a a := by
  rcases C.cases a with rfl | ⟨b, rfl⟩
  · exact (C.le_z _).2 rfl
  · exact (C.le_s _ _).2 (.inr rfl)
theorem z_le (a : N) : C.le C.z a :=
  C.ind (C.I_le _) ((C.le_z _).2 rfl) (fun _ h => (C.le_s _ _).2 (.inl h)) a
theorem le_trans {a b c : N} (h : C.le a b) (h' : C.le b c) : C.le a c := by
  refine C.ind (p := fun c => C.le b c → C.le a c) (C.I_imp (C.I_le _) (C.I_le _)) (fun h' => ?_)
    (fun n ih h' => ?_) c h'
  · rw [(C.le_z _).1 h'] at h; exact h
  · rcases (C.le_s _ _).1 h' with h' | rfl
    · exact (C.le_s _ _).2 (.inl (ih h'))
    · exact h
theorem le_succ (a : N) : C.le a (C.s a) := (C.le_s _ _).2 (.inl (C.le_rfl a))
theorem s_le_s {a b : N} : C.le (C.s a) (C.s b) ↔ C.le a b := by
  constructor
  · refine C.ind (p := fun b => C.le (C.s a) (C.s b) → C.le a b)
      (C.I_imp (C.I_s (C.I_le _)) (C.I_le _)) (fun h => ?_) (fun n ih h => ?_) b
    · rcases (C.le_s _ _).1 h with h | h
      · exact absurd ((C.le_z _).1 h) (C.s_ne _)
      · rw [C.s_inj h]; exact C.le_rfl _
    · rcases (C.le_s _ _).1 h with h | h
      · exact (C.le_s _ _).2 (.inl (ih h))
      · rw [C.s_inj h]; exact C.le_rfl _
  · refine C.ind (p := fun b => C.le a b → C.le (C.s a) (C.s b))
      (C.I_imp (C.I_le _) (C.I_s (C.I_le _))) (fun h => ?_) (fun n ih h => ?_) b
    · rw [(C.le_z _).1 h]; exact C.le_rfl _
    · rcases (C.le_s _ _).1 h with h | rfl
      · exact (C.le_s _ _).2 (.inl (ih h))
      · exact C.le_rfl _
theorem not_s_le (a : N) : ¬ C.le (C.s a) a := by
  refine C.ind (p := fun k => C.le k a → ¬ C.le (C.s a) k)
    (C.I_imp (C.I_ge _) (C.I_not (C.I_le _))) (fun _ h => C.s_ne _ ((C.le_z _).1 h))
    (fun k ih h h' => ?_) a (C.le_rfl a)
  have h1 : C.le k a := C.le_trans (C.le_succ k) h
  exact ih h1 (C.le_trans h' (C.le_trans h (C.s_le_s.1 h')))
theorem le_antisymm {a b : N} (h : C.le a b) (h' : C.le b a) : a = b := by
  rcases C.cases b with rfl | ⟨c, rfl⟩
  · exact (C.le_z _).1 h
  · rcases (C.le_s _ _).1 h with h | h
    · exact absurd (C.le_trans h' h) (C.not_s_le c)
    · exact h
theorem le_total (a b : N) : C.le a b ∨ C.le b a := by
  refine C.ind (p := fun b => C.le a b ∨ C.le b a) (C.I_or (C.I_le _) (C.I_ge _)) (.inr (C.z_le a))
    (fun n ih => ?_) b
  rcases ih with h | h
  · exact .inl ((C.le_s _ _).2 (.inl h))
  · rcases C.cases a with rfl | ⟨c, rfl⟩
    · exact .inl (C.z_le _)
    · rcases (C.le_s _ _).1 h with h | rfl
      · exact .inr (C.s_le_s.2 h)
      · exact .inl (C.le_succ _)
theorem not_le {a b : N} (h : ¬ C.le a b) : C.le (C.s b) a := by
  rcases C.cases a with rfl | ⟨c, rfl⟩
  · exact absurd (C.z_le b) h
  · rcases C.le_total c b with h' | h'
    · rcases C.cases b with rfl | ⟨d, rfl⟩
      · exact C.s_le_s.2 (C.z_le c)
      · rcases (C.le_s _ _).1 h' with h' | rfl
        · exact absurd (C.s_le_s.2 h') h
        · exact C.le_rfl _
    · exact C.s_le_s.2 h'
theorem θ_le {a b : N} : C.le (C.θ a) (C.θ b) ↔ C.le a b := by
  refine C.ind (p := fun b => C.le (C.θ a) (C.θ b) ↔ C.le a b)
    (C.I_iff (C.I_θ (C.I_le _)) (C.I_le _)) ?_ (fun n ih => ?_) b
  · rw [C.θ_z, C.le_z, C.le_z]
    exact ⟨fun h => C.θ_inj (h.trans C.θ_z.symm), fun h => h ▸ C.θ_z⟩
  · rw [C.θ_s, C.le_s, C.le_s, ih, ← C.θ_s]
    exact or_congr Iff.rfl ⟨fun h => C.θ_inj h, fun h => h ▸ rfl⟩
theorem θ_ev (a : N) : C.ev (C.θ a) ↔ C.ev a := by
  refine C.ind (p := fun a => C.ev (C.θ a) ↔ C.ev a) (C.I_iff (C.I_θ C.I_ev) C.I_ev) ?_
    (fun n ih => ?_) a
  · rw [C.θ_z]
  · rw [C.θ_s, C.ev_s, C.ev_s, ih]
theorem noFix (a : N) : C.s (C.θ a) ≠ a := fun h => by
  have h1 := C.ev_s (C.θ a)
  rw [h, C.θ_ev] at h1
  exact iff_not_self h1

theorem noFix' {a : N} : C.θ a ≠ C.s a := fun h => by
  have h1 := C.θ_ev a
  rw [h, C.ev_s] at h1
  exact iff_not_self h1.symm

/-! ### The integers: `pos n = n`, `neg n = -(n+1)` -/
inductive Zt (N : Type u) where
  | pos (n : N)
  | neg (n : N)
open Zt
/-- `St z w`: `w` is the next integer after `z`, that is `w = θ z + 1`. -/
inductive Nx : Zt N → Zt N → Prop
  | p (n) : Nx (pos n) (pos (C.s (C.θ n)))
  | o : Nx (neg C.z) (pos C.z)
  | n (n) : Nx (neg (C.s n)) (neg (C.θ n))
theorem nx_ex (z : Zt N) : ∃ w, C.Nx z w := by
  cases z with
  | pos n => exact ⟨_, .p n⟩
  | neg n =>
    rcases C.cases n with rfl | ⟨m, rfl⟩
    · exact ⟨_, .o⟩
    · exact ⟨_, .n m⟩
theorem nx_ex' (w : Zt N) : ∃ z, C.Nx z w := by
  cases w with
  | pos n =>
    rcases C.cases n with rfl | ⟨m, rfl⟩
    · exact ⟨_, .o⟩
    · obtain ⟨k, rfl⟩ := C.θ_surj m; exact ⟨_, .p k⟩
  | neg n => obtain ⟨k, rfl⟩ := C.θ_surj n; exact ⟨_, .n k⟩
theorem nx_fun {z a b : Zt N} (h : C.Nx z a) (h' : C.Nx z b) : a = b := by
  generalize hz : z = z' at h'
  cases h <;> cases h' <;> simp_all
  · exact absurd hz.symm (C.s_ne _)
  · exact absurd hz (C.s_ne _)
  · exact congrArg _ (C.s_inj hz)
theorem nx_inj {z a b : Zt N} (h : C.Nx a z) (h' : C.Nx b z) : a = b := by
  generalize hz : z = z' at h'
  cases h <;> cases h' <;> simp_all
  · exact C.θ_inj (C.s_inj hz)
  · exact absurd hz (C.s_ne _)
  · exact absurd hz.symm (C.s_ne _)
  · exact congrArg _ (C.θ_inj hz)

/-- An internal set of integers. -/
def IZt (p : Zt N → Prop) : Prop := (C.I fun n => p (pos n)) ∧ C.I fun n => p (neg n)

theorem chain0 {p : Zt N → Prop} (hp : C.IZt p) (hc : ∀ z w, C.Nx z w → (p z ↔ p w))
    (h0 : p (pos C.z)) (z : Zt N) : p z := by
  have h1 : ∀ n, ∀ k, C.le k n → p (pos k) := by
    refine C.ind (C.I_all hp.1) (fun k h => (C.le_z k).1 h ▸ h0) fun n ih k hk => ?_
    rcases (C.le_s _ _).1 hk with h | rfl
    · exact ih k h
    · refine Classical.byContradiction fun hn => ?_
      have a1 : ¬ C.le (C.s (C.θ (C.s n))) n := fun h => hn ((hc _ _ (.p _)).2 (ih _ h))
      obtain ⟨j, rfl⟩ := C.θ_surj n
      have a2 : ¬ C.le j (C.θ j) := fun h => hn ((hc _ _ (.p j)).1 (ih _ h))
      have a3 := C.not_le a2
      have a4 := C.θ_le.2 a3
      rw [C.θ_s] at a4 a1
      rcases C.cases (C.θ j) with e | ⟨m, e⟩
      · rw [e] at a4; exact absurd ((C.le_z _).1 a4) (C.s_ne _)
      · rw [e] at a4 a1
        rcases (C.le_s _ _).1 a4 with h | h
        · exact a1 (C.s_le_s.2 h)
        · rw [← e] at h
          exact C.noFix _ h
  have h2 : ∀ n, ∀ k, C.le k n → p (neg k) := by
    refine C.ind (C.I_all hp.2) (fun k h => (C.le_z k).1 h ▸ (hc _ _ .o).2 h0) fun n ih k hk => ?_
    rcases (C.le_s _ _).1 hk with h | rfl
    · exact ih k h
    · refine Classical.byContradiction fun hn => ?_
      have a1 : ¬ C.le (C.θ n) n := fun h => hn ((hc _ _ (.n _)).2 (ih _ h))
      obtain ⟨j, hj⟩ := C.θ_surj (C.s n)
      have a2 : ¬ C.le (C.s j) n := fun h => hn (hj ▸ (hc _ _ (.n j)).1 (ih _ h))
      have a3 := C.not_le a2
      have a4 := C.s_le_s.1 a3
      have a5 := C.not_le a1
      rw [← hj, C.θ_le] at a5
      have := C.le_antisymm a4 a5
      subst this
      exact C.noFix' hj
  cases z with
  | pos n => exact h1 n n (C.le_rfl n)
  | neg n => exact h2 n n (C.le_rfl n)
theorem chain {p : Zt N → Prop} (hp : C.IZt p) (hc : ∀ z w, C.Nx z w → (p z ↔ p w)) :
    (∀ z, p z) ∨ ∀ z, ¬ p z := by
  by_cases h : p (pos C.z)
  · exact .inl (C.chain0 hp hc h)
  · exact .inr (C.chain0 (p := fun z => ¬ p z) ⟨C.I_not hp.1, C.I_not hp.2⟩
      (fun z w h => not_congr (hc z w h)) h)

/-- The order of the integers. -/
def zle : Zt N → Zt N → Prop
  | pos a, pos b => C.le a b
  | neg _, pos _ => True
  | pos _, neg _ => False
  | neg a, neg b => C.le b a
theorem zle_rfl (a : Zt N) : C.zle a a := by cases a <;> exact C.le_rfl _
theorem zle_trans {a b c : Zt N} (h : C.zle a b) (h' : C.zle b c) : C.zle a c := by
  cases a <;> cases b <;> cases c <;> simp only [zle] at * <;> first | trivial | exact C.le_trans h h' | exact C.le_trans h' h
theorem zle_antisymm {a b : Zt N} (h : C.zle a b) (h' : C.zle b a) : a = b := by
  cases a <;> cases b <;> simp only [zle] at *
  · rw [C.le_antisymm h h']
  · rw [C.le_antisymm h' h]
theorem zle_total (a b : Zt N) : C.zle a b ∨ C.zle b a := by
  cases a <;> cases b <;> simp only [zle, or_true, true_or]
  · exact C.le_total _ _
  · exact C.le_total _ _
theorem nx_mono {a b a' b' : Zt N} (h : C.Nx a a') (h' : C.Nx b b') : C.zle a b ↔ C.zle a' b' := by
  cases h <;> cases h' <;> simp only [zle, C.s_le_s, C.θ_le, C.z_le]
  · simp [C.le_z, C.s_ne]
  · simp [C.le_z, C.s_ne]
theorem nx_ne {a b : Zt N} (h : C.Nx a b) : a ≠ b := by
  cases h with
  | p n => exact fun h => C.noFix n (Zt.pos.inj h).symm
  | o => exact fun h => nomatch h
  | n n => exact fun h => C.noFix' (Zt.neg.inj h).symm
theorem I_zle (a : Zt N) : C.IZt (C.zle a) := by
  cases a with
  | pos a => exact ⟨C.I_le a, C.I_cst False⟩
  | neg a => exact ⟨C.I_cst True, C.I_ge a⟩
theorem I_zge (a : Zt N) : C.IZt fun b => C.zle b a := by
  cases a with
  | pos a => exact ⟨C.I_ge a, C.I_cst True⟩
  | neg a => exact ⟨C.I_cst False, C.I_le a⟩
/-- An internal set of integers, closed under predecessor, that contains the predecessor of `z`
but not `z`. -/
theorem cut (z : Zt N) : ∃ p, C.IZt p ∧ ¬ p z ∧ (∀ w, C.Nx w z → p w) ∧
    ∀ y y', p y → C.Nx y' y → p y' := by
  obtain ⟨w, hw⟩ := C.nx_ex' z
  rcases C.zle_total w z with h | h
  · refine ⟨fun y => C.zle y w, C.I_zge w, fun h' => C.nx_ne hw (C.zle_antisymm h h'),
      fun w' h' => C.nx_inj hw h' ▸ C.zle_rfl w, fun y y' hy hs => ?_⟩
    exact (C.nx_mono hs hw).2 (C.zle_trans hy h)
  · refine ⟨fun y => C.zle w y, C.I_zle w, fun h' => C.nx_ne hw (C.zle_antisymm h' h),
      fun w' h' => C.nx_inj hw h' ▸ C.zle_rfl w, fun y y' hy hs => ?_⟩
    exact (C.nx_mono hw hs).2 (C.zle_trans h hy)
end CS
end IZ.Dir
