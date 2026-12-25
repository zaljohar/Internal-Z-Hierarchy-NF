/-
The objects above the base tiers.  An object `v` that contains the marker `m` has the members
`u ∈ j(v)`, `u ≠ m`; the membership of the base objects is given by the set `ρ`.  The levels
`D n` are sets of the starting model.
-/
import InternalZ.Direct.Emb
namespace IZ.Dir
universe u
variable {M : Type u}

structure Bas (E : M → M → Prop) (S : M → Prop) (j : M → M) where
  h : IsBoffa0 E S j
  m : M
  m_j : j m = m
  B : M
  ρ : M
  m_B : ¬ E m B
  m_v : ∀ v, E v B → ¬ E m v
  ρ_ty : ∀ c y, SRel E ρ c y → ∃ u v, E u B ∧ E v B ∧ Sg E c u ∧ y = j v
  b_ext : ∀ v v', E v B → E v' B → (∃ c, SRel E ρ c (j v)) →
    (∀ c, SRel E ρ c (j v) ↔ SRel E ρ c (j v')) → v = v'
  b0 : M
  b1 : M
  b0B : E b0 B
  b1B : E b1 B
  b01 : ∀ v c c', Sg E c b0 → Sg E c' b1 → SRel E ρ c v → ¬ SRel E ρ c' v
  i0 : M
  i1 : M
  i0E : Emb E i0 B B
  i1E : Emb E i1 B B
  i01 : ∀ a a' c, SRel E i0 a c → ¬ SRel E i1 a' c
  PB : M
  PB_iff : ∀ s, E s PB ↔ S s ∧ ∀ q, E q s → E q B
  κ : M
  κE : Emb E κ PB (j B)
  ω : M
  ωE : Emb E ω (j B) PB
  ω0 : ∀ x s, SRel E ω x s → ¬ E b0 s ∧ ¬ E b1 s

namespace Bas
variable {E : M → M → Prop} {S : M → Prop} {j : M → M} (A : Bas E S j)
include A

/-- `u` is a member of the object `v`, where `y = j(v)`. -/
abbrev mS (u y : M) : Prop := (∃ c, Sg E c u ∧ SRel E A.ρ c y) ∨ (E A.m y ∧ E u y ∧ u ≠ A.m)
/-- The elements of `y` other than `m` form a nonempty extension of a base object. -/
abbrev Be (y : M) : Prop := ∃ v, E v (j A.B) ∧ (∃ c, SRel E A.ρ c v) ∧
  ∀ u, (E u y ∧ u ≠ A.m) ↔ ∃ c, Sg E c u ∧ SRel E A.ρ c v
abbrev Mem (u v : M) : Prop := A.mS u (j v)
theorem mj (v : M) : E A.m (j v) ↔ E A.m v := by
  have := A.h.j_mem A.m v; rwa [A.m_j] at this
theorem step_ex (D : M) : ∃ D', ∀ v, E v D' ↔ E v A.B ∨
    (E A.m v ∧ (∀ u, E u (j v) → u ≠ A.m → E u D) ∧ ¬ A.Be (j v)) := by
  haveI := A.h.ne
  obtain ⟨D1, _, h1⟩ := ins_ex A.h D A.m
  obtain ⟨P, _, hP⟩ := A.h.power D1
  obtain ⟨W, _, hW⟩ := cmp A.h 1 (p := fun y => E A.m y ∧ ¬ A.Be y) (by unfold Be Sg; st) P
  obtain ⟨W, rfl⟩ := A.h.j_surj W
  obtain ⟨C, _, hC⟩ := un_ex A.h A.B W
  refine ⟨C, fun v => (hC v).trans (or_congr Iff.rfl ?_)⟩
  rw [← A.h.j_mem v W, hW, hP, A.mj]
  constructor
  · rintro ⟨h2, h3, h4⟩
    exact ⟨h3, fun u hu hn => ((h1 u).1 (h2 u hu)).resolve_right hn, h4⟩
  · rintro ⟨h2, h3, h4⟩
    refine ⟨fun u hu => (h1 u).2 ?_, h2, h4⟩
    by_cases hn : u = A.m
    · exact .inr hn
    · exact .inl (h3 u hu hn)
/-- The levels. -/
noncomputable def D : Nat → M
  | 0 => A.B
  | n+1 => (A.step_ex (D n)).choose
theorem d_succ (n : Nat) {v : M} : E v (A.D (n+1)) ↔ E v A.B ∨
    (E A.m v ∧ (∀ u, E u (j v) → u ≠ A.m → E u (A.D n)) ∧ ¬ A.Be (j v)) := (A.step_ex _).choose_spec v
theorem d_cases : ∀ {n : Nat} {v : M}, E v (A.D n) → E v A.B ∨ (E A.m v ∧ ¬ A.Be (j v))
  | 0, _, h => .inl h
  | n+1, _, h => ((A.d_succ n).1 h).imp id fun h => ⟨h.1, h.2.2⟩
theorem d_B : ∀ (n : Nat) {v : M}, E v A.B → E v (A.D n)
  | 0, _, h => h
  | n+1, _, h => (A.d_succ n).2 (.inl h)
theorem d_up : ∀ {n : Nat} {v : M}, E v (A.D n) → E v (A.D (n+1))
  | 0, _, h => A.d_B 1 h
  | _+1, _, h => (A.d_succ _).2 (((A.d_succ _).1 h).imp id fun h =>
      ⟨h.1, fun u hu hn => d_up (h.2.1 u hu hn), h.2.2⟩)
theorem d_mono {n k : Nat} (h : n ≤ k) {v : M} (hv : E v (A.D n)) : E v (A.D k) := by
  induction h with
  | refl => exact hv
  | step _ ih => exact A.d_up ih
theorem m_D : ∀ n : Nat, ¬ E A.m (A.D n)
  | 0, h => A.m_B h
  | n+1, h => ((A.d_succ n).1 h).elim A.m_B fun h => not_self A.h _ h.1
theorem mem_B {u v : M} (hv : E v A.B) : A.Mem u v ↔ ∃ c, Sg E c u ∧ SRel E A.ρ c (j v) :=
  ⟨fun h => h.resolve_right fun h => A.m_v v hv ((A.mj v).1 h.1), .inl⟩
theorem mem_m {u v : M} (hv : E A.m v) : A.Mem u v ↔ E u (j v) ∧ u ≠ A.m := by
  constructor
  · rintro (⟨c, _, h⟩ | h)
    · obtain ⟨_, v', _, h1, _, e⟩ := A.ρ_ty _ _ h
      rw [A.h.j_inj _ _ e] at hv; exact absurd hv (A.m_v _ h1)
    · exact h.2
  · exact fun h => .inr ⟨(A.mj v).2 hv, h⟩
theorem mem_BB {u v : M} (hv : E v A.B) (h : A.Mem u v) : E u A.B := by
  obtain ⟨c, h1, h2⟩ := (A.mem_B hv).1 h
  obtain ⟨u', _, h3, _, h4, _⟩ := A.ρ_ty _ _ h2
  rw [sg_inj h1 h4]; exact h3
theorem mem_succ {n : Nat} {u v : M} (hv : E v (A.D (n+1))) (h : A.Mem u v) : E u (A.D n) := by
  rcases (A.d_succ n).1 hv with h1 | ⟨h1, h2, _⟩
  · exact A.d_B n (A.mem_BB h1 h)
  · have := (A.mem_m h1).1 h; exact h2 u this.1 this.2
theorem mem_D {n : Nat} {u v : M} (hv : E v (A.D n)) (h : A.Mem u v) : E u (A.D n) := by
  cases n with
  | zero => exact A.mem_BB hv h
  | succ n => exact A.d_up (A.mem_succ hv h)

/-- `v` is a set of the new structure. -/
abbrev St (v : M) : Prop := E A.m v ∨ ∃ u, A.Mem u v
theorem code {n : Nat} {Y : M} (hY : ∀ u, E u Y → E u (A.D n)) :
    ∃ v, E v (A.D (n+1)) ∧ A.St v ∧ ∀ u, A.Mem u v ↔ E u Y := by
  obtain ⟨y, _, hy⟩ := ins_ex A.h Y A.m
  have e : ∀ u, (E u y ∧ u ≠ A.m) ↔ E u Y := fun u => by
    rw [hy]; constructor
    · exact fun h => h.1.resolve_right h.2
    · exact fun h => ⟨.inl h, fun e => A.m_D n (e ▸ hY u h)⟩
  by_cases hb : A.Be y
  · obtain ⟨v, h1, ⟨c, hc⟩, h2⟩ := hb
    obtain ⟨v, rfl⟩ := A.h.j_surj v
    have h1 := (A.h.j_mem _ _).1 h1
    have h3 : ∀ u, A.Mem u v ↔ E u Y := fun u => (A.mem_B h1).trans ((h2 u).symm.trans (e u))
    obtain ⟨u, _, _, _, hu, _⟩ := A.ρ_ty _ _ hc
    exact ⟨v, A.d_B _ h1, .inr ⟨u, (A.mem_B h1).2 ⟨c, hu, hc⟩⟩, h3⟩
  · obtain ⟨v, rfl⟩ := A.h.j_surj y
    have hm : E A.m v := (A.mj v).1 ((hy _).2 (.inr rfl))
    refine ⟨v, (A.d_succ n).2 (.inr ⟨hm, fun u hu hn => hY u ((e u).1 ⟨hu, hn⟩), hb⟩), .inl hm,
      fun u => (A.mem_m hm).trans (e u)⟩
theorem st_ext {n k : Nat} {v v' : M} (hv : E v (A.D n)) (hv' : E v' (A.D k)) (h1 : A.St v)
    (h2 : A.St v') (he : ∀ u, A.Mem u v ↔ A.Mem u v') : v = v' := by
  have mix : ∀ {n k : Nat} {v v' : M}, E v (A.D n) → E v' (A.D k) → A.St v → (∀ u, A.Mem u v ↔ A.Mem u v') →
      E v A.B → (E A.m v' ∧ ¬ A.Be (j v')) → False := by
    intro n k v v' _ _ h1 he hB h4
    obtain ⟨u, hu⟩ := h1.resolve_left (A.m_v v hB)
    obtain ⟨c, _, hc⟩ := (A.mem_B hB).1 hu
    exact h4.2 ⟨j v, (A.h.j_mem _ _).2 hB, ⟨c, hc⟩, fun u =>
      (A.mem_m h4.1).symm.trans ((he u).symm.trans (A.mem_B hB))⟩
  rcases A.d_cases hv with h3 | h3 <;> rcases A.d_cases hv' with h4 | h4
  · obtain ⟨u, hu⟩ := h1.resolve_left (A.m_v v h3)
    obtain ⟨c, _, hc⟩ := (A.mem_B h3).1 hu
    have key : ∀ {v v' : M}, E v A.B → E v' A.B → (∀ u, A.Mem u v ↔ A.Mem u v') → ∀ c,
        SRel E A.ρ c (j v) → SRel E A.ρ c (j v') := fun {v v'} h3 h4 he c hc => by
      obtain ⟨u, _, _, _, hu, _⟩ := A.ρ_ty _ _ hc
      obtain ⟨c', h5, h6⟩ := (A.mem_B h4).1 ((he u).1 ((A.mem_B h3).2 ⟨c, hu, hc⟩))
      rw [sg_uniq A.h hu h5]; exact h6
    exact A.b_ext v v' h3 h4 ⟨c, hc⟩ fun c => ⟨key h3 h4 he c, key h4 h3 (fun u => (he u).symm) c⟩
  · exact (mix hv hv' h1 he h3 h4).elim
  · exact (mix hv' hv h2 (fun u => (he u).symm) h4 h3).elim
  · have m1 := (A.mj v).2 h3.1
    have m2 := (A.mj v').2 h4.1
    refine A.h.j_inj _ _ (A.h.ext _ _ (A.h.nonempty_set _ _ m1) (A.h.nonempty_set _ _ m2) fun z => ?_)
    by_cases hz : z = A.m
    · rw [hz]; exact ⟨fun _ => m2, fun _ => m1⟩
    · have := he z
      rw [A.mem_m h3.1, A.mem_m h4.1] at this
      exact ⟨fun h => (this.1 ⟨h, hz⟩).1, fun h => (this.2 ⟨h, hz⟩).1⟩

/-! ### The structure and its permutations -/
abbrev U : Type u := {v : M // ∃ n, E v (A.D n)}
def EU (a b : A.U) : Prop := A.Mem a.1 b.1
theorem lvU (x y : A.U) : ∃ n, E x.1 (A.D n) ∧ E y.1 (A.D n) := by
  obtain ⟨n, hn⟩ := x.2; obtain ⟨k, hk⟩ := y.2
  exact ⟨max n k, A.d_mono (Nat.le_max_left _ _) hn, A.d_mono (Nat.le_max_right _ _) hk⟩
theorem extU {a b : A.U} (h1 : A.St a.1) (h2 : A.St b.1) (he : ∀ u, A.Mem u a.1 ↔ A.Mem u b.1) : a = b := by
  obtain ⟨n, hn⟩ := a.2; obtain ⟨k, hk⟩ := b.2
  exact Subtype.ext (A.st_ext hn hk h1 h2 he)
variable {A} in
def U.dn (x : A.U) {u : M} (h : A.Mem u x.1) : A.U := ⟨u, x.2.imp fun _ hx => A.mem_D hx h⟩

/-- `π` is given by a set on every level. -/
def Cod (π : A.U → A.U) : Prop := ∀ n, ∃ n' f, ∀ u : A.U, E u.1 (A.D n) →
  E (π u).1 (A.D n') ∧ ∀ w, SRel E f u.1 w ↔ w = (π u).1
structure Gd (π π' : A.U → A.U) : Prop where
  inv : ∀ v, π' (π v) = v
  inv' : ∀ v, π (π' v) = v
  cod : A.Cod π
  cod' : A.Cod π'
variable {A} in
theorem Gd.symm {π π' : A.U → A.U} (g : A.Gd π π') : A.Gd π' π := ⟨g.inv', g.inv, g.cod', g.cod⟩
variable {A} in
theorem Cod.comp {π τ : A.U → A.U} (h1 : A.Cod π) (h2 : A.Cod τ) : A.Cod fun v => τ (π v) := by
  haveI := A.h.ne
  intro n
  obtain ⟨n', f, hf⟩ := h1 n
  obtain ⟨n'', g, hg⟩ := h2 n'
  obtain ⟨k, hk⟩ := rel_ex A.h 0 (R := fun a c => ∃ b, SRel E f a b ∧ SRel E g b c) (by st) (A.D n) (A.D n'')
  refine ⟨n'', k, fun u hu => ?_⟩
  obtain ⟨a1, a2⟩ := hf u hu
  obtain ⟨a3, a4⟩ := hg _ a1
  refine ⟨a3, fun w => (hk _ _).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, _, b, hb, hc⟩
    rw [(a2 b).1 hb] at hc; exact (a4 w).1 hc
  · rintro rfl; exact ⟨hu, a3, _, (a2 _).2 rfl, (a4 _).2 rfl⟩
variable {A} in
theorem Gd.comp {π π' τ τ' : A.U → A.U} (g : A.Gd π π') (g' : A.Gd τ τ') :
    A.Gd (fun v => τ (π v)) (fun v => π' (τ' v)) :=
  ⟨fun v => by rw [g'.inv, g.inv], fun v => by rw [g.inv', g'.inv'], g.cod.comp g'.cod, g'.cod'.comp g.cod'⟩

variable {A} in
theorem Cod.ima {π : A.U → A.U} (g : A.Cod π) (v : A.U) :
    ∃ w : A.U, A.St w.1 ∧ ∀ y : A.U, A.EU y w ↔ ∃ u, A.EU u v ∧ y = π u := by
  haveI := A.h.ne
  obtain ⟨n, hn⟩ := v.2
  obtain ⟨n', f, hf⟩ := g n
  obtain ⟨Y, _, hY⟩ := cmp A.h 0 (p := fun y => ∃ u, A.mS u (j v.1) ∧ SRel E f u y)
    (by unfold mS Sg; st) (A.D n')
  obtain ⟨w, h1, h2, h3⟩ := A.code (n := n') (Y := Y) fun u hu => ((hY u).1 hu).1
  refine ⟨⟨w, _, h1⟩, h2, fun y => (h3 y.1).trans ((hY y.1).trans ⟨?_, ?_⟩)⟩
  · rintro ⟨_, u, hu, hf'⟩
    exact ⟨v.dn hu, hu, Subtype.ext (((hf (v.dn hu) (A.mem_D hn hu)).2 _).1 hf')⟩
  · rintro ⟨u, hu, rfl⟩
    have := hf u (A.mem_D hn hu)
    exact ⟨this.1, u.1, hu, (this.2 _).2 rfl⟩
/-- The action of `π` one type higher. -/
noncomputable def lft (π : A.U → A.U) (v : A.U) : A.U :=
  open Classical in if h : (∃ u, A.EU u v) ∧ ∃ w : A.U, A.St w.1 ∧ ∀ y : A.U, A.EU y w ↔ ∃ u, A.EU u v ∧ y = π u
    then h.2.choose else v
theorem lft_spec {π : A.U → A.U} (g : A.Cod π) (v : A.U) :
    ((∃ u, A.EU u v) → A.St (A.lft π v).1) ∧ (∀ y : A.U, A.EU y (A.lft π v) ↔ ∃ u, A.EU u v ∧ y = π u) ∧
    ((¬ ∃ u, A.EU u v) → A.lft π v = v) := by
  by_cases hn : ∃ u, A.EU u v
  · have hh := And.intro hn (g.ima v)
    have e : A.lft π v = hh.2.choose := by unfold lft; rw [dite_eq_left hh]
    rw [e]
    exact ⟨fun _ => hh.2.choose_spec.1, hh.2.choose_spec.2, fun h => absurd hn h⟩
  · have e : A.lft π v = v := by unfold lft; rw [dite_eq_right fun h => hn h.1]
    rw [e]
    exact ⟨fun h => absurd h hn, fun y => ⟨fun h => absurd ⟨y, h⟩ hn, fun ⟨u, hu, _⟩ => absurd ⟨u, hu⟩ hn⟩,
      fun _ => rfl⟩
theorem lft_mem {π : A.U → A.U} (g : A.Cod π) (inj : ∀ a b, π a = π b → a = b) (u v : A.U) :
    A.EU u v ↔ A.EU (π u) (A.lft π v) := by
  rw [(A.lft_spec g v).2.1]
  exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨t, ht, e⟩ => inj _ _ e ▸ ht⟩
theorem extU' {a b : A.U} (h1 : A.St a.1) (h2 : A.St b.1) (he : ∀ u, A.EU u a ↔ A.EU u b) : a = b :=
  A.extU h1 h2 fun _ => ⟨fun h => (he (a.dn h)).1 h, fun h => (he (b.dn h)).2 h⟩
theorem lft_inv {π π' : A.U → A.U} (g : A.Gd π π') (v : A.U) : A.lft π' (A.lft π v) = v := by
  obtain ⟨h1, h2, h3⟩ := A.lft_spec g.cod v
  obtain ⟨h1', h2', h3'⟩ := A.lft_spec g.cod' (A.lft π v)
  by_cases hn : ∃ u, A.EU u v
  · have key : ∀ w, A.EU w (A.lft π' (A.lft π v)) ↔ A.EU w v := fun w => by
      rw [h2']; constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨t, ht, rfl⟩ := (h2 u).1 hu
        rw [g.inv t]; exact ht
      · exact fun hw => ⟨π w, (h2 _).2 ⟨w, hw, rfl⟩, (g.inv w).symm⟩
    obtain ⟨u, hu⟩ := hn
    exact A.extU' (.inr ⟨u.1, (key u).2 hu⟩) (.inr ⟨u.1, hu⟩) key
  · have e := h3 hn
    rw [e] at h3' ⊢; exact h3' hn
theorem mS_j {u y : M} {n : Nat} (hy : E y (j (A.D n))) (h : A.mS u y) :
    ∃ v u' : A.U, y = j v.1 ∧ u = u'.1 ∧ A.EU u' v ∧ E v.1 (A.D n) := by
  obtain ⟨v, rfl⟩ := A.h.j_surj y
  have hv := (A.h.j_mem _ _).1 hy
  exact ⟨⟨v, n, hv⟩, ⟨u, n, A.mem_D hv h⟩, rfl, rfl, h, hv⟩
theorem lft_cod {π : A.U → A.U} (g : A.Cod π) : A.Cod (A.lft π) := by
  haveI := A.h.ne
  intro n
  obtain ⟨n', f, hf⟩ := g n
  have lev : ∀ v : A.U, E v.1 (A.D n) → E (A.lft π v).1 (A.D (max n (n'+1))) := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := A.lft_spec g v
    by_cases hn : ∃ u, A.EU u v
    · refine A.d_mono (Nat.le_max_right _ _) ?_
      have h1 := h1 hn
      rcases A.d_cases (A.lft π v).2.choose_spec with h4 | h4
      · exact A.d_B _ h4
      · refine (A.d_succ _).2 (.inr ⟨h4.1, fun u hu hne => ?_, h4.2⟩)
        have hu : A.Mem u (A.lft π v).1 := (A.mem_m h4.1).2 ⟨hu, hne⟩
        obtain ⟨t, ht, e⟩ := (h2 ((A.lft π v).dn hu)).1 hu
        have e : u = (π t).1 := congrArg Subtype.val e
        rw [e]; exact (hf t (A.mem_D hv ht)).1
    · rw [h3 hn]; exact A.d_mono (Nat.le_max_left _ _) hv
  refine ⟨max n (n'+1), ?_⟩
  obtain ⟨G, hG⟩ := rel_ex A.h 1 (R := fun y y' => ((∃ u, A.mS u y) ∧ (∃ u, A.mS u y') ∧
      ∀ w, A.mS w y' ↔ ∃ u, A.mS u y ∧ SRel E f u w) ∨ ((¬ ∃ u, A.mS u y) ∧ y' = y))
    (by unfold mS Sg; st) (j (A.D n)) (j (A.D (max n (n'+1))))
  obtain ⟨G, rfl⟩ := A.h.j_surj G
  refine ⟨G, fun v hv => ⟨lev v hv, fun w => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := A.lft_spec g v
  have key : ∀ w, A.Mem w (A.lft π v).1 ↔ ∃ u, A.Mem u v.1 ∧ SRel E f u w := fun w => by
    constructor
    · intro hw
      obtain ⟨t, ht, e⟩ := (h2 ((A.lft π v).dn hw)).1 hw
      exact ⟨t.1, ht, ((hf t (A.mem_D hv ht)).2 _).2 (congrArg Subtype.val e)⟩
    · rintro ⟨u, hu, hw⟩
      rw [((hf (v.dn hu) (A.mem_D hv hu)).2 w).1 hw]
      exact (h2 _).2 ⟨v.dn hu, hu, rfl⟩
  rw [← srel_j A.h, hG]
  constructor
  · rintro ⟨_, h5, h6⟩
    have hw := (A.h.j_mem _ _).1 h5
    rcases h6 with ⟨_, h7, h8⟩ | ⟨h7, h8⟩
    · have h7' := h7
      obtain ⟨u, hu⟩ := h7'
      refine congrArg Subtype.val (A.extU (a := ⟨w, _, hw⟩) (b := A.lft π v) (.inr h7) (.inr ⟨u, ?_⟩) fun u => ?_)
      · exact (key u).2 ((h8 u).1 hu)
      · exact (h8 u).trans (key u).symm
    · rw [h3 fun ⟨u, hu⟩ => h7 ⟨u.1, hu⟩]; exact A.h.j_inj _ _ h8
  · rintro rfl
    refine ⟨(A.h.j_mem _ _).2 hv, (A.h.j_mem _ _).2 (lev v hv), ?_⟩
    by_cases hn : ∃ u, A.EU u v
    · refine .inl ⟨hn.elim fun u hu => ⟨u.1, hu⟩, ?_, key⟩
      obtain ⟨u, hu⟩ := hn
      exact ⟨(π u).1, (h2 _).2 ⟨u, hu, rfl⟩⟩
    · refine .inr ⟨fun ⟨u, hu⟩ => hn ⟨v.dn hu, hu⟩, by rw [h3 hn]⟩
variable {A} in
theorem Gd.lft {π π' : A.U → A.U} (g : A.Gd π π') : A.Gd (A.lft π) (A.lft π') :=
  ⟨A.lft_inv g, A.lft_inv g.symm, A.lft_cod g.cod, A.lft_cod g.cod'⟩
noncomputable def pit (π : A.U → A.U) : Nat → A.U → A.U
  | 0 => π
  | n+1 => A.lft (pit π n)
variable {A} in
theorem Gd.pit {π π' : A.U → A.U} (g : A.Gd π π') : ∀ n, A.Gd (A.pit π n) (A.pit π' n)
  | 0 => g
  | n+1 => (g.pit n).lft
variable {A} in
theorem Gd.inj {π π' : A.U → A.U} (g : A.Gd π π') (a b : A.U) (e : π a = π b) : a = b := by
  rw [← g.inv a, e, g.inv]

theorem upd_comp' {A B : Type _} (f : A → B) (v : Nat → A) (i : Nat) (x : A) :
    (fun n => f (upd v i x n)) = upd (fun n => f (v n)) i (f x) := by
  funext n; simp only [upd]; split <;> rfl
/-- Stratified formulas are invariant. -/
theorem sat_pit {π π' : A.U → A.U} (g : A.Gd π π') (φ : Fm) : ∀ (σ : Nat → Nat), φ.StratN σ →
    ∀ v : Nat → A.U, φ.sat A.EU v ↔ φ.sat A.EU (fun n => A.pit π (σ n) (v n)) := by
  induction φ with
  | mem i k =>
    intro σ hs v
    simp only [Fm.StratN] at hs
    simp only [Fm.sat, hs]; exact A.lft_mem (g.pit (σ i)).cod (g.pit _).inj _ _
  | eq i k =>
    intro σ hs v
    simp only [Fm.StratN] at hs
    simp only [Fm.sat, hs]; exact ⟨fun e => by rw [e], (g.pit _).inj _ _⟩
  | fls => intro _ _ _; exact Iff.rfl
  | imp p q hp hq => intro σ hs v; simp only [Fm.sat]; rw [hp σ hs.1 v, hq σ hs.2 v]
  | all i p hp =>
    intro σ ⟨k, hs⟩ v
    have key : ∀ x, (fun n => A.pit π (upd σ i k n) (upd v i x n)) =
        upd (fun n => A.pit π (σ n) (v n)) i (A.pit π k x) := fun x => by
      funext n; simp only [upd]; split <;> rfl
    simp only [Fm.sat]; constructor
    · intro hx x
      have := (hp _ hs _).1 (hx (A.pit π' k x))
      rw [key, (g.pit k).inv'] at this; exact this
    · intro hx x
      refine (hp _ hs _).2 ?_
      rw [key]; exact hx _
theorem pit_fix {π π' : A.U → A.U} (g : A.Gd π π') {r : Nat} (hf : ∀ v : A.U, E v.1 (A.D r) → π v = v) :
    ∀ (k : Nat) (v : A.U), E v.1 (A.D r) → A.pit π k v = v
  | 0, v, hv => hf v hv
  | k+1, v, hv => by
    obtain ⟨h1, h2, h3⟩ := A.lft_spec (g.pit k).cod v
    by_cases hn : ∃ u, A.EU u v
    · refine A.extU' (h1 hn) (hn.elim fun u hu => .inr ⟨u.1, hu⟩) fun w => ?_
      show A.EU w (A.lft (A.pit π k) v) ↔ _
      rw [h2]; constructor
      · rintro ⟨u, hu, rfl⟩; rw [pit_fix g hf k u (A.mem_D hv hu)]; exact hu
      · exact fun hw => ⟨w, hw, (pit_fix g hf k w (A.mem_D hv hw)).symm⟩
    · exact h3 hn
theorem pit_low {π π' : A.U → A.U} (g : A.Gd π π') {l s : Nat} (hls : 1 ≤ s)
    (hf : ∀ v : A.U, E v.1 (A.D l) → E (π v).1 (A.D s)) :
    ∀ (k : Nat) (v : A.U), E v.1 (A.D l) → E (A.pit π k v).1 (A.D (s+k))
  | 0, v, hv => hf v hv
  | k+1, v, hv => by
    obtain ⟨h1, h2, h3⟩ := A.lft_spec (g.pit k).cod v
    show E (A.lft (A.pit π k) v).1 _
    by_cases hn : ∃ u, A.EU u v
    · rcases A.d_cases (A.lft (A.pit π k) v).2.choose_spec with h4 | h4
      · exact A.d_B _ h4
      · refine (A.d_succ _).2 (.inr ⟨h4.1, fun u hu hne => ?_, h4.2⟩)
        have hu : A.Mem u (A.lft (A.pit π k) v).1 := (A.mem_m h4.1).2 ⟨hu, hne⟩
        obtain ⟨t, ht, e⟩ := (h2 ((A.lft (A.pit π k) v).dn hu)).1 hu
        have e : u = (A.pit π k t).1 := congrArg Subtype.val e
        rw [e]; exact pit_low g hls hf k t (A.mem_D hv ht)
    · rw [h3 hn]
      rcases A.d_cases hv with h4 | h4
      · exact A.d_B _ h4
      · exact A.d_mono (n := 1) (by omega) ((A.d_succ 0).2 (.inr ⟨h4.1, fun u hu hne =>
          absurd ⟨v.dn ((A.mem_m h4.1).2 ⟨hu, hne⟩), (A.mem_m h4.1).2 ⟨hu, hne⟩⟩ hn, h4.2⟩))
end Bas
end IZ.Dir
