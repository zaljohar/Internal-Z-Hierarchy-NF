/-
Separation and Replacement for stratified formulas in the structure of `Levels.lean`.  Quantifiers
over the structure are reduced to a level by permutations; then `j` is removed.
-/
import InternalZ.Direct.Levels
namespace IZ.Dir
universe u
variable {M : Type u}
namespace Bas
variable {E : M → M → Prop} {S : M → Prop} {j : M → M} (A : Bas E S j)
include A

theorem i01j {a a' c : M} (h1 : SRel E (j A.i0) a c) (h2 : SRel E (j A.i1) a' c) : False := by
  obtain ⟨a, rfl⟩ := A.h.j_surj a; obtain ⟨a', rfl⟩ := A.h.j_surj a'
  obtain ⟨c, rfl⟩ := A.h.j_surj c
  exact A.i01 _ _ _ ((srel_j A.h _ _ _).1 h1) ((srel_j A.h _ _ _).1 h2)
/-- Every level is embedded in the base. -/
theorem to_B : ∀ n : Nat, ∃ f, Emb E f (A.D n) A.B
  | 0 => by
    haveI := A.h.ne
    obtain ⟨f, hf, _⟩ := emb_of A.h 0 (R := fun a b => a = b) (by st) (A := A.D 0) (B := A.B)
      (fun a ha => ⟨a, ha, rfl⟩) (fun a a' b b' _ _ _ _ h1 h2 => by rw [h1, h2])
    exact ⟨f, hf⟩
  | n+1 => by
    haveI := A.h.ne
    obtain ⟨f, hf⟩ := to_B n
    have hi0 := A.i0E.do_j A.h
    have hi1 := A.i1E.do_j A.h
    have hV : ∀ {V}, E V (j (A.D (n+1))) → ¬ E V (j A.B) → E A.m V ∧ ∀ u, E u V → u ≠ A.m → E u (A.D n) := by
      intro V h1 h2
      obtain ⟨v, rfl⟩ := A.h.j_surj V
      rw [A.h.j_mem] at h1 h2
      have := ((A.d_succ n).1 h1).resolve_left h2
      exact ⟨(A.mj v).2 this.1, this.2.1⟩
    let Q : M → M → Prop := fun V s => E s A.PB ∧ ∀ u, E u s ↔ ∃ w, E w V ∧ w ≠ A.m ∧ SRel E f w u
    have hQ : ∀ {V V' s s'}, E V (j (A.D (n+1))) → ¬ E V (j A.B) → E V' (j (A.D (n+1))) → ¬ E V' (j A.B) →
        Q V s → Q V' s' → (V = V' ↔ s = s') := by
      intro V V' s s' h1 h2 h3 h4 h5 h6
      constructor
      · rintro rfl
        exact A.h.ext _ _ ((A.PB_iff _).1 h5.1).1 ((A.PB_iff _).1 h6.1).1 fun u => (h5.2 u).trans (h6.2 u).symm
      · rintro rfl
        have key : ∀ {V V'}, E V (j (A.D (n+1))) → ¬ E V (j A.B) → E A.m V' → Q V s → Q V' s → ∀ z, E z V → E z V' := by
          intro V V' h1 h2 hm h5 h6 z hz
          by_cases hn : z = A.m
          · rw [hn]; exact hm
          · obtain ⟨u, hu⟩ := hf.ex ((hV h1 h2).2 z hz hn)
            obtain ⟨w, hw, _, hu'⟩ := (h6.2 u).1 ((h5.2 u).2 ⟨z, hz, hn, hu⟩)
            rw [(hf.iff hu hu').2 rfl]; exact hw
        exact A.h.ext _ _ (A.h.nonempty_set _ _ (hV h1 h2).1) (A.h.nonempty_set _ _ (hV h3 h4).1)
          fun z => ⟨key h1 h2 (hV h3 h4).1 h5 h6 z, key h3 h4 (hV h1 h2).1 h6 h5 z⟩
    obtain ⟨G, hG, _⟩ := emb_of A.h 1 (R := fun V y => (E V (j A.B) ∧ SRel E (j A.i0) V y) ∨
        (¬ E V (j A.B) ∧ ∃ s y0, (E s A.PB ∧ ∀ u, E u s ↔ ∃ w, E w V ∧ w ≠ A.m ∧ SRel E f w u) ∧
          SRel E A.κ s y0 ∧ SRel E (j A.i1) y0 y)) (by st) (A := j (A.D (n+1))) (B := j A.B)
      (fun V hV' => by
        by_cases hb : E V (j A.B)
        · obtain ⟨y, hy⟩ := hi0.ex hb
          exact ⟨y, (hi0.ty hy).2, .inl ⟨hb, hy⟩⟩
        · obtain ⟨s, hs, hs'⟩ := cmp A.h 0 (p := fun u => ∃ w, E w V ∧ w ≠ A.m ∧ SRel E f w u) (by st) A.B
          have hs1 : E s A.PB := (A.PB_iff _).2 ⟨hs, fun q hq => ((hs' q).1 hq).1⟩
          obtain ⟨y0, h0⟩ := A.κE.ex hs1
          obtain ⟨y, hy⟩ := hi1.ex (A.κE.ty h0).2
          exact ⟨y, (hi1.ty hy).2, .inr ⟨hb, s, y0, ⟨hs1, fun u => (hs' u).trans
            ⟨fun h => h.2, fun ⟨w, h1, h2, h3⟩ => ⟨(hf.ty h3).2, w, h1, h2, h3⟩⟩⟩, h0, hy⟩⟩)
      (fun V V' y y' h1 h2 _ _ h3 h4 => by
        rcases h3 with ⟨h3, h5⟩ | ⟨h3, s, y0, h5, h6, h7⟩ <;> rcases h4 with ⟨h4, h5'⟩ | ⟨h4, s', y0', h5', h6', h7'⟩
        · exact hi0.iff h5 h5'
        · exact ⟨fun e => absurd (e ▸ h3) h4, fun e => (A.i01j h5 (e ▸ h7')).elim⟩
        · exact ⟨fun e => absurd (e ▸ h4) h3, fun e => (A.i01j h5' (e ▸ h7)).elim⟩
        · exact (hQ h1 h3 h2 h4 h5 h5').trans ((A.κE.iff h6 h6').trans (hi1.iff h7 h7')))
    obtain ⟨g, hg, _⟩ := hG.un_j A.h
    exact ⟨g, hg⟩

/-- A marker whose presence keeps codes out of level `r`. -/
theorem top : ∀ r : Nat, ∃ t, E t (A.D r) ∧ (t = A.b0 ∨ ¬ E t A.B) ∧
    ∀ v, E v (A.D r) → A.Mem A.b0 v → A.Mem A.b1 v → A.Mem t v → False
  | 0 => ⟨A.b0, A.b0B, .inl rfl, fun v hv h0 h1 _ => by
      obtain ⟨c, h2, h3⟩ := (A.mem_B hv).1 h0
      obtain ⟨c', h4, h5⟩ := (A.mem_B hv).1 h1
      exact A.b01 _ _ _ h2 h4 h3 h5⟩
  | r+1 => by
    obtain ⟨t, h1, _, h3⟩ := top r
    obtain ⟨Y, _, hY⟩ := A.h.pairing A.b0 A.b1
    obtain ⟨Y, _, hY'⟩ := ins_ex A.h Y t
    have hY : ∀ u, E u Y ↔ (u = A.b0 ∨ u = A.b1) ∨ u = t := fun u => (hY' u).trans (or_congr (hY u) Iff.rfl)
    obtain ⟨t', h4, _, h5⟩ := A.code (n := r) (Y := Y) fun u hu => by
      rcases (hY u).1 hu with (rfl | rfl) | rfl
      · exact A.d_B _ A.b0B
      · exact A.d_B _ A.b1B
      · exact h1
    have h6 : ¬ E t' (A.D r) := fun h => h3 t' h ((h5 _).2 ((hY _).2 (.inl (.inl rfl))))
      ((h5 _).2 ((hY _).2 (.inl (.inr rfl)))) ((h5 _).2 ((hY _).2 (.inr rfl)))
    exact ⟨t', h4, .inr fun h => h6 (A.d_B _ h), fun v hv _ _ h7 => h6 (A.mem_succ hv h7)⟩
/-- The base is embedded in every new part of a level. -/
theorem of_B (r : Nat) : ∃ f, Emb E f A.B (A.D (r+1)) ∧ ∀ a b, SRel E f a b → ¬ E b (A.D r) := by
  haveI := A.h.ne
  obtain ⟨t, t1, t2, t3⟩ := A.top r
  let Q : M → M → Prop := fun V s => ∀ u, (E u V ∧ u ≠ A.m) ↔ (u = A.b0 ∨ u = A.b1 ∨ u = t) ∨ E u s
  have inv : ∀ {x s V}, SRel E A.ω x s → Q V s → ∀ u, E u s ↔ (E u V ∧ u ≠ A.m) ∧ E u A.B ∧ u ≠ A.b0 ∧ u ≠ A.b1 := by
    intro x s V h1 h2 u
    have h3 := (A.PB_iff _).1 (A.ωE.ty h1).2
    have h4 := A.ω0 _ _ h1
    constructor
    · exact fun hu => ⟨(h2 u).2 (.inr hu), h3.2 u hu, fun e => h4.1 (e ▸ hu), fun e => h4.2 (e ▸ hu)⟩
    · rintro ⟨h5, h6, h7, h8⟩
      rcases (h2 u).1 h5 with (h | h | h) | h
      · exact absurd h h7
      · exact absurd h h8
      · rcases t2 with e | e
        · exact absurd (h.trans e) h7
        · exact absurd (h ▸ h6) e
      · exact h
  obtain ⟨G, hG, hG'⟩ := emb_of A.h 1 (R := fun x V => E A.m V ∧ ∃ s, SRel E A.ω x s ∧
      ∀ u, (E u V ∧ u ≠ A.m) ↔ (u = A.b0 ∨ u = A.b1 ∨ u = t) ∨ E u s) (by st) (A := j A.B) (B := j (A.D (r+1)))
    (fun x hx => by
      obtain ⟨s, hs⟩ := A.ωE.ex hx
      have h3 := (A.PB_iff _).1 (A.ωE.ty hs).2
      obtain ⟨Y, _, hY⟩ := cmp A.h 0 (p := fun u => (u = A.b0 ∨ u = A.b1 ∨ u = t) ∨ E u s) (by st) (A.D r)
      obtain ⟨v, h4, _, h5⟩ := A.code (n := r) (Y := Y) fun u hu => ((hY u).1 hu).1
      have h6 : ∀ u, A.Mem u v ↔ (u = A.b0 ∨ u = A.b1 ∨ u = t) ∨ E u s := fun u => (h5 u).trans <| (hY u).trans
        ⟨fun h => h.2, fun h => ⟨by
          rcases h with (rfl | rfl | rfl) | h
          · exact A.d_B _ A.b0B
          · exact A.d_B _ A.b1B
          · exact t1
          · exact A.d_B _ (h3.2 _ h), h⟩⟩
      have h7 : ¬ E v (A.D r) := fun h => t3 v h ((h6 _).2 (.inl (.inl rfl))) ((h6 _).2 (.inl (.inr (.inl rfl))))
        ((h6 _).2 (.inl (.inr (.inr rfl))))
      have h8 := ((A.d_cases h4).resolve_left fun h => h7 (A.d_B _ h)).1
      exact ⟨j v, (A.h.j_mem _ _).2 h4, (A.mj v).2 h8, s, hs, fun u => (A.mem_m h8).symm.trans (h6 u)⟩)
    (fun x x' V V' _ _ _ _ ⟨h1, s, h2, h3⟩ ⟨h1', s', h2', h3'⟩ => by
      refine (A.ωE.iff h2 h2').trans ⟨?_, ?_⟩
      · rintro rfl
        refine A.h.ext _ _ (A.h.nonempty_set _ _ h1) (A.h.nonempty_set _ _ h1') fun z => ?_
        by_cases hz : z = A.m
        · rw [hz]; exact ⟨fun _ => h1', fun _ => h1⟩
        · have := (h3 z).trans (h3' z).symm
          exact ⟨fun h => (this.1 ⟨h, hz⟩).1, fun h => (this.2 ⟨h, hz⟩).1⟩
      · rintro rfl
        exact A.h.ext _ _ ((A.PB_iff _).1 (A.ωE.ty h2).2).1 ((A.PB_iff _).1 (A.ωE.ty h2').2).1
          fun u => (inv h2 h3 u).trans (inv h2' h3' u).symm)
  obtain ⟨g, hg, hg'⟩ := hG.un_j A.h
  refine ⟨g, hg, fun a b hab hb => ?_⟩
  obtain ⟨_, _, h1, s, _, h3⟩ := (hG' _ _).1 ((hg' _ _).1 hab)
  have h1 := (A.mj b).1 h1
  exact t3 b hb ((A.mem_m h1).2 ((h3 _).2 (.inl (.inl rfl)))) ((A.mem_m h1).2 ((h3 _).2 (.inl (.inr (.inl rfl)))))
    ((A.mem_m h1).2 ((h3 _).2 (.inl (.inr (.inr rfl)))))
theorem into (l r : Nat) : ∃ f, Emb E f (A.D l) (A.D (r+1)) ∧ ∀ a b, SRel E f a b → ¬ E b (A.D r) := by
  obtain ⟨f, hf⟩ := A.to_B l
  obtain ⟨g, hg, hg'⟩ := A.of_B r
  obtain ⟨k, hk, hk'⟩ := hf.comp A.h hg
  exact ⟨k, hk, fun a b hab => let ⟨_, _, h⟩ := (hk' a b).1 hab; hg' _ _ h⟩

/-- Exchange the domain and the range of an injection. -/
theorem swap {f X Y : M} {N : Nat} (hf : Emb E f X Y) (hX : ∀ a, E a X → E a (A.D N))
    (hY : ∀ a, E a Y → E a (A.D N)) (hd : ∀ a b, E a X → ¬ SRel E f b a) :
    ∃ s : A.U → A.U, A.Gd s s ∧ (∀ v : A.U, E v.1 X → SRel E f v.1 (s v).1) ∧
      ∀ v : A.U, ¬ E v.1 X → (∀ a, ¬ SRel E f a v.1) → s v = v := by
  classical
  haveI := A.h.ne
  let W : A.U → A.U → Prop := fun v w => SRel E f v.1 w.1 ∨ SRel E f w.1 v.1
  have W_fun : ∀ {v w w'}, W v w → W v w' → w = w' := by
    rintro v w w' (h1 | h1) (h2 | h2)
    · exact Subtype.ext ((hf.iff h1 h2).1 rfl)
    · exact (hd _ _ (hf.ty h1).1 h2).elim
    · exact (hd _ _ (hf.ty h2).1 h1).elim
    · exact Subtype.ext ((hf.iff h1 h2).2 rfl)
  let s : A.U → A.U := fun v => if hh : ∃ w, W v w then hh.choose else v
  have s1 : ∀ {v w}, W v w → s v = w := fun {v w} h => by
    have hh : ∃ w, W v w := ⟨w, h⟩
    have : s v = hh.choose := by simp only [s]; rw [dite_eq_left hh]
    rw [this]; exact W_fun hh.choose_spec h
  have s2 : ∀ {v}, (¬ ∃ w, W v w) → s v = v := fun {v} h => by simp only [s]; rw [dite_eq_right h]
  have inv : ∀ v, s (s v) = v := fun v => by
    by_cases h : ∃ w, W v w
    · obtain ⟨w, hw⟩ := h; rw [s1 hw]; exact s1 hw.symm
    · rw [s2 h, s2 h]
  have lift1 : ∀ {a b}, SRel E f a b → ∃ v w : A.U, a = v.1 ∧ b = w.1 := fun h =>
    ⟨⟨_, N, hX _ (hf.ty h).1⟩, ⟨_, N, hY _ (hf.ty h).2⟩, rfl, rfl⟩
  have ex : ∀ {v : A.U} {a}, (SRel E f v.1 a ∨ SRel E f a v.1) → ∃ w : A.U, a = w.1 ∧ W v w := by
    rintro v a (h | h)
    · obtain ⟨_, w, _, rfl⟩ := lift1 h; exact ⟨w, rfl, .inl h⟩
    · obtain ⟨w, _, rfl, _⟩ := lift1 h; exact ⟨w, rfl, .inr h⟩
  have cod : A.Cod s := fun n => by
    obtain ⟨g, hg⟩ := rel_ex A.h 0 (R := fun v w => (SRel E f v w ∨ SRel E f w v) ∨
      ((¬ ∃ a, SRel E f v a ∨ SRel E f a v) ∧ w = v)) (by st) (A.D n) (A.D (max n N))
    refine ⟨max n N, g, fun v hv => ?_⟩
    have hl : E (s v).1 (A.D (max n N)) := by
      by_cases h : ∃ w, W v w
      · obtain ⟨w, hw⟩ := h; rw [s1 hw]
        refine A.d_mono (Nat.le_max_right _ _) ?_
        rcases hw with h | h
        · exact hY _ (hf.ty h).2
        · exact hX _ (hf.ty h).1
      · rw [s2 h]; exact A.d_mono (Nat.le_max_left _ _) hv
    refine ⟨hl, fun w => (hg _ _).trans ⟨?_, ?_⟩⟩
    · rintro ⟨_, _, h | ⟨h, rfl⟩⟩
      · obtain ⟨w, rfl, hw⟩ := ex h; rw [s1 hw]
      · rw [s2 fun ⟨w, hw⟩ => h ⟨w.1, hw⟩]
    · rintro rfl
      refine ⟨hv, hl, ?_⟩
      by_cases h : ∃ w, W v w
      · obtain ⟨w, hw⟩ := h; rw [s1 hw]; exact .inl hw
      · rw [s2 h]; exact .inr ⟨fun ⟨a, ha⟩ => h (let ⟨w, _, hw⟩ := ex ha; ⟨w, hw⟩), rfl⟩
  refine ⟨s, ⟨inv, inv, cod, cod⟩, fun v hv => ?_, fun v h1 h2 => s2 ?_⟩
  · obtain ⟨a, ha⟩ := hf.ex hv
    obtain ⟨w, rfl, hw⟩ := ex (.inl ha)
    rw [s1 hw]; exact ha
  · rintro ⟨w, h | h⟩
    · exact h1 (hf.ty h).1
    · exact h2 _ h

/-- A permutation that fixes level `r` and maps level `l` into level `r + 1`. -/
theorem mover (r l : Nat) (hl : r + 1 ≤ l) : ∃ π π' : A.U → A.U, A.Gd π π' ∧
    (∀ v : A.U, E v.1 (A.D r) → π v = v) ∧ ∀ v : A.U, E v.1 (A.D l) → E (π v).1 (A.D (r+1)) := by
  haveI := A.h.ne
  obtain ⟨X, _, hX⟩ := cmp A.h 0 (p := fun a => ¬ E a (A.D r)) (by st) (A.D l)
  obtain ⟨f, hf, hf'⟩ := A.into l l
  obtain ⟨g, hg, hg'⟩ := A.into l r
  obtain ⟨f1, hf1, hf1'⟩ := hf.restr A.h (A' := X) (B' := A.D (l+1)) (fun a ha => ((hX a).1 ha).1)
    (fun a b _ h => (hf.ty h).2)
  obtain ⟨g1, hg1, hg1'⟩ := hg.restr A.h (A' := X) (B' := A.D (r+1)) (fun a ha => ((hX a).1 ha).1)
    (fun a b _ h => (hg.ty h).2)
  obtain ⟨X', f2, hX', hf2, hf2'⟩ := hf1.inv A.h
  obtain ⟨k, hk, hk'⟩ := hf2.comp A.h hg1
  have hX1 : ∀ b, E b X' → E b (A.D (l+1)) ∧ ¬ E b (A.D l) := fun b hb => by
    obtain ⟨a, ha⟩ := (hX' b).1 hb
    exact ⟨(hf1.ty ha).2, hf' _ _ ((hf1' _ _).1 ha).2⟩
  have hk1 : ∀ a b, SRel E k a b → E b (A.D (r+1)) ∧ ¬ E b (A.D r) := fun a b h => by
    obtain ⟨c, _, h⟩ := (hk' a b).1 h
    exact ⟨(hg1.ty h).2, hg' _ _ ((hg1' _ _).1 h).2⟩
  obtain ⟨s, g1, s1, s2⟩ := A.swap (N := l+1) hf1 (fun a ha => A.d_up ((hX a).1 ha).1) (fun a ha => ha)
    (fun a b ha h => hf' _ _ ((hf1' _ _).1 h).2 ((hX a).1 ha).1)
  obtain ⟨t, g2, t1, t2⟩ := A.swap (N := l+1) hk (fun a ha => (hX1 a ha).1) (fun a ha => A.d_mono (by omega) ha)
    (fun a b ha h => (hX1 a ha).2 (A.d_mono hl (hk1 _ _ h).1))
  have fixr : ∀ v : A.U, E v.1 (A.D r) → t (s v) = v := fun v hv => by
    have hv' := A.d_mono (show r ≤ l by omega) hv
    rw [s2 v (fun h => ((hX _).1 h).2 hv) (fun a h => hf' _ _ ((hf1' _ _).1 h).2 hv')]
    exact t2 v (fun h => (hX1 _ h).2 hv') (fun a h => (hk1 _ _ h).2 hv)
  refine ⟨_, _, g1.comp g2, fixr, fun v hv => ?_⟩
  by_cases h : E v.1 (A.D r)
  · show E (t (s v)).1 _
    rw [fixr v h]; exact A.d_up h
  · have h1 := s1 v ((hX _).2 ⟨hv, h⟩)
    exact (hk1 _ _ (t1 (s v) ((hX' _).2 ⟨_, h1⟩))).1
/-- One value can be replaced by a value of low level. -/
theorem lower {φ : Fm} {σ : Nat → Nat} (hs : φ.StratN σ) {N r : Nat} (hN : φ.Lt N) (i : Nat)
    (v : Nat → A.U) (hv : ∀ n, n < N → n ≠ i → E (v n).1 (A.D r)) (x : A.U) :
    ∃ y : A.U, E y.1 (A.D (r+1+σ i)) ∧ (φ.sat A.EU (upd v i x) ↔ φ.sat A.EU (upd v i y)) := by
  obtain ⟨l, hx⟩ := x.2
  obtain ⟨π, π', hg, h1, h2⟩ := A.mover r (max (r+1) l) (Nat.le_max_left _ _)
  refine ⟨A.pit π (σ i) x, A.pit_low hg (by omega) h2 _ x (A.d_mono (Nat.le_max_right _ _) hx),
    (A.sat_pit hg φ σ hs _).trans (φ.sat_congr hN fun n hn => ?_)⟩
  by_cases e : n = i
  · subst e; simp only [upd, ite_true]
  · simp only [upd, e, ite_false]
    exact A.pit_fix hg h1 _ _ (hv n hn e)

/-! ### Removing `j` -/
theorem it_m (n : Nat) : Boffa.it j n A.m = A.m := by
  induction n with
  | zero => rfl
  | succ n ih => show j (Boffa.it j n A.m) = _; rw [ih, A.m_j]
abbrev mSt (n : Nat) (u y : M) : Prop := (∃ c, Sg E c u ∧ SRel E (Boffa.it j n A.ρ) c y) ∨
  (E A.m y ∧ E u y ∧ u ≠ A.m)
theorem mSt_it (n : Nat) (u y : M) : A.mSt n (Boffa.it j n u) (Boffa.it j n y) ↔ A.mS u y := by
  have h := A.h
  have e1 : ∀ x, E A.m (Boffa.it j n x) ↔ E A.m x := fun x => by
    have := Boffa.it_mem h n A.m x; rwa [A.it_m] at this
  have e2 : Boffa.it j n u ≠ A.m ↔ u ≠ A.m := by
    have := Boffa.it_eq h n u A.m; rw [A.it_m] at this; exact not_congr this
  refine or_congr ?_ (and_congr (e1 y) (and_congr (Boffa.it_mem h n _ _) e2))
  constructor
  · rintro ⟨c, h1, h2⟩
    obtain ⟨c, rfl⟩ := Boffa.it_surj h n c
    refine ⟨c, fun w => ?_, (Boffa.it_rel h n _ _ _).1 h2⟩
    rw [← Boffa.it_mem h n, h1, Boffa.it_eq h]
  · rintro ⟨c, h1, h2⟩
    refine ⟨_, fun w => ?_, (Boffa.it_rel h n _ _ _).2 h2⟩
    obtain ⟨w, rfl⟩ := Boffa.it_surj h n w
    rw [Boffa.it_mem h, Boffa.it_eq h]; exact h1 w
theorem def_mSt {n : Nat} {Γ i} {f g : Env M Γ → M} (hf : Tm Γ f i) (hg : Tm Γ g (i+1)) :
    Def E Γ (fun e => A.mSt n (f e) (g e)) := by
  haveI := A.h.ne
  have h1 := hf.vs (i := i+1)
  have h2 := h1.vs (i := i)
  have h3 := hg.vs (i := i+1)
  have h4 : Def E ((i+1) :: Γ) (fun e => Sg E e.1 (f e.2)) :=
    Def.all i (q := fun w (e : Env M ((i+1) :: Γ)) => E w e.1 ↔ w = f e.2) (by st)
  exact Def.or (Def.ex (i+1) (q := fun c e => Sg E c (f e) ∧ SRel E (Boffa.it j n A.ρ) c (g e))
    (Def.and h4 (by st))) (by st)
/-- Satisfaction of a stratified formula, for values from a fixed level, is a stratified condition
on membership alone. -/
theorem sat_def {N : Nat} (φ : Fm) : ∀ (σ : Nat → Nat), φ.StratN σ → φ.Lt N → ∀ r : Nat,
    ∃ P : (Nat → M) → Prop,
      (∀ (Γ : List Nat) (t : Nat → Env M Γ → M), (∀ n, Tm Γ (t n) (σ n)) → Def E Γ fun e => P fun n => t n e) ∧
      ∀ v : Nat → A.U, (∀ n, n < N → E (v n).1 (A.D r)) →
        (φ.sat A.EU v ↔ P fun n => Boffa.it j (σ n) (v n).1) := by
  haveI := A.h.ne
  induction φ with
  | mem i k =>
    intro σ hs _ _
    simp only [Fm.StratN] at hs
    refine ⟨fun w => A.mSt (σ i) (w i) (w k), fun Γ t ht => ?_, fun v _ => ?_⟩
    · have h2 := ht k; rw [hs] at h2
      exact A.def_mSt (ht i) h2
    · show A.mS _ _ ↔ _
      rw [← A.mSt_it (σ i), Boffa.it_j]
      show _ ↔ A.mSt _ _ (Boffa.it j (σ k) _)
      rw [hs]; exact Iff.rfl
  | eq i k =>
    intro σ hs _ _
    simp only [Fm.StratN] at hs
    refine ⟨fun w => w i = w k, fun Γ t ht => ?_, fun v _ => ?_⟩
    · have h2 := ht k; rw [← hs] at h2
      exact Def.eq _ (ht i) h2
    · simp only [Fm.sat, hs, Boffa.it_eq A.h]; exact ⟨fun e => congrArg _ e, fun e => Subtype.ext e⟩
  | fls => exact fun σ _ _ _ => ⟨fun _ => False, fun _ _ _ => Def.prop _, fun _ _ => Iff.rfl⟩
  | imp p q hp hq =>
    intro σ hs hN r
    obtain ⟨P, h1, h2⟩ := hp σ hs.1 hN.1 r
    obtain ⟨Q, h3, h4⟩ := hq σ hs.2 hN.2 r
    refine ⟨fun w => P w → Q w, fun Γ t ht => (h1 Γ t ht).imp (h3 Γ t ht), fun v hv => ?_⟩
    simp only [Fm.sat]; rw [h2 v hv, h4 v hv]
  | all i p hp =>
    intro σ ⟨k, hs⟩ hN r
    obtain ⟨P, h1, h2⟩ := hp (upd σ i k) hs hN.2 (r+1+k)
    have e2 : ∀ (v : Nat → A.U) (y : A.U), (fun n => Boffa.it j (upd σ i k n) (upd v i y n).1) =
        upd (fun n => Boffa.it j (σ n) (v n).1) i (Boffa.it j k y.1) := fun v y => by
      funext n; simp only [upd]; split <;> rfl
    have lev : ∀ (v : Nat → A.U) (y : A.U), (∀ n, n < N → E (v n).1 (A.D r)) → E y.1 (A.D (r+1+k)) →
        ∀ n, n < N → E (upd v i y n).1 (A.D (r+1+k)) := fun v y hv hy n hn => by
      simp only [upd]; split
      · exact hy
      · exact A.d_mono (by omega) (hv n hn)
    refine ⟨fun w => ∀ x, E x (Boffa.it j k (A.D (r+1+k))) → P (upd w i x), fun Γ t ht => ?_, fun v hv => ?_⟩
    · refine Def.all k (q := fun x e => E x (Boffa.it j k (A.D (r+1+k))) → P (upd (fun n => t n e) i x))
        (Def.imp (by st) ?_)
      have := h1 (k :: Γ) (fun n e => if n = i then e.1 else t n e.2) (fun n => by
        by_cases hn : n = i
        · simp only [hn, ite_true, upd]; exact Tm.v0
        · simp only [hn, ite_false, upd]; exact (ht n).vs)
      exact this
    · simp only [Fm.sat]
      constructor
      · intro h x hx
        obtain ⟨x, rfl⟩ := Boffa.it_surj A.h k x
        have hx := (Boffa.it_mem A.h k _ _).1 hx
        have := (h2 _ (lev v ⟨x, _, hx⟩ hv hx)).1 (h ⟨x, _, hx⟩)
        rw [e2] at this; exact this
      · intro h x
        obtain ⟨y, hy, hy'⟩ := A.lower hs hN.2 i v (fun n hn _ => hv n hn) x (r := r)
        have hy : E y.1 (A.D (r+1+k)) := by simpa [upd] using hy
        refine hy'.2 ((h2 _ (lev v y hv hy)).2 ?_)
        rw [e2]; exact h _ ((Boffa.it_mem A.h k _ _).2 hy)

theorem lv_all (v : Nat → A.U) : ∀ N : Nat, ∃ r, ∀ n, n < N → E (v n).1 (A.D r)
  | 0 => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N+1 => by
    obtain ⟨r, hr⟩ := lv_all v N
    obtain ⟨s, hs⟩ := (v N).2
    refine ⟨max r s, fun n hn => ?_⟩
    by_cases e : n = N
    · subst e; exact A.d_mono (Nat.le_max_right _ _) hs
    · exact A.d_mono (Nat.le_max_left _ _) (hr n (by omega))
/-- The extension of an object is a set. -/
theorem ext_set (a : A.U) : ∃ Y, ∀ u, E u Y ↔ A.Mem u a.1 := by
  haveI := A.h.ne
  obtain ⟨n, hn⟩ := a.2
  obtain ⟨Y, _, hY⟩ := cmp A.h 0 (p := fun u => A.mS u (j a.1)) (by st) (A.D n)
  exact ⟨Y, fun u => (hY u).trans ⟨fun h => h.2, fun h => ⟨A.mem_D hn h, h⟩⟩⟩

/-- Separation for stratified formulas. -/
theorem sepU (φ : Fm) (hφ : φ.Stratified) (v : Nat → A.U) (a : A.U) :
    ∃ b : A.U, A.St b.1 ∧ ∀ x, A.EU x b ↔ A.EU x a ∧ φ.sat A.EU (upd v 0 x) := by
  haveI := A.h.ne
  obtain ⟨σ, hs⟩ := hφ
  obtain ⟨c, hc⟩ := hs.toNat
  have hN := hc c (Int.le_refl _)
  generalize (fun n => (σ n + ↑c).toNat) = σ at hN
  obtain ⟨N, hL⟩ := φ.lt_ex
  obtain ⟨r1, hr1⟩ := a.2
  obtain ⟨r2, hr2⟩ := A.lv_all v N
  have hr := A.d_mono (Nat.le_max_left r1 r2) hr1
  obtain ⟨P, h1, h2⟩ := A.sat_def φ σ hN hL (max r1 r2)
  obtain ⟨X, hX⟩ := A.ext_set a
  have hd := h1 [σ 0] (fun n e => if n = 0 then e.1 else Boffa.it j (σ n) (v n).1) (fun n => by
    by_cases hn : n = 0
    · simp only [hn, ite_true]; exact Tm.v0
    · simp only [hn, ite_false]; exact Tm.cst _ _)
  obtain ⟨Y, _, hY⟩ := cmp A.h (σ 0) (p := fun x => P fun n => if n = 0 then x else Boffa.it j (σ n) (v n).1)
    hd (Boffa.it j (σ 0) X)
  obtain ⟨Y, rfl⟩ := Boffa.it_surj A.h (σ 0) Y
  have hY' : ∀ x : A.U, E x.1 (A.D (max r1 r2)) → (E x.1 Y ↔ A.EU x a ∧ φ.sat A.EU (upd v 0 x)) := fun x hx => by
    rw [← Boffa.it_mem A.h (σ 0), hY, Boffa.it_mem A.h, hX, h2 (upd v 0 x) fun n hn => ?_]
    · have : (fun n => Boffa.it j (σ n) (upd v 0 x n).1) =
          fun n => if n = 0 then Boffa.it j (σ 0) x.1 else Boffa.it j (σ n) (v n).1 := by
        funext n; simp only [upd]; split
        · rename_i h; rw [h]
        · rfl
      rw [this]; exact Iff.rfl
    · simp only [upd]; split
      · exact hx
      · exact A.d_mono (Nat.le_max_right _ _) (hr2 n hn)
  have hYr : ∀ u, E u Y → E u (A.D (max r1 r2)) := fun u hu => by
    have := ((hY _).1 ((Boffa.it_mem A.h (σ 0) _ _).2 hu)).1
    exact A.mem_D hr ((hX u).1 ((Boffa.it_mem A.h _ _ _).1 this))
  obtain ⟨b, h3, h4, h5⟩ := A.code hYr
  refine ⟨⟨b, _, h3⟩, h4, fun x => (h5 x.1).trans ⟨fun h => (hY' x (hYr _ h)).1 h, fun h =>
    (hY' x (A.mem_D hr h.1)).2 h⟩⟩

/-- Replacement for stratified formulas. -/
theorem repU (φ : Fm) (hφ : φ.Stratified) (v : Nat → A.U) (a : A.U)
    (hf : ∀ x, A.EU x a → ∀ y y', φ.sat A.EU (upd (upd v 0 x) 1 y) → φ.sat A.EU (upd (upd v 0 x) 1 y') →
      y = y') :
    ∃ b : A.U, A.St b.1 ∧ ∀ y, A.EU y b ↔ ∃ x, A.EU x a ∧ φ.sat A.EU (upd (upd v 0 x) 1 y) := by
  haveI := A.h.ne
  obtain ⟨σ, hs⟩ := hφ
  obtain ⟨c, hc⟩ := hs.toNat
  have hN := hc c (Int.le_refl _)
  generalize (fun n => (σ n + ↑c).toNat) = σ at hN
  obtain ⟨N, hL⟩ := φ.lt_ex
  obtain ⟨r1, hr1⟩ := a.2
  obtain ⟨r2, hr2⟩ := A.lv_all v N
  have hr := A.d_mono (Nat.le_max_left r1 r2) hr1
  let s := max r1 r2 + 1 + σ 1
  obtain ⟨P, h1, h2⟩ := A.sat_def φ σ hN hL s
  obtain ⟨X, hX⟩ := A.ext_set a
  let w : M → M → Nat → M := fun x y n => if n = 1 then y else if n = 0 then x else Boffa.it j (σ n) (v n).1
  have hd := h1 [σ 0, σ 1] (fun n e => w e.1 e.2.1 n) (fun n => by
    by_cases hn : n = 1
    · simp only [w, hn, ite_true]; exact v1
    · by_cases hn' : n = 0
      · simp only [w, hn']; exact v0
      · simp only [w, hn, hn', ite_false]; exact Tm.cst _ _)
  obtain ⟨Y, _, hY⟩ := cmp A.h (σ 1) (p := fun y => ∃ x, E x (Boffa.it j (σ 0) X) ∧ P (w x y))
    (Def.ex (σ 0) (q := fun x (e : Env M [σ 1]) => E x (Boffa.it j (σ 0) X) ∧ P (w x e.1))
      (Def.and (by st) hd)) (Boffa.it j (σ 1) (A.D s))
  obtain ⟨Y, rfl⟩ := Boffa.it_surj A.h (σ 1) Y
  have hsat : ∀ x y : A.U, A.EU x a → E y.1 (A.D s) → (φ.sat A.EU (upd (upd v 0 x) 1 y) ↔
      P (w (Boffa.it j (σ 0) x.1) (Boffa.it j (σ 1) y.1))) := fun x y hx hy => by
    rw [h2 (upd (upd v 0 x) 1 y) fun n hn => ?_]
    · have : (fun n => Boffa.it j (σ n) (upd (upd v 0 x) 1 y n).1) =
          w (Boffa.it j (σ 0) x.1) (Boffa.it j (σ 1) y.1) := by
        funext n; simp only [upd, w]; split
        · rename_i h; rw [h]
        · split
          · rename_i h; rw [h]
          · rfl
      rw [this]
    · simp only [upd]; split
      · exact hy
      · split
        · exact A.d_mono (by omega) (A.mem_D hr hx)
        · exact A.d_mono (by omega) (hr2 n hn)
  have hY' : ∀ y : A.U, E y.1 (A.D s) → (E y.1 Y ↔ ∃ x, A.EU x a ∧ φ.sat A.EU (upd (upd v 0 x) 1 y)) := by
    intro y hy
    rw [← Boffa.it_mem A.h (σ 1), hY, Boffa.it_mem A.h]
    constructor
    · rintro ⟨_, x, hx, h⟩
      obtain ⟨x, rfl⟩ := Boffa.it_surj A.h (σ 0) x
      have hx := (hX x).1 ((Boffa.it_mem A.h _ _ _).1 hx)
      exact ⟨a.dn hx, hx, (hsat (a.dn hx) y hx hy).2 h⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨hy, _, (Boffa.it_mem A.h _ _ _).2 ((hX _).2 hx), (hsat x y hx hy).1 h⟩
  have hYr : ∀ u, E u Y → E u (A.D s) := fun u hu =>
    (Boffa.it_mem A.h _ _ _).1 ((hY _).1 ((Boffa.it_mem A.h (σ 1) _ _).2 hu)).1
  obtain ⟨b, h3, h4, h5⟩ := A.code hYr
  refine ⟨⟨b, _, h3⟩, h4, fun y => (h5 y.1).trans ⟨fun h => (hY' y (hYr _ h)).1 h, fun h => ?_⟩⟩
  refine (hY' y ?_).2 h
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨y', hy', he⟩ := A.lower hN hL 1 (upd v 0 x) (r := max r1 r2) (fun n hn _ => by
    simp only [upd]; split
    · exact A.mem_D hr hx
    · exact A.d_mono (Nat.le_max_right _ _) (hr2 n hn)) y
  rw [hf x hx y y' h (he.1 h)]; exact hy'
end Bas
end IZ.Dir
