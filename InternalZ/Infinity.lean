/-
`NF` proves that the universe is infinite.

Suppose `V` is finite and let `v = |V|`.  Let `λ` be the integer logarithm to base two.
Since `V = pow V`, `λ v = |usc V| = T v`.  There is a set `Q` of numbers such that
`k ∈ Q ↔ λ k ∉ Q` for `k ≠ 0`, and it is unique, hence invariant under `T`.
So `v ∈ Q ↔ T v ∉ Q ↔ v ∉ Q`.
-/
import InternalZ.Cardinals
namespace IZ
universe u
variable {K : Type u} [M : NFM K]

/-- `k` is the integer part of `k' / 2`, and `k ≠ 0`. -/
def Hf (k k' : K) : Prop := k ε NN ∧ k' ε NN ∧ (∃ c, c ε k') ∧ k ≠ zero ∧
  (Dbl k k' ∨ ∃ m, m ε NN ∧ k' = suc m ∧ Dbl k m)
theorem Def.hfF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+2)) (h' : Fn Γ g (i+2)) :
    D Γ (fun e => Hf (f e) (g e)) := by unfold Hf; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.hfF)

/-- `l` is the integer logarithm of `k` to base two. -/
def Lg (k l : K) : Prop := ∀ R, kp (suc zero) zero ε R →
  (∀ k l k', kp k l ε R → Hf k k' → kp k' (suc l) ε R) → kp k l ε R
theorem Def.lgF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+2)) (h' : Fn Γ g (i+2)) :
    D Γ (fun e => Lg (f e) (g e)) := by unfold Lg; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.lgF)

theorem lg_one : Lg (suc zero : K) zero := fun _ h _ => h
theorem lg_step {k l k' : K} (h : Lg k l) (h' : Hf k k') : Lg k' (suc l) :=
  fun R h0 hs => hs k l k' (h R h0 hs) h'

theorem lg_ind (i : Nat) {p : K → K → Prop}
    (hp : D [i+2, i+2, i+4] (fun e => p e.2.1 e.1))
    (h0 : p (suc zero) zero) (hs : ∀ k l k', Lg k l → p k l → Hf k k' → p k' (suc l))
    {k l : K} (h : Lg k l) : p k l := by
  have hd : D [i+4] (fun e => ∃ k l, e.1 = kp k l ∧ Lg k l ∧ p k l) :=
    Def.ex (i+2) (Def.ex (i+2) (Def.and (by strat) (Def.and (by strat) hp)))
  have hA : ∀ x, x ε mk (fun x => ∃ k l, x = kp k l ∧ Lg k l ∧ p k l) ↔ _ := mem_mk _ hd
  have := h _ ((hA _).2 ⟨_, _, rfl, lg_one, h0⟩) (fun k l k' h1 h2 => by
    obtain ⟨k1, l1, e, h3, h4⟩ := (hA _).1 h1
    obtain ⟨rfl, rfl⟩ := kp_inj e
    exact (hA _).2 ⟨_, _, rfl, lg_step h3 h2, hs _ _ _ h3 h4 h2⟩)
  obtain ⟨k1, l1, e, h3, h4⟩ := (hA _).1 this
  obtain ⟨rfl, rfl⟩ := kp_inj e
  exact h4

theorem lg_cases {k l : K} (h : Lg k l) :
    (k = suc zero ∧ l = zero) ∨ ∃ k0 l0, Lg k0 l0 ∧ Hf k0 k ∧ l = suc l0 :=
  lg_ind 0 (p := fun k l => (k = suc zero ∧ l = zero) ∨ ∃ k0 l0, Lg k0 l0 ∧ Hf k0 k ∧ l = suc l0)
    (by strat) (.inl ⟨rfl, rfl⟩) (fun k l k' h _ h' => .inr ⟨k, l, h, h', rfl⟩) h

theorem one_nn : (suc zero : K) ε NN := nn_suc nn_zero
theorem one_ne : ∃ c : K, c ε suc zero :=
  ⟨ins emp emp, ins_mem_suc (mem_zero.2 rfl) not_mem_emp⟩

theorem lg_nn {k l : K} (h : Lg k l) : k ε NN ∧ l ε NN :=
  lg_ind 0 (p := fun k l => k ε NN ∧ l ε NN) (by strat) ⟨one_nn, nn_zero⟩
    (fun k l k' _ h h' => ⟨h'.2.1, nn_suc h.2⟩) h

theorem hf_one {k : K} (h : Hf k (suc zero)) : False := by
  obtain ⟨hk, _, _, hz, h⟩ := h
  rcases nn_cases hk with rfl | ⟨j, hj, rfl⟩
  · exact hz rfl
  · rcases h with h | ⟨m, hm, e, h⟩
    · obtain ⟨m, hm, _, e⟩ := dbl_suc hj one_nn h
      exact suc_ne_zero (suc_inj' nn_zero (nn_suc hm) one_ne e).symm
    · have := suc_inj' nn_zero hm one_ne e
      subst this
      obtain ⟨m, hm, _, e⟩ := dbl_suc hj nn_zero h
      exact suc_ne_zero e.symm

theorem hf_inj {k j m : K} (h1 : Hf k m) (h2 : Hf j m) : k = j := by
  obtain ⟨hk, hm, hc, _, h1⟩ := h1
  obtain ⟨hj, _, _, _, h2⟩ := h2
  rcases h1 with h1 | ⟨a, ha, e, h1⟩ <;> rcases h2 with h2 | ⟨b, hb, e', h2⟩
  · exact dbl_inj hk j m hj hm h1 h2
  · subst e'; exact (dbl_parity hk j b hj hb h1 h2).elim
  · subst e; exact (dbl_parity hj k a hk ha h2 h1).elim
  · subst e; have := suc_inj' ha hb hc e'; subst this
    exact dbl_inj hk j a hj ha h1 h2

theorem lg_fun {k l : K} (h : Lg k l) : ∀ l', Lg k l' → l = l' := by
  refine lg_ind 0 (p := fun k l => ∀ l', Lg k l' → l = l') (by strat) ?_ ?_ h
  · intro l' h
    rcases lg_cases h with ⟨_, h⟩ | ⟨_, _, _, h, _⟩
    · exact h.symm
    · exact (hf_one h).elim
  · intro k l k' _ ih hf l' h
    rcases lg_cases h with ⟨h, _⟩ | ⟨k0, l0, h1, h2, h3⟩
    · subst h; exact (hf_one hf).elim
    · have := hf_inj hf h2; subst this
      rw [h3, ih _ h1]

/-- Halving decreases. -/
theorem hf_lt {k m : K} (h : Hf k m) : Le (suc k) m := by
  obtain ⟨hk, hm, hc, hz, h⟩ := h
  have key : ∀ m : K, m ε NN → Dbl k m → Le (suc k) m := by
    rintro m hm ⟨a, b, ha, hb, hd, hu⟩
    have : ∃ x, x ε b := by
      refine Classical.byContradiction fun h => hz (uniq hk zero b nn_zero hb (mem_zero.2 ?_))
      exact ext' fun t => ⟨fun ht => absurd ⟨t, ht⟩ h, fun ht => absurd ht not_mem_emp⟩
    obtain ⟨x, hx⟩ := this
    exact ⟨ins a x, _, ins_mem_suc ha (fun h => hd x h hx), hu, fun t ht => by grind⟩
  rcases h with h | ⟨j, hj, rfl, h⟩
  · exact key m hm h
  · exact le_suc (nn_suc hk) hj hc (key j hj h)

theorem suc_le_suc {n m : K} (hm : m ε NN) (hs : ∃ c, c ε suc m) (hn : n ε NN) (h : Le n m) :
    Le (suc n) (suc m) := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨d, x, hd, hx, rfl⟩ := mem_suc.1 hc
  obtain ⟨a, b, ha, hb, hsb⟩ := h
  obtain ⟨a', h1, h2⟩ := tr hm b d a n hb hd hn ha hsb
  exact ⟨ins a' x, _, ins_mem_suc h1 (fun h => hx (h2 _ h)), hc, fun t ht => by
    have := h2 t; grind⟩

/-- The logarithm decreases. -/
theorem lg_lt {k l : K} (h : Lg k l) : Le (suc l) k := by
  have : Le (suc l) k ∧ k ε NN ∧ l ε NN := by
    refine lg_ind 0 (p := fun k l => Le (suc l) k ∧ k ε NN ∧ l ε NN) (by strat) ?_ ?_ h
    · exact ⟨le_refl one_ne.choose_spec, one_nn, nn_zero⟩
    · intro k l k' _ ⟨h, hk, hl⟩ hf
      refine ⟨?_, hf.2.1, nn_suc hl⟩
      have h1 := hf_lt hf
      have h2 : ∃ c, c ε suc k := by obtain ⟨a, _, ha, _⟩ := h1; exact ⟨a, ha⟩
      exact le_trans (nn_suc (nn_suc hl)) (nn_suc hk) (suc_le_suc hk h2 (nn_suc hl) h) h1
  exact this.1

theorem lg_total {k : K} (hk : k ε NN) (hc : ∃ c, c ε k) : k ≠ zero → ∃ l, Lg k l := by
  refine sind 0 (p := fun k => k ≠ zero → ∃ l, Lg k l) (by strat) ?_ hk hc
  intro k hk hc ih hz
  obtain ⟨h, hh, hd⟩ := dbl_total hk hc
  by_cases h0 : h = zero
  · subst h0
    rcases hd with hd | ⟨m, hm, rfl, hd⟩
    · exact absurd (dbl_zero hk hd) hz
    · rw [dbl_zero hm hd]; exact ⟨_, lg_one⟩
  · have hf : Hf h k := ⟨hh, hk, hc, h0, hd⟩
    obtain ⟨l, hl⟩ := ih h hh (hf_lt hf) h0
    exact ⟨_, lg_step hl hf⟩

theorem hf_T {k m : K} (h : Hf k m) : Hf (T k) (T m) := by
  obtain ⟨hk, hm, ⟨c, hc⟩, hz, h⟩ := h
  have hck : ∃ a, a ε k := by
    rcases h with ⟨a, _, ha, _⟩ | ⟨_, _, _, a, _, ha, _⟩ <;> exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hck
  obtain ⟨h1, h2⟩ := T_spec hm hc
  refine ⟨(T_spec hk ha).1, h1, ⟨_, h2⟩, T_ne_zero hk ha hz, ?_⟩
  rcases h with h | ⟨j, hj, rfl, h⟩
  · exact .inl (dbl_T hk hm h)
  · refine .inr ⟨T j, ?_, T_suc hj hc, dbl_T hk hj h⟩
    obtain ⟨d, hd⟩ := ne_of_suc ⟨c, hc⟩
    exact (T_spec hj hd).1
theorem lg_T {k l : K} (h : Lg k l) : Lg (T k) (T l) := by
  refine lg_ind 0 (p := fun k l => Lg (T k) (T l)) (by strat) ?_ ?_ h
  · rw [T_suc nn_zero one_ne.choose_spec, T_zero]; exact lg_one
  · intro k l k' h ih hf
    obtain ⟨a, _, ha, _⟩ := lg_lt h
    rw [T_suc (lg_nn h).2 ha]
    exact lg_step ih (hf_T hf)

/-! ### The alternating set -/
def Good (Q n : K) : Prop := zero ε Q ∧ ∀ k l, Lg k l → Le k n → (k ε Q ↔ ¬ l ε Q)
theorem Def.goodF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+3)) (h' : Fn Γ g (i+2)) :
    D Γ (fun e => Good (f e) (g e)) := by unfold Good; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.goodF)

theorem lg_ne_zero {k l : K} (h : Lg k l) : k ≠ zero := fun e => by
  have := lg_lt h; rw [e] at this
  exact suc_ne_zero (le_zero (nn_suc (lg_nn h).2) this)

theorem good_ex {n : K} (hn : n ε NN) : (∃ c, c ε n) → ∃ Q, Good Q n := by
  refine ind 2 (p := fun n => (∃ c, c ε n) → ∃ Q, Good Q n) (by strat) ?_ ?_ hn
  · intro _
    refine ⟨sing zero, mem_sing.2 rfl, fun k l h hle => ?_⟩
    exact absurd (le_zero (lg_nn h).1 hle) (lg_ne_zero h)
  · intro n hn ih hc
    obtain ⟨Q, h0, hQ⟩ := ih (ne_of_suc hc)
    obtain ⟨l0, hl0⟩ := lg_total (nn_suc hn) hc suc_ne_zero
    have ne : ∀ k l : K, Lg k l → Le k (suc n) → l ≠ suc n := by
      rintro k l h hle rfl
      exact not_suc_le (nn_suc hn) (le_trans (nn_suc (nn_suc hn)) (lg_nn h).1 (lg_lt h) hle)
    have main : ∀ Q' : K, (∀ x, x ≠ suc n → (x ε Q' ↔ x ε Q)) → (suc n ε Q' ↔ ¬ l0 ε Q) →
        Good Q' (suc n) := by
      intro Q' h1 h2
      refine ⟨(h1 _ (fun h => suc_ne_zero h.symm)).2 h0, fun k l h hle => ?_⟩
      rw [h1 l (ne k l h hle)]
      by_cases hk : k = suc n
      · subst hk; rw [h2, lg_fun h _ hl0]
      · rw [h1 k hk]
        exact hQ k l h ((le_suc_cases (lg_nn h).1 hn hle).resolve_right hk)
    by_cases h : l0 ε Q
    · exact ⟨del Q (suc n), main _ (fun x hx => by grind) (by grind)⟩
    · exact ⟨ins Q (suc n), main _ (fun x hx => by grind) (by grind)⟩

theorem good_uniq {Q Q' n : K} (hn : n ε NN) (h : Good Q n) (h' : Good Q' n) {k : K}
    (hk : k ε NN) (hc : ∃ c, c ε k) : Le k n → (k ε Q ↔ k ε Q') := by
  refine sind 0 (p := fun k => Le k n → (k ε Q ↔ k ε Q')) (by strat) ?_ hk hc
  intro k hk hc ih hle
  by_cases hz : k = zero
  · subst hz; exact ⟨fun _ => h'.1, fun _ => h.1⟩
  · obtain ⟨l, hl⟩ := lg_total hk hc hz
    have h1 := lg_lt hl
    have hl' := (lg_nn hl).2
    have hle' : Le l n := by
      obtain ⟨a, b, ha, hb, hs⟩ := h1
      obtain ⟨a, x, ha', _, rfl⟩ := mem_suc.1 ha
      exact le_trans hl' hk ⟨a, b, ha', hb, fun t ht => hs t (by grind)⟩ hle
    rw [h.2 k l hl hle, h'.2 k l hl hle, ih l hl' h1 hle']

/-! ### Power sets -/
/-- `{y ∪ {x} : y ∈ F}`. -/
noncomputable def img (F x : K) : K := mk fun z => ∃ y, y ε F ∧ z = ins y x
theorem mem_img {F x z : K} : z ε img F x ↔ ∃ y, y ε F ∧ z = ins y x := mem_mk 1 (by strat) z
theorem Fn.img {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+2)) (h' : Fn Γ g i) :
    Fn Γ (fun e => img (f e) (g e)) (i+2) := by unfold IZ.img; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.img)

theorem img_card {F x : K} (h : Fin F) :
    (∀ y, y ε F → ¬ x ε y) → ∀ n, n ε NN → F ε n → img F x ε n := by
  refine fin_ind 1 (p := fun F => (∀ y, y ε F → ¬ x ε y) → ∀ n, n ε NN → F ε n → img F x ε n)
    (by strat) ?_ ?_ h
  · intro _ n hn he
    have : img emp x = emp := ext' fun t => by simp [mem_img]
    rw [this]; exact he
  · intro F y _ ih hy hx n hn hF
    obtain ⟨m, hm, rfl, h1⟩ := del_mem hn hF (x := y) (by grind)
    have e1 : del (ins F y) y = F := ext' fun t => by grind
    rw [e1] at h1
    have h2 := ih (fun y hy => hx y (by grind)) m hm h1
    have e2 : img (ins F y) x = ins (img F x) (ins y x) := ext' fun t => by
      simp only [mem_img, mem_ins]; grind
    rw [e2]
    refine ins_mem_suc h2 fun h => ?_
    obtain ⟨z, hz, e⟩ := mem_img.1 h
    have a1 := hx y (by grind)
    have a2 := hx z (by grind)
    have : y = z := ext' fun t => by
      have : t ε ins y x ↔ t ε ins z x := by rw [e]
      grind
    exact hy (this ▸ hz)

theorem pow_ins {a x : K} (hx : ¬ x ε a) : pow (ins a x) = uni (pow a) (img (pow a) x) := by
  refine ext' fun t => ?_
  simp only [mem_pow, mem_uni, mem_img, Sub]
  constructor
  · intro h
    by_cases ht : x ε t
    · refine .inr ⟨del t x, fun y hy => by have := h y; grind, ext' fun y => by grind⟩
    · refine .inl fun y hy => by have := h y; grind
  · rintro (h | ⟨y, h, rfl⟩)
    · intro y hy; have := h y; grind
    · intro z hz; have := h z; grind

/-- `log |pow a| = |usc a|`. -/
theorem lg_pow (hV : Fin (univ : K)) {a : K} (ha : Fin a) :
    ∀ k l, k ε NN → l ε NN → pow a ε k → usc a ε l → Lg k l := by
  have hfin : ∀ b : K, Fin b := fun b => fin_sub hV b (fun _ _ => mem_univ _)
  refine fin_ind 0 (p := fun a => ∀ k l, k ε NN → l ε NN → pow a ε k → usc a ε l → Lg k l)
    (by strat) ?_ ?_ ha
  · intro k l hk hl h1 h2
    rw [usc_emp] at h2
    have e1 : pow (emp : K) = ins emp emp := ext' fun t => by
      simp only [mem_pow, mem_ins, Sub]
      constructor
      · intro h; exact .inr (ext' fun y => ⟨h y, fun h => absurd h not_mem_emp⟩)
      · rintro (h | rfl)
        · exact absurd h not_mem_emp
        · exact fun _ h => h
    rw [e1] at h1
    have := uniq hk _ _ one_nn h1 (ins_mem_suc (mem_zero.2 rfl) not_mem_emp)
    have := uniq hl _ _ nn_zero h2 (mem_zero.2 rfl)
    subst_vars; exact lg_one
  · intro a x _ ih hx k l hk hl h1 h2
    obtain ⟨k0, hk0, hp⟩ := hfin (pow a)
    obtain ⟨l0, hl0, hu⟩ := hfin (usc a)
    have h3 := ih k0 l0 hk0 hl0 hp hu
    rw [usc_ins] at h2
    have := uniq hl _ _ (nn_suc hl0) h2 (ins_mem_suc hu (fun h => hx (sing_mem_usc.1 h)))
    subst this
    refine lg_step h3 ⟨hk0, hk, ⟨_, h1⟩, lg_ne_zero h3, .inl ?_⟩
    have hp' : ∀ y, y ε pow a → ¬ x ε y := fun y hy h => hx (mem_pow.1 hy x h)
    refine ⟨pow a, img (pow a) x, hp, img_card (hfin _) hp' k0 hk0 hp, ?_, ?_⟩
    · intro y hy hy'
      obtain ⟨z, _, rfl⟩ := mem_img.1 hy'
      exact hp' _ hy (by grind)
    · rw [← pow_ins hx]; exact h1

/-- **Infinity.**  The universe is not finite. -/
theorem infinity : ¬ Fin (univ : K) := by
  intro hV
  have hfin : ∀ b : K, Fin b := fun b => fin_sub hV b (fun _ _ => mem_univ _)
  obtain ⟨v, hv, huv⟩ := id hV
  have hp : pow (univ : K) = univ := ext' fun t => by simp [Sub]
  obtain ⟨hT, hT'⟩ := T_spec hv huv
  have hl : Lg v (T v) := lg_pow hV hV v (T v) hv hT (by rw [hp]; exact huv) hT'
  have top : ∀ k : K, (∃ c, c ε k) → Le k v := fun k ⟨c, hc⟩ =>
    ⟨c, univ, hc, huv, fun _ _ => mem_univ _⟩
  obtain ⟨Q, hQ⟩ := good_ex hv ⟨_, huv⟩
  let Q' : K := mk fun k => T k ε Q
  have hQ' : ∀ k, k ε Q' ↔ T k ε Q := mem_mk 2 (by strat)
  have good' : Good Q' v := by
    refine ⟨(hQ' _).2 (by rw [T_zero]; exact hQ.1), fun k l h hle => ?_⟩
    rw [hQ', hQ']
    obtain ⟨a, _, ha, _⟩ := hle
    exact hQ.2 _ _ (lg_T h) (top _ ⟨_, (T_spec (lg_nn h).1 ha).2⟩)
  have h1 := good_uniq hv hQ good' hv ⟨_, huv⟩ (le_refl huv)
  have h2 := hQ.2 v (T v) hl (le_refl huv)
  rw [hQ'] at h1
  by_cases h : v ε Q
  · exact h2.1 h (h1.1 h)
  · exact h (h2.2 fun h' => h (h1.2 h'))

theorem fresh {a : K} (h : Fin a) : ∃ x, ¬ x ε a :=
  Classical.byContradiction fun hh => infinity (by
    have : a = univ := ext' fun t =>
      ⟨fun _ => mem_univ _, fun _ => Classical.byContradiction fun h' => hh ⟨t, h'⟩⟩
    exact this ▸ h)

/-- Every natural number is inhabited. -/
theorem nn_ne {n : K} (h : n ε NN) : ∃ c, c ε n := by
  refine ind 2 (p := fun n => ∃ c, c ε n) (by strat) ⟨emp, mem_zero.2 rfl⟩ ?_ h
  rintro n hn ⟨c, hc⟩
  obtain ⟨x, hx⟩ := fresh ⟨n, hn, hc⟩
  exact ⟨_, ins_mem_suc hc hx⟩
end IZ
