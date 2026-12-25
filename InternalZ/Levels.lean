/-
The objects of finite rank over the hierarchy form an elementary substructure of the structure
of `Small.lean`, for stratified formulas.
-/
import InternalZ.Small
import InternalZ.Theories
namespace IZ.Sm
universe u
variable {K : Type u} [M : NFM K]

/-- Objects of rank at most `n` over the base objects. -/
def Lv : Nat → K → Prop
  | 0, v => inD v
  | n+1, v => Obj v ∧ ∀ u, mS u v → Lv n u
theorem lv_up : ∀ {n : Nat} {v : K}, Lv n v → Lv (n+1) v
  | 0, _, h => ⟨.inl h, fun _ hu => mS_D h hu⟩
  | _+1, _, h => ⟨h.1, fun u hu => lv_up (h.2 u hu)⟩
theorem lv_mono {n m : Nat} (h : n ≤ m) {v : K} (hv : Lv n v) : Lv m v := by
  induction h with
  | refl => exact hv
  | step _ ih => exact lv_up ih
theorem lv_D {n : Nat} {v : K} (h : inD v) : Lv n v := lv_mono (n := 0) (Nat.zero_le _) h
theorem lv_obj : ∀ {n : Nat} {v : K}, Lv n v → Obj v
  | 0, _, h => .inl h
  | _+1, _, h => h.1
theorem lv_mem : ∀ {n : Nat} {u v : K}, Lv n v → mS u v → Lv n u
  | 0, _, _, h, hu => mS_D h hu
  | _+1, _, _, h, hu => lv_up (h.2 _ hu)
theorem lv_bd : ∀ n : Nat, ∃ m : K, m ε NN ∧ ∀ v, Lv n v → Lb v m
  | 0 => ⟨zero, nn_zero, fun _ h => .inl h⟩
  | n+1 => by
    obtain ⟨m, hm, h⟩ := lv_bd n
    exact ⟨T m, T_nn hm, fun v hv => lb_of hv.1 (fun u hu => h u (hv.2 u hu)) hm⟩
theorem lv_set : ∀ n : Nat, ∃ S : K, ∀ v, v ε S ↔ Lv n v
  | 0 => ⟨mk fun v => inD v, mem_mk 4 (by strat)⟩
  | n+1 => by
    obtain ⟨S, hS⟩ := lv_set n
    refine ⟨mk fun v => Obj v ∧ ∀ u, mS u v → u ε S, fun v => (mem_mk 5 (by strat) v).trans ?_⟩
    simp only [hS]; rfl

/-- The code of a set of objects. -/
noncomputable def cd (Y : K) : K :=
  open Classical in if h : ∃ v, Obj v ∧ St v ∧ ∀ u, mS u v ↔ u ε Y then h.choose else emp
theorem cd_spec {Y m : K} (hm : m ε NN) (h : ∀ u, u ε Y → Lb u m) :
    Obj (cd Y) ∧ St (cd Y) ∧ ∀ u, mS u (cd Y) ↔ u ε Y := by
  have hh := code hm h
  unfold cd; rw [dite_eq_left hh]; exact hh.choose_spec
theorem cd_lv {n : Nat} {Y : K} (h : ∀ u, u ε Y → Lv n u) :
    Lv (n+1) (cd Y) ∧ St (cd Y) ∧ ∀ u, mS u (cd Y) ↔ u ε Y := by
  obtain ⟨m, hm, hb⟩ := lv_bd (K := K) n
  have := cd_spec hm fun u hu => hb u (h u hu)
  exact ⟨⟨this.1, fun u hu => h u ((this.2.2 u).1 hu)⟩, this.2⟩
theorem Def.stF {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+5)) : D Γ (fun e => St (f e)) := by
  unfold St; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.stF)
theorem Fn.cd {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+5)) : Fn Γ (fun e => cd (f e)) (i+5) := by
  have h1 : D ((i+5) :: Γ) (fun e => (Obj e.1 ∧ St e.1 ∧ ∀ u, mS u e.1 ↔ u ε f e.2) ∨
    ((¬ ∃ v, Obj v ∧ St v ∧ ∀ u, mS u v ↔ u ε f e.2) ∧ e.1 = emp)) := by strat
  refine h1.congr fun e => ?_
  show _ ↔ e.1 = Sm.cd (f e.2)
  by_cases hh : ∃ v, Obj v ∧ St v ∧ ∀ u, mS u v ↔ u ε f e.2
  · have hs := hh.choose_spec
    have e1 : Sm.cd (f e.2) = hh.choose := by unfold Sm.cd; rw [dite_eq_left hh]
    rw [e1]; constructor
    · rintro (h | h)
      · exact st_ext h.1 hs.1 h.2.1 hs.2.1 fun u => (h.2.2 u).trans (hs.2.2 u).symm
      · exact absurd hh h.1
    · intro h; rw [h]; exact .inl hs
  · have e1 : Sm.cd (f e.2) = emp := by unfold Sm.cd; rw [dite_eq_right hh]
    rw [e1]; constructor
    · rintro (h | h)
      · exact absurd ⟨_, h⟩ hh
      · exact h.2
    · exact fun h => .inr ⟨hh, h⟩
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.cd)

/-! ### Type-level bijections and their lifts -/
def TL (c : Nat) (π : K → K) : Prop :=
  ∀ (i : Nat) (Γ : List Nat) (f : Env K Γ → K), Fn Γ f (i+c+4) → Fn Γ (fun e => π (f e)) (i+c+4)
theorem TL.mono {c : Nat} {π : K → K} (h : TL c π) (d : Nat) : TL (c+d) π := fun i Γ f hf => by
  have e : i + (c+d) + 4 = (i+d) + c + 4 := by omega
  rw [e] at hf ⊢; exact h _ _ _ hf

structure Gd (π π' : K → K) : Prop where
  inv : ∀ v, Obj v → π' (π v) = v
  inv' : ∀ v, Obj v → π (π' v) = v
  obj : ∀ v, Obj v → Obj (π v)
  obj' : ∀ v, Obj v → Obj (π' v)
  bd : ∀ m, m ε NN → ∃ k, k ε NN ∧ ∀ v, Lb v m → Lb (π v) k
  bd' : ∀ m, m ε NN → ∃ k, k ε NN ∧ ∀ v, Lb v m → Lb (π' v) k
  tl : ∃ c, TL c π
  tl' : ∃ c, TL c π'
theorem Gd.symm {π π' : K → K} (h : Gd π π') : Gd π' π :=
  ⟨h.inv', h.inv, h.obj', h.obj, h.bd', h.bd, h.tl', h.tl⟩
theorem Gd.comp {π π' ρ ρ' : K → K} (h : Gd π π') (h' : Gd ρ ρ') :
    Gd (fun v => ρ (π v)) (fun v => π' (ρ' v)) := by
  have bd : ∀ {π π' ρ ρ' : K → K}, Gd π π' → Gd ρ ρ' →
      ∀ m, m ε NN → ∃ k, k ε NN ∧ ∀ v, Lb v m → Lb (ρ (π v)) k := fun h h' m hm => by
    obtain ⟨k, hk, h1⟩ := h.bd m hm
    obtain ⟨l, hl, h2⟩ := h'.bd k hk
    exact ⟨l, hl, fun v hv => h2 _ (h1 v hv)⟩
  have tl : ∀ {π π' ρ ρ' : K → K}, Gd π π' → Gd ρ ρ' → ∃ c, TL c (fun v => ρ (π v)) := fun h h' => by
    obtain ⟨c, hc⟩ := h.tl
    obtain ⟨d, hd⟩ := h'.tl
    refine ⟨c+d, fun i Γ f hf => ?_⟩
    have := Nat.add_comm d c ▸ hd.mono c
    exact this _ _ _ (hc.mono d _ _ _ hf)
  exact ⟨fun v hv => by rw [h'.inv _ (h.obj v hv), h.inv v hv],
    fun v hv => by rw [h.inv' _ (h'.obj' v hv), h'.inv' v hv],
    fun v hv => h'.obj _ (h.obj v hv), fun v hv => h.obj' _ (h'.obj' v hv),
    bd h h', bd h'.symm h.symm, tl h h', tl h'.symm h.symm⟩

/-- The action of `π` one type higher. -/
noncomputable def lft (π : K → K) (v : K) : K :=
  open Classical in if ∃ u, mS u v then cd (mk fun w => ∃ u, mS u v ∧ w = π u) else v
theorem mem_ima {π : K → K} {c : Nat} (h : TL c π) (v w : K) :
    w ε mk (fun w => ∃ u, mS u v ∧ w = π u) ↔ ∃ u, mS u v ∧ w = π u := by
  have h1 : Fn (K := K) [0+c+4, 0+c+4] (fun e => π e.1) (0+c+4) := h 0 _ _ Fn.v0
  refine mem_mk (0+c+4) ?_ w
  exact Def.ex (0+c+4) (q := fun u (e : Env K [0+c+4]) => mS u v ∧ e.1 = π u)
    (Def.and (Def.mSF (i := 0+c) Fn.v0 (Fn.cst v _)) (Def.eqF Fn.v1 h1))
theorem lft_spec {π π' : K → K} (h : Gd π π') {v : K} (hv : Obj v) :
    Obj (lft π v) ∧ (∀ w, mS w (lft π v) ↔ ∃ u, mS u v ∧ w = π u) ∧
    ((¬ ∃ u, mS u v) → lft π v = v) := by
  by_cases hn : ∃ u, mS u v
  · obtain ⟨c, hc⟩ := h.tl
    obtain ⟨n, hn', hl⟩ := hv.lb
    obtain ⟨m, hm, rfl⟩ := T_surj hn'
    obtain ⟨k, hk, hb⟩ := h.bd m hm
    have := cd_spec (Y := mk fun w => ∃ u, mS u v ∧ w = π u) hk fun u hu => by
      obtain ⟨t, ht, rfl⟩ := (mem_ima hc v u).1 hu
      exact hb t (mS_lb hm hl ht)
    unfold lft; rw [ite_eq_left hn]
    exact ⟨this.1, fun w => (this.2.2 w).trans (mem_ima hc v w), fun h => absurd hn h⟩
  · have e : lft π v = v := by unfold lft; rw [ite_eq_right hn]
    rw [e]
    exact ⟨hv, fun w => ⟨fun h => absurd ⟨w, h⟩ hn, fun ⟨u, hu, _⟩ => absurd ⟨u, hu⟩ hn⟩, fun _ => rfl⟩
theorem lft_tl {π π' : K → K} (h : Gd π π') : ∃ c, TL c (lft π) := by
  obtain ⟨c, hc⟩ := h.tl
  refine ⟨c+1, fun i Γ f hf => ?_⟩
  have hf' : Fn Γ f (i+c+5) := by have := hf; rwa [show i+(c+1)+4 = i+c+5 by omega] at this
  have h1 : Fn (K := K) ((i+c+4) :: (i+c+4) :: (i+c+5) :: Γ) (fun e => π e.1) (i+c+4) :=
    hc i _ _ Fn.v0
  have h2 : D ((i+c+5) :: Γ) (fun e => ((∃ u, mS u (f e.2)) ∧ Obj e.1 ∧
      ∀ w, mS w e.1 ↔ ∃ u, mS u (f e.2) ∧ w = π u) ∨ ((¬ ∃ u, mS u (f e.2)) ∧ e.1 = f e.2)) := by
    refine Def.or (Def.and (by strat) (Def.and (Def.objF (i := i+c+1) Fn.v0) ?_)) (by strat)
    refine Def.all (i+c+4) (q := fun w (e : Env K ((i+c+5) :: Γ)) =>
      mS w e.1 ↔ ∃ u, mS u (f e.2) ∧ w = π u) (Def.iff (by strat) ?_)
    exact Def.ex (i+c+4) (q := fun u (e : Env K ((i+c+4) :: (i+c+5) :: Γ)) =>
      mS u (f e.2.2) ∧ e.1 = π u) (Def.and (by strat) (Def.eqF Fn.v1 h1))
  rw [show i+(c+1)+4 = i+c+5 by omega]
  refine h2.congr fun e => ?_
  show _ ↔ e.1 = lft π (f e.2)
  by_cases hn : ∃ u, mS u (f e.2)
  · have hv : Obj (f e.2) := mS_obj' hn.choose_spec
    have hs := lft_spec h hv
    constructor
    · rintro (⟨_, ho, hw⟩ | ⟨h, _⟩)
      · obtain ⟨u, hu⟩ := hn
        exact st_ext ho hs.1 (.inr ⟨_, (hw _).2 ⟨u, hu, rfl⟩⟩) (.inr ⟨_, (hs.2.1 _).2 ⟨u, hu, rfl⟩⟩)
          fun w => (hw w).trans (hs.2.1 w).symm
      · exact absurd hn h
    · intro e'; rw [e']; exact .inl ⟨hn, hs.1, hs.2.1⟩
  · have e1 : lft π (f e.2) = f e.2 := by unfold lft; rw [ite_eq_right hn]
    rw [e1]; exact ⟨fun h => h.elim (fun h => absurd h.1 hn) (·.2), fun h => .inr ⟨hn, h⟩⟩
theorem lft_inv {π π' : K → K} (h : Gd π π') {v : K} (hv : Obj v) : lft π' (lft π v) = v := by
  obtain ⟨h1, h2, h3⟩ := lft_spec h hv
  obtain ⟨h1', h2', h3'⟩ := lft_spec h.symm h1
  by_cases hn : ∃ u, mS u v
  · have key : ∀ w, mS w (lft π' (lft π v)) ↔ mS w v := fun w => by
      rw [h2']; constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨t, ht, rfl⟩ := (h2 u).1 hu
        rw [h.inv t (mS_obj hv ht)]; exact ht
      · exact fun hw => ⟨π w, (h2 _).2 ⟨w, hw, rfl⟩, (h.inv w (mS_obj hv hw)).symm⟩
    exact st_ext h1' hv (.inr (hn.imp fun u hu => (key u).2 hu)) (.inr hn) key
  · have e := h3 hn
    rw [e] at h3' ⊢; exact h3' hn
theorem lft_bd {π π' : K → K} (h : Gd π π') (m : K) (hm : m ε NN) :
    ∃ k, k ε NN ∧ ∀ v, Lb v m → Lb (lft π v) k := by
  obtain ⟨m, hm', rfl⟩ := T_surj hm
  obtain ⟨k, hk, hb⟩ := h.bd m hm'
  refine ⟨T k, T_nn hk, fun v hv => lb_of (lft_spec h hv.obj).1 (fun w hw => ?_) hk⟩
  obtain ⟨u, hu, rfl⟩ := ((lft_spec h hv.obj).2.1 w).1 hw
  exact hb u (mS_lb hm' hv hu)
theorem Gd.lft {π π' : K → K} (h : Gd π π') : Gd (lft π) (lft π') :=
  ⟨fun _ => lft_inv h, fun _ => lft_inv h.symm, fun _ hv => (lft_spec h hv).1,
    fun _ hv => (lft_spec h.symm hv).1, lft_bd h, lft_bd h.symm, lft_tl h, lft_tl h.symm⟩
theorem mS_lft {π π' : K → K} (h : Gd π π') {u v : K} (hu : Obj u) (hv : Obj v) :
    mS u v ↔ mS (π u) (lft π v) := by
  rw [(lft_spec h hv).2.1]; constructor
  · exact fun h => ⟨u, h, rfl⟩
  · rintro ⟨t, ht, e⟩
    rw [← h.inv u hu, e, h.inv t (mS_obj hv ht)]; exact ht
noncomputable def pit (π : K → K) : Nat → K → K
  | 0 => π
  | n+1 => lft (pit π n)
theorem Gd.pit {π π' : K → K} (h : Gd π π') : ∀ n, Gd (pit π n) (pit π' n)
  | 0 => h
  | n+1 => (h.pit n).lft

/-! ### The big structure -/
def FT (K : Type u) [NFM K] : Type u := {v : K // Obj v}
def EF (a b : FT K) : Prop := mS a.1 b.1
noncomputable def mp {π π' : K → K} (h : Gd π π') (n : Nat) (a : FT K) : FT K :=
  ⟨pit π n a.1, (h.pit n).obj _ a.2⟩
theorem mp_mp {π π' : K → K} (h : Gd π π') (n : Nat) (a : FT K) : mp h n (mp h.symm n a) = a :=
  Subtype.ext ((h.pit n).inv' _ a.2)
theorem mp_inj {π π' : K → K} (h : Gd π π') (n : Nat) {a b : FT K} (e : mp h n a = mp h n b) :
    a = b := by rw [← mp_mp h.symm n a, ← mp_mp h.symm n b]; exact congrArg _ e
theorem sat_mp {π π' : K → K} (h : Gd π π') (φ : Fm) : ∀ (σ : Nat → Nat), φ.StratN σ →
    ∀ v : Nat → FT K, φ.sat EF v ↔ φ.sat EF (fun n => mp h (σ n) (v n)) := by
  induction φ with
  | mem i j =>
    intro σ hs v
    simp only [Fm.StratN] at hs
    simp only [Fm.sat, hs]; exact mS_lft (h.pit (σ i)) (v i).2 (v j).2
  | eq i j =>
    intro σ hs v
    simp only [Fm.StratN] at hs
    simp only [Fm.sat, hs]; exact ⟨fun e => by rw [e], mp_inj h _⟩
  | fls => intro _ _ _; exact Iff.rfl
  | imp p q hp hq => intro σ hs v; simp only [Fm.sat]; rw [hp σ hs.1 v, hq σ hs.2 v]
  | all i p hp =>
    intro σ ⟨k, hs⟩ v
    have key : ∀ x, (fun n => mp h (upd σ i k n) (upd v i x n)) =
        upd (fun n => mp h (σ n) (v n)) i (mp h k x) := fun x => by
      funext n; simp only [upd]; split <;> rfl
    simp only [Fm.sat]; constructor
    · intro hx x
      have := (hp _ hs _).1 (hx (mp h.symm k x))
      rw [key, mp_mp] at this; exact this
    · intro hx x
      refine (hp _ hs _).2 ?_
      rw [key]; exact hx _

/-! ### Moving bounded sets into the first new level -/
theorem push : ∀ (k : Nat) (l : K), l ε NN → ∃ m, m ε NN ∧ ∀ (π π' : K → K) (s : Nat), Gd π π' →
    (∀ v, Lb v m → Lv s (π v)) → ∀ v, Lb v l → Lv (s+k) (pit π k v)
  | 0, l, hl => ⟨l, hl, fun _ _ _ _ h => h⟩
  | k+1, l, hl => by
    obtain ⟨l, hl', rfl⟩ := T_surj hl
    obtain ⟨m, hm, h⟩ := push k l hl'
    refine ⟨m, hm, fun π π' s hg hs v hv => ⟨((hg.pit (k+1)).obj v hv.obj), fun w hw => ?_⟩⟩
    obtain ⟨u, hu, rfl⟩ := ((lft_spec (hg.pit k) hv.obj).2.1 w).1 hw
    exact h π π' s hg hs u (mS_lb hl' hv hu)

theorem swap_ex {A : K} {h : K → K} {c : Nat} (tl : TL c h)
    (inj : ∀ a b, a ε A → b ε A → h a = h b → a = b) (dis : ∀ a, a ε A → ¬ h a ε A)
    {N : K} (hN : N ε NN) (b1 : ∀ a, a ε A → Lb a N) (b2 : ∀ a, a ε A → Lb (h a) N) :
    ∃ s : K → K, Gd s s ∧ (∀ a, a ε A → s a = h a) ∧
      ∀ v, ¬ v ε A → (∀ a, a ε A → v ≠ h a) → s v = v := by
  classical
  let s : K → K := fun v => if v ε A then h v else if hh : ∃ a, a ε A ∧ v = h a then hh.choose else v
  have s1 : ∀ a, a ε A → s a = h a := fun a ha => by simp only [s, ha, ite_true]
  have s2 : ∀ a, a ε A → s (h a) = a := fun a ha => by
    have hh : ∃ b, b ε A ∧ h a = h b := ⟨a, ha, rfl⟩
    have : s (h a) = hh.choose := by simp only [s]; rw [ite_eq_right (dis a ha), dite_eq_left hh]
    rw [this]; exact (inj _ _ ha hh.choose_spec.1 hh.choose_spec.2).symm
  have s3 : ∀ v, ¬ v ε A → (∀ a, a ε A → v ≠ h a) → s v = v := fun v h1 h2 => by
    have hh : ¬ ∃ b, b ε A ∧ v = h b := fun ⟨b, hb, e⟩ => h2 b hb e
    simp only [s]; rw [ite_eq_right h1, dite_eq_right hh]
  have cs : ∀ v, v ε A ∨ (∃ a, a ε A ∧ v = h a) ∨ (¬ v ε A ∧ ∀ a, a ε A → v ≠ h a) := fun v => by
    by_cases h1 : v ε A
    · exact .inl h1
    · by_cases h2 : ∃ a, a ε A ∧ v = h a
      · exact .inr (.inl h2)
      · exact .inr (.inr ⟨h1, fun a ha e => h2 ⟨a, ha, e⟩⟩)
  have inv : ∀ v, s (s v) = v := fun v => by
    rcases cs v with h1 | ⟨a, ha, rfl⟩ | ⟨h1, h2⟩
    · rw [s1 v h1, s2 v h1]
    · rw [s2 a ha, s1 a ha]
    · rw [s3 v h1 h2, s3 v h1 h2]
  have obj : ∀ v, Obj v → Obj (s v) := fun v hv => by
    rcases cs v with h1 | ⟨a, ha, rfl⟩ | ⟨h1, h2⟩
    · rw [s1 v h1]; exact (b2 v h1).obj
    · rw [s2 a ha]; exact (b1 a ha).obj
    · rw [s3 v h1 h2]; exact hv
  have bd : ∀ m, m ε NN → ∃ k, k ε NN ∧ ∀ v, Lb v m → Lb (s v) k := fun m hm => by
    obtain ⟨k, hk, l1, l2⟩ := le_max hm hN
    refine ⟨k, hk, fun v hv => ?_⟩
    rcases cs v with h1 | ⟨a, ha, rfl⟩ | ⟨h1, h2⟩
    · rw [s1 v h1]; exact (b2 v h1).mono hN l2
    · rw [s2 a ha]; exact (b1 a ha).mono hN l2
    · rw [s3 v h1 h2]; exact hv.mono hm l1
  have tl' : TL c s := fun i Γ f hf => by
    have a1 : Fn ((i+c+4) :: Γ) (fun e => h (f e.2)) (i+c+4) := tl i _ _ hf.vs
    have a2 : Fn (K := K) ((i+c+4) :: Γ) (fun e => h e.1) (i+c+4) := tl i _ _ Fn.v0
    have a3 : Fn (K := K) ((i+c+4) :: (i+c+4) :: Γ) (fun e => h e.1) (i+c+4) := tl i _ _ Fn.v0
    have a4 : D ((i+c+4) :: Γ) (fun e => ∃ a, a ε A ∧ f e.2 = h a) :=
      Def.ex (i+c+4) (q := fun a (e : Env K ((i+c+4) :: Γ)) => a ε A ∧ f e.2 = h a)
        (Def.and (by strat) (Def.eqF hf.a2 a3))
    have : D ((i+c+4) :: Γ) (fun e => (f e.2 ε A ∧ e.1 = h (f e.2)) ∨
        (e.1 ε A ∧ f e.2 = h e.1) ∨ (¬ f e.2 ε A ∧ (¬ ∃ a, a ε A ∧ f e.2 = h a) ∧ e.1 = f e.2)) := by
      refine Def.or (Def.and (by strat) (Def.eqF Fn.v0 a1)) (Def.or (Def.and (by strat)
        (Def.eqF hf.vs a2)) (Def.and (by strat) (Def.and a4.not (by strat))))
    refine this.congr fun e => ?_
    show _ ↔ e.1 = s (f e.2)
    rcases cs (f e.2) with h1 | ⟨a, ha, e1⟩ | ⟨h1, h2⟩
    · rw [s1 _ h1]; constructor
      · rintro (⟨_, h⟩ | ⟨h3, h4⟩ | ⟨h3, _⟩)
        · exact h
        · exact absurd (h4 ▸ h1) (dis _ h3)
        · exact absurd h1 h3
      · exact fun h => .inl ⟨h1, h⟩
    · rw [e1, s2 a ha]; constructor
      · rintro (⟨h3, h⟩ | ⟨h3, h4⟩ | ⟨_, h3, _⟩)
        · exact absurd h3 (dis a ha)
        · exact (inj _ _ ha h3 h4).symm
        · exact absurd ⟨a, ha, rfl⟩ h3
      · exact fun h => .inr (.inl ⟨h ▸ ha, by rw [h]⟩)
    · rw [s3 _ h1 h2]; constructor
      · rintro (⟨h3, h⟩ | ⟨h3, h4⟩ | ⟨_, h3, h⟩)
        · exact absurd h3 h1
        · exact absurd h4 (h2 _ h3)
        · exact h
      · exact fun h => .inr (.inr ⟨h1, fun ⟨a, ha, e⟩ => h2 a ha e, h⟩)
  exact ⟨s, ⟨fun v _ => inv v, fun v _ => inv v, obj, obj, bd, bd, ⟨c, tl'⟩, ⟨c, tl'⟩⟩, s1, s3⟩

theorem cs_lv {n : Nat} {v t : K} (ht : Lv n t) : ∀ u, u ε cs v t → Lv n u := fun u hu => by
  rcases mem_cs.1 hu with ⟨w, _, rfl⟩ | rfl | rfl | rfl
  · exact lv_D (.inl ⟨_, _, zz0, rfl⟩)
  · exact lv_D (.inr ⟨_, zz0, rfl⟩)
  · exact lv_D (.inr ⟨_, zz1, rfl⟩)
  · exact ht
/-- A marker whose presence keeps codes out of level `r`. -/
theorem top : ∀ r : Nat, ∃ t : K, Lv r t ∧ (∀ x z, t ≠ tt x z) ∧ ∀ w, ¬ Lv r (cd (cs w t))
  | 0 => by
    refine ⟨bb z0, .inr ⟨_, zz0, rfl⟩, fun _ _ e => tt_ne_bb e.symm, fun w h => ?_⟩
    obtain ⟨_, _, h2⟩ := cd_lv (n := 0) (cs_lv (v := w) (t := bb (z0 : K)) (.inr ⟨_, zz0, rfl⟩))
    obtain ⟨Y, h3, h4⟩ := D_ext h
    have e : Y = cs w (bb z0) := ext' fun u => by rw [← h3, h2]
    subst e
    exact cs_dx (h4 ⟨bb z0, mem_cs.2 (.inr (.inl rfl))⟩)
  | r+1 => by
    obtain ⟨t, h1, h2, h3⟩ := top r
    have hc := cd_lv (cs_lv (v := emp) h1)
    refine ⟨cd (cs emp t), hc.1, fun x z e => h3 emp ?_, fun w h => ?_⟩
    · have : inD (cd (cs emp t)) := by
        rw [e]; rcases (lv_obj hc.1).cases with h | ⟨_, _, _, h⟩
        · exact e ▸ h
        · exact absurd (e.symm.trans h) tt_ne_ob
      exact lv_D this
    · have := (cd_lv (cs_lv (v := w) hc.1)).2.2 (cd (cs emp t))
      exact h3 emp (h.2 _ (this.2 (mem_cs.2 (.inr (.inr (.inr rfl))))))

/-- A bijection that fixes level `r` and moves an object of a given type into a low level. -/
theorem mover (r k : Nat) (l : K) (hl : l ε NN) : ∃ (π π' : K → K), Gd π π' ∧
    (∀ v, Lv r v → π v = v) ∧ ∀ v, Lb v l → Lv (r+1+k) (pit π k v) := by
  obtain ⟨m, hm, hp⟩ := push k l hl
  obtain ⟨m', hm', hb⟩ := lv_bd (K := K) (r+1)
  obtain ⟨n, hn, l1, l2⟩ := le_max hm hm'
  obtain ⟨t, t1, t2, t3⟩ := top (K := K) r
  obtain ⟨S, hS⟩ := lv_set (K := K) r
  have hsn := nn_suc hn
  have lsn : Le n (suc n) := le_suc' hn hn (le_rfl hn)
  have hlow : ∀ v : K, Lv (r+1) v → Lb v n := fun v hv => (hb v hv).mono hm' l2
  have hno : ∀ a : K, ¬ Lb (ob a (suc n)) n := fun a h => not_suc_le hn (lb_ob h)
  let A : K := mk fun v => Lb v n ∧ ¬ v ε S
  have hA : ∀ v, v ε A ↔ Lb v n ∧ ¬ Lv r v := fun v => by rw [← hS]; exact mem_mk 4 (by strat) v
  obtain ⟨s, g1, s1, s2⟩ := swap_ex (A := A) (h := fun v => ob v (suc n)) (c := 0)
    (fun i Γ f hf => Fn.ob hf (Fn.cst _ _)) (fun a b _ _ e => (ob_inj e).1)
    (fun a _ h => hno a ((hA _).1 h).1) hsn (fun a ha => ((hA a).1 ha).1.mono hn lsn)
    (fun a _ => .inr ⟨_, _, hsn, le_rfl hsn, rfl⟩)
  let B : K := mk fun w => ∃ v, v ε A ∧ w = ob v (suc n)
  have hB : ∀ w, w ε B ↔ ∃ v, v ε A ∧ w = ob v (suc n) := mem_mk 4 (by strat)
  have hc : ∀ w : K, _ := fun w => cd_lv (cs_lv (v := w) t1)
  obtain ⟨s', g2, s1', s2'⟩ := swap_ex (A := B) (h := fun w => cd (cs w t)) (c := 1)
    (fun i Γ f hf => Fn.cd (i := i) (Fn.cs (i := i) hf (Fn.cst _ _)))
    (fun a b _ _ e => cs_inj t2 t2 (ext' fun u => by rw [← (hc a).2.2, ← (hc b).2.2]; exact e ▸ Iff.rfl))
    (fun a _ h => by
      obtain ⟨v, _, e⟩ := (hB _).1 h
      exact hno v (e ▸ hlow _ (hc a).1)) hsn
    (fun a ha => by obtain ⟨v, _, rfl⟩ := (hB a).1 ha; exact .inr ⟨_, _, hsn, le_rfl hsn, rfl⟩)
    (fun a _ => (hlow _ (hc a).1).mono hn lsn)
  have fixr : ∀ v, Lv r v → s' (s v) = v := fun v hv => by
    have hv' := hlow v (lv_up hv)
    rw [s2 v (fun h => ((hA v).1 h).2 hv) (fun a _ e => hno a (e ▸ hv'))]
    refine s2' v (fun h => ?_) (fun a _ e => t3 a (e ▸ hv))
    obtain ⟨a, _, e⟩ := (hB v).1 h
    exact hno a (e ▸ hv')
  refine ⟨_, _, g1.comp g2, fixr, hp _ _ (r+1) (g1.comp g2) fun v hv => ?_⟩
  have hv := hv.mono hm l1
  by_cases h : Lv r v
  · show Lv (r+1) (s' (s v)); rw [fixr v h]; exact lv_up h
  · have hva := (hA v).2 ⟨hv, h⟩
    show Lv (r+1) (s' (s v))
    rw [s1 v hva, s1' _ ((hB _).2 ⟨v, hva, rfl⟩)]; exact (hc _).1
theorem pit_fix {π π' : K → K} (h : Gd π π') {r : Nat} (hf : ∀ v, Lv r v → π v = v) :
    ∀ (k : Nat) (v : K), Lv r v → pit π k v = v
  | 0, v, hv => hf v hv
  | k+1, v, hv => by
    obtain ⟨h1, h2, h3⟩ := lft_spec (h.pit k) (lv_obj hv)
    by_cases hn : ∃ u, mS u v
    · have key : ∀ w, mS w (lft (pit π k) v) ↔ mS w v := fun w => by
        rw [h2]; constructor
        · rintro ⟨u, hu, rfl⟩; rw [pit_fix h hf k u (lv_mem hv hu)]; exact hu
        · exact fun hw => ⟨w, hw, (pit_fix h hf k w (lv_mem hv hw)).symm⟩
      exact st_ext h1 (lv_obj hv) (.inr (hn.imp fun u hu => (key u).2 hu)) (.inr hn) key
    · exact h3 hn

/-! ### The small structure -/
def UT (K : Type u) [NFM K] : Type u := {v : K // ∃ n, Lv n v}
def EU (a b : UT K) : Prop := mS a.1 b.1
def UT.full (a : UT K) : FT K := ⟨a.1, by obtain ⟨_, h⟩ := a.2; exact lv_obj h⟩
theorem lv_all (v : Nat → UT K) : ∀ N : Nat, ∃ r, ∀ n, n < N → Lv r (v n).1
  | 0 => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N+1 => by
    obtain ⟨r, hr⟩ := lv_all v N
    obtain ⟨s, hs⟩ := (v N).2
    refine ⟨max r s, fun n hn => ?_⟩
    by_cases e : n = N
    · subst e; exact lv_mono (Nat.le_max_right _ _) hs
    · exact lv_mono (Nat.le_max_left _ _) (hr n (by omega))
/-- One step: a value in the big structure can be replaced by a value of low rank. -/
theorem lower {φ : Fm} {σ : Nat → Nat} (hs : φ.StratN σ) {N r : Nat} (hN : φ.Lt N) (i : Nat)
    (v : Nat → FT K) (hv : ∀ n, n < N → n ≠ i → Lv r (v n).1) (x : FT K) :
    ∃ y : UT K, Lv (r+1+σ i) y.1 ∧ (φ.sat EF (upd v i x) ↔ φ.sat EF (upd v i y.full)) := by
  obtain ⟨l, hl, hx⟩ := x.2.lb
  obtain ⟨π, π', hg, h1, h2⟩ := mover (K := K) r (σ i) l hl
  have hy := h2 _ hx
  refine ⟨⟨_, _, hy⟩, hy, (sat_mp hg φ σ hs _).trans (φ.sat_congr hN fun n hn => ?_)⟩
  by_cases e : n = i
  · subst e; simp only [upd, ite_true]; rfl
  · simp only [upd, e, ite_false]
    exact Subtype.ext (pit_fix hg h1 _ _ (hv n hn e))
/-- The small structure is elementary in the big one for stratified formulas. -/
theorem elem {N : Nat} (φ : Fm) : ∀ (σ : Nat → Nat), φ.StratN σ → φ.Lt N → ∀ v : Nat → UT K,
    φ.sat EU v ↔ φ.sat EF (fun n => (v n).full) := by
  induction φ with
  | mem i j => intro _ _ _ _; exact Iff.rfl
  | eq i j =>
    intro _ _ _ v
    exact ⟨fun h => congrArg UT.full h, fun h => Subtype.ext (congrArg (fun a : FT K => a.1) h)⟩
  | fls => intro _ _ _ _; exact Iff.rfl
  | imp p q hp hq =>
    intro σ hs hN v; simp only [Fm.sat]; rw [hp σ hs.1 hN.1 v, hq σ hs.2 hN.2 v]
  | all i p hp =>
    intro σ ⟨k, hs⟩ hN v
    have key : ∀ x : UT K, (fun n => (upd v i x n).full) = upd (fun n => (v n).full) i x.full :=
      fun x => upd_comp UT.full v i x
    simp only [Fm.sat]; constructor
    · intro h x
      obtain ⟨r, hr⟩ := lv_all v N
      obtain ⟨y, _, hy⟩ := lower hs hN.2 i (fun n => (v n).full) (fun n hn _ => hr n hn) x
      rw [hy, ← key, ← hp _ hs hN.2]; exact h y
    · intro h x
      rw [hp _ hs hN.2, key]; exact h _

/-- Satisfaction in the big structure is definable. -/
def satR : (Nat → K) → Fm → Prop
  | v, .mem i j => mS (v i) (v j)
  | v, .eq i j => v i = v j
  | _, .fls => False
  | v, .imp p q => satR v p → satR v q
  | v, .all i p => ∀ x, Obj x → satR (upd v i x) p
theorem satR_iff (φ : Fm) : ∀ v : Nat → FT K, φ.sat EF v ↔ satR (fun n => (v n).1) φ := by
  induction φ with
  | mem i j => intro v; exact Iff.rfl
  | eq i j => intro v; exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  | fls => intro v; exact Iff.rfl
  | imp p q hp hq => intro v; simp only [Fm.sat, satR, hp, hq]
  | all i p hp =>
    intro v; simp only [Fm.sat, satR]
    constructor
    · intro h x hx
      have := (hp _).1 (h ⟨x, hx⟩)
      have e := upd_comp (fun a : FT K => a.1) v i ⟨x, hx⟩
      exact e ▸ this
    · intro h x
      refine (hp _).2 ?_
      have e := upd_comp (fun a : FT K => a.1) v i x
      exact e.symm ▸ h _ x.2
theorem satR_def (φ : Fm) : ∀ (σ : Nat → Nat), φ.StratN σ → ∀ (Γ : List Nat) (ρ : Nat → Env K Γ → K),
    (∀ n, Fn Γ (ρ n) (σ n + 4)) → D Γ (fun e => satR (fun n => ρ n e) φ) := by
  induction φ with
  | mem i j =>
    intro σ h Γ ρ hρ
    simp only [Fm.StratN] at h
    have h2 := hρ j; rw [h] at h2
    exact Def.mSF (i := σ i) (hρ i) (by rw [show σ i + 5 = σ i + 1 + 4 by omega]; exact h2)
  | eq i j =>
    intro σ h Γ ρ hρ
    simp only [Fm.StratN] at h
    have h2 := hρ j; rw [← h] at h2
    exact Def.eqF (hρ i) h2
  | fls => intro σ _ Γ ρ _; exact Def.fls
  | imp p q hp hq => intro σ h Γ ρ hρ; exact (hp σ h.1 Γ ρ hρ).imp (hq σ h.2 Γ ρ hρ)
  | all i p hp =>
    intro σ ⟨k, h⟩ Γ ρ hρ
    refine Def.all (k+4) (q := fun x e => Obj x → satR (upd (fun n => ρ n e) i x) p)
      (Def.imp (Def.objF (i := k) Fn.v0) ?_)
    have := hp _ h ((k+4) :: Γ) (fun n e => if n = i then e.1 else ρ n e.2) (fun n => by
      by_cases hn : n = i
      · simp only [hn, ite_true, upd]; exact Fn.v0
      · simp only [hn, ite_false, upd]; exact (hρ n).vs)
    exact this

/-- Comprehension in the small structure. -/
theorem compU {n : Nat} {p : K → Prop} (i : Nat) (hd : D [i] (fun e => p e.1))
    (h : ∀ u, p u → Lv n u) : ∃ b : UT K, St b.1 ∧ Lv (n+1) b.1 ∧ ∀ u, mS u b.1 ↔ p u := by
  have hm : ∀ u, u ε mk p ↔ p u := mem_mk i hd
  have := cd_lv (Y := mk p) fun u hu => h u ((hm u).1 hu)
  exact ⟨⟨_, _, this.1⟩, this.2.1, this.1, fun u => (this.2.2 u).trans (hm u)⟩

/-- Separation for stratified formulas. -/
theorem sepU (φ : Fm) (hφ : φ.Stratified) (v : Nat → UT K) (a : UT K) :
    ∃ b : UT K, St b.1 ∧ ∀ x, EU x b ↔ EU x a ∧ φ.sat EU (upd v 0 x) := by
  obtain ⟨σ, hs⟩ := hφ
  obtain ⟨c, hc⟩ := hs.toNat
  have hN := hc c (Int.le_refl _)
  obtain ⟨N, hL⟩ := φ.lt_ex
  obtain ⟨r, hr⟩ := a.2
  have hd : D [(σ 0 + c).toNat + 4] (fun e => satR (upd (fun n => (v n).1) 0 e.1) φ) :=
    satR_def φ _ hN [(σ 0 + c).toNat + 4] (fun n e => upd (fun n => (v n).1) 0 e.1 n) (fun n => by
      by_cases hn : n = 0
      · subst hn; exact Fn.v0
      · simp only [upd, hn, ite_false]; exact Fn.cst _ _)
  obtain ⟨b, h1, _, h2⟩ := compU (p := fun x => mS x a.1 ∧ satR (upd (fun n => (v n).1) 0 x) φ) _
    (Def.and (Def.mSF Fn.v0 (Fn.cst a.1 _)) hd) (fun u hu => lv_mem hr hu.1)
  refine ⟨b, h1, fun x => (h2 x.1).trans (and_congr Iff.rfl ?_)⟩
  rw [elem φ _ hN hL, satR_iff]
  have : (fun n => (upd v 0 x n).full.1) = upd (fun n => (v n).1) 0 x.1 :=
    upd_comp (fun a : UT K => a.1) v 0 x
  rw [this]

/-- Replacement for stratified formulas. -/
theorem repU (φ : Fm) (hφ : φ.Stratified) (v : Nat → UT K) (a : UT K)
    (hf : ∀ x, EU x a → ∀ y y', φ.sat EU (upd (upd v 0 x) 1 y) → φ.sat EU (upd (upd v 0 x) 1 y') →
      y = y') :
    ∃ b : UT K, St b.1 ∧ ∀ y, EU y b ↔ ∃ x, EU x a ∧ φ.sat EU (upd (upd v 0 x) 1 y) := by
  obtain ⟨σ, hs⟩ := hφ
  obtain ⟨c, hc⟩ := hs.toNat
  have hN := hc c (Int.le_refl _)
  obtain ⟨N, hL⟩ := φ.lt_ex
  obtain ⟨r1, hr1⟩ := a.2
  obtain ⟨r2, hr2⟩ := lv_all v N
  let r := max r1 r2
  have hr := lv_mono (Nat.le_max_left r1 r2) hr1
  have hval : ∀ (x y : UT K), (fun n => (upd (upd v 0 x) 1 y n).full.1) =
      upd (upd (fun n => (v n).1) 0 x.1) 1 y.1 := fun x y => by
    funext n; simp only [upd]; split
    · rfl
    · split <;> rfl
  have hsat : ∀ x y : UT K, φ.sat EU (upd (upd v 0 x) 1 y) ↔
      satR (upd (upd (fun n => (v n).1) 0 x.1) 1 y.1) φ := fun x y => by
    rw [elem φ _ hN hL, satR_iff, hval]
  obtain ⟨S, hS⟩ := lv_set (K := K) (r+1+(σ 1 + c).toNat)
  have hd : D [(σ 0 + c).toNat + 4, (σ 1 + c).toNat + 4] (fun e =>
      satR (upd (upd (fun n => (v n).1) 0 e.1) 1 e.2.1) φ) :=
    satR_def φ _ hN [(σ 0 + c).toNat + 4, (σ 1 + c).toNat + 4]
      (fun n e => upd (upd (fun n => (v n).1) 0 e.1) 1 e.2.1 n) (fun n => by
      by_cases hn : n = 1
      · subst hn; exact Fn.v1
      · by_cases hn' : n = 0
        · subst hn'; exact Fn.v0
        · simp only [upd, hn, hn', ite_false]; exact Fn.cst _ _)
  obtain ⟨b, h1, _, h2⟩ := compU (K := K) (n := r+1+(σ 1 + c).toNat)
    (p := fun y => y ε S ∧ ∃ x, mS x a.1 ∧ satR (upd (upd (fun n => (v n).1) 0 x) 1 y) φ)
    ((σ 1 + c).toNat + 4)
    (Def.and (Def.memF Fn.v0 (Fn.cst S _)) (Def.ex ((σ 0 + c).toNat + 4)
      (q := fun x (e : Env K [(σ 1 + c).toNat + 4]) =>
        mS x a.1 ∧ satR (upd (upd (fun n => (v n).1) 0 x) 1 e.1) φ)
      (Def.and (Def.mSF Fn.v0 (Fn.cst a.1 _)) hd))) (fun u hu => (hS u).1 hu.1)
  refine ⟨b, h1, fun y => (h2 y.1).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, x, hx, h⟩
    let x' : UT K := ⟨x, r, lv_mem hr hx⟩
    exact ⟨x', hx, (hsat x' y).2 h⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨(hS _).2 ?_, x.1, hx, (hsat x y).1 h⟩
    obtain ⟨y', hy', he⟩ := lower (K := K) hN hL 1 (fun n => (upd v 0 x n).full) (r := r)
      (fun n hn _ => by
        by_cases e : n = 0
        · subst e; exact lv_mem hr hx
        · simp only [upd, e, ite_false]; exact lv_mono (Nat.le_max_right _ _) (hr2 n hn)) y.full
    have e1 : ∀ y : UT K, φ.sat EU (upd (upd v 0 x) 1 y) ↔
        φ.sat EF (upd (fun n => (upd v 0 x n).full) 1 y.full) := fun y => by
      rw [elem φ _ hN hL, ← upd_comp UT.full]
    have := hf x hx y y' h ((e1 y').2 (he.1 ((e1 y).1 h)))
    rw [this]; exact hy'
end IZ.Sm
