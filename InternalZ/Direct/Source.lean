/-
The set of the shift is infinite, and the theory of version 3 yields the starting theory.
-/
import InternalZ.Direct.BoffaZF
namespace IZ.Dir
universe u
variable {M : Type u} {E lower : M → M → Prop} {j : M → M}

/-- `A` can be injected into `B`. -/
def Le' (E : M → M → Prop) (A B : M) : Prop := ∃ f, Emb E f A B
/-- Some set-coded injection of `X` into itself misses a point. -/
def Inf (E : M → M → Prop) (X : M) : Prop := ∃ i c, E c X ∧ (∀ a, E a X → ∃ b, E b X ∧ b ≠ c ∧ SRel E i a b) ∧
  ∀ a a' b b', SRel E i a b → SRel E i a' b' → (a = a' ↔ b = b')
section
variable [Nonempty M]
theorem FDef.le' {Γ i k} {a b : Env M Γ → M} (ha : Tm Γ a i) (hb : Tm Γ b k) :
    FDef E Γ (fun e => Le' E (a e) (b e)) := .sub2 (R := Le' E) (by unfold Le'; fo) ha hb
end
macro_rules | `(tactic| fo_step) => `(tactic| with_reducible apply FDef.le')

section
variable (h : IsBoffa0 E (fun _ => True) j)
include h
theorem le_sub {A B : M} (hs : ∀ x, E x A → E x B) : Le' E A B := by
  haveI := h.ne
  obtain ⟨f, hf, _⟩ := emb_of h 0 (R := fun a b => a = b) (by st) (A := A) (B := B) (fun a ha => ⟨a, hs a ha, rfl⟩)
    fun a a' b b' _ _ _ _ h1 h2 => by subst h1; subst h2; exact Iff.rfl
  exact ⟨f, hf⟩
theorem Le'.trans {A B C : M} : Le' E A B → Le' E B C → Le' E A C := fun ⟨_, h1⟩ ⟨_, h2⟩ =>
  let ⟨k, hk, _⟩ := h1.comp h h2; ⟨k, hk⟩
/-- An injection of `n` is onto or extends to `n ∪ {n}`. -/
theorem le_ext {n n' v f : M} (hn : Suc E n n') (hf : Emb E f n v) : Le' E n' v ∨ Le' E v n := by
  haveI := h.ne
  by_cases hc : ∃ c, E c v ∧ ∀ a, ¬ SRel E f a c
  · obtain ⟨c, hc, hfc⟩ := hc
    have hh : ∀ y, ¬ SRel E f n y := fun y hy => h.irrefl _ (hf.ty hy).1
    obtain ⟨g, hg, _⟩ := emb_of h 0 (R := fun a b => SRel E f a b ∨ (a = n ∧ b = c)) (by st) (A := n') (B := v)
      (fun a ha => by
        rcases (hn a).1 ha with h1 | rfl
        · obtain ⟨b, hb⟩ := hf.ex h1; exact ⟨b, (hf.ty hb).2, .inl hb⟩
        · exact ⟨c, hc, .inr ⟨rfl, rfl⟩⟩) (fun a a' b b' _ _ _ _ h1 h2 => by
        rcases h1 with h1 | ⟨rfl, rfl⟩ <;> rcases h2 with h2 | ⟨rfl, rfl⟩
        · exact hf.iff h1 h2
        · exact ⟨fun e => absurd (e ▸ h1) (hh _), fun e => absurd (e ▸ h1) (hfc _)⟩
        · exact ⟨fun e => absurd (e ▸ h2) (hh _), fun e => absurd (e ▸ h2) (hfc _)⟩
        · simp)
    exact .inl ⟨g, hg⟩
  · obtain ⟨A, g, hA, hg, _⟩ := hf.inv h
    refine .inr ((le_sub h fun x hx => (hA x).2 ?_).trans h ⟨g, hg⟩)
    exact Classical.byContradiction fun hh => hc ⟨x, hx, fun a ha => hh ⟨a, ha⟩⟩
theorem le_pred {n n' m m' : M} (hn : Suc E n n') (hm : Suc E m m') : Le' E n' m' → Le' E n m := fun ⟨f, hf⟩ => by
  haveI := h.ne
  have hnn : E n n' := (hn n).2 (.inr rfl)
  have k : ∀ {x y}, SRel E f x y → y ≠ m → E y m := fun h1 h2 => ((hm _).1 (hf.ty h1).2).resolve_right h2
  have ne : ∀ {x}, E x n → x ≠ n := fun h1 e => h.irrefl _ (e ▸ h1)
  obtain ⟨g, hg, _⟩ := emb_of h 0 (R := fun x y => (SRel E f x y ∧ y ≠ m) ∨ (SRel E f x m ∧ SRel E f n y)) (by st)
    (A := n) (B := m) (fun x hx => by
      obtain ⟨y, hy⟩ := hf.ex ((hn x).2 (.inl hx))
      by_cases e : y = m
      · subst e
        obtain ⟨z, hz⟩ := hf.ex hnn
        exact ⟨z, k hz fun e => ne hx ((hf.iff hy hz).2 e.symm), .inr ⟨hy, hz⟩⟩
      · exact ⟨y, k hy e, .inl ⟨hy, e⟩⟩) (fun x x' y y' hx hx' _ _ h1 h2 => by
      rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
      · exact hf.iff h1 h2
      · exact ⟨fun e => absurd ((hf.iff h1 h2).1 e) h1', fun e => absurd ((hf.iff h1 h2').2 e) (ne hx)⟩
      · exact ⟨fun e => absurd ((hf.iff h2 h1).1 e.symm) h2', fun e => absurd ((hf.iff h2 h1').2 e.symm) (ne hx')⟩
      · exact ⟨fun _ => (hf.iff h1' h2').1 rfl, fun _ => (hf.iff h1 h2).2 rfl⟩)
  exact ⟨g, hg⟩
theorem le_pow {A B P Q : M} (hP : Pow E A P) (hQ : Pow E B Q) : Le' E A B → Le' E P Q := fun ⟨f, hf⟩ => by
  haveI := h.ne
  obtain ⟨g, hg, _⟩ := emb_of h 1 (R := fun s t => ∀ b, E b t ↔ ∃ a, E a s ∧ SRel E f a b) (by st) (A := P) (B := Q)
    (fun s hs => by
      obtain ⟨t, _, ht⟩ := cmp h 0 (p := fun b => ∃ a, E a s ∧ SRel E f a b) (by st) B
      exact ⟨t, (hQ t).2 fun w hw => ((ht w).1 hw).1, fun b => (ht b).trans
        ⟨fun h => h.2, fun ⟨a, h1, h2⟩ => ⟨(hf.ty h2).2, a, h1, h2⟩⟩⟩)
    (fun s s' t t' hs hs' _ _ h1 h2 => ⟨by
      rintro rfl; exact h.ext _ _ trivial trivial fun b => (h1 b).trans (h2 b).symm, by
      rintro rfl
      have k : ∀ {s s'}, E s P → (∀ b, (∃ a, E a s ∧ SRel E f a b) → ∃ a, E a s' ∧ SRel E f a b) → ∀ a, E a s → E a s' := by
        intro s s' hs hh a ha
        obtain ⟨b, hb⟩ := hf.ex ((hP s).1 hs a ha)
        obtain ⟨a', h3, h4⟩ := hh b ⟨a, ha, hb⟩
        rw [(hf.iff hb h4).2 rfl]; exact h3
      exact h.ext _ _ trivial trivial fun a => ⟨k hs (fun b hb => (h2 b).1 ((h1 b).2 hb)) a,
        k hs' (fun b hb => (h1 b).1 ((h2 b).2 hb)) a⟩⟩)
  exact ⟨g, hg⟩
theorem pow_uniq {x p q : M} (h1 : Pow E x p) (h2 : Pow E x q) : p = q :=
  h.ext _ _ trivial trivial fun z => (h1 z).trans (h2 z).symm
theorem pow_inj {x y p : M} (h1 : Pow E x p) (h2 : Pow E y p) : x = y :=
  h.ext _ _ trivial trivial fun z => ⟨(h2 x).1 ((h1 x).2 fun _ h => h) z, (h1 y).1 ((h2 y).2 fun _ h => h) z⟩
theorem pow_j {x p : M} : Pow E (j x) (j p) ↔ Pow E x p := by
  have k : ∀ z, (∀ w, E w (j z) → E w (j x)) ↔ ∀ w, E w z → E w x := fun z =>
    ⟨fun H w hw => (h.j_mem _ _).1 (H _ ((h.j_mem _ _).2 hw)), fun H w hw => by
      obtain ⟨w, rfl⟩ := h.j_surj w; exact (h.j_mem _ _).2 (H _ ((h.j_mem _ _).1 hw))⟩
  constructor
  · exact fun H z => (h.j_mem z p).symm.trans ((H (j z)).trans (k z))
  · intro H z
    obtain ⟨z, rfl⟩ := h.j_surj z
    exact (h.j_mem z p).trans ((H z).trans (k z).symm)
theorem j_emp {o : M} (ho : ∀ z, ¬ E z o) : j o = o := h.ext _ _ trivial trivial fun z => ⟨fun hz => by
  obtain ⟨z, rfl⟩ := h.j_surj z; exact absurd ((h.j_mem _ _).1 hz) (ho z), fun hz => absurd hz (ho z)⟩
/-- `j` fixes a set that is generated by an invariant function from a fixed object. -/
theorem Gen.j_mem {G : M → M → Prop} {a W : M} (hW : Gen E G a W) (hG : ∀ x y, G (j x) (j y) ↔ G x y) (ha : j a = a)
    {x : M} (hx : E x W) : E (j x) W := by
  obtain ⟨B, hB⟩ := h.j_surj W
  have k : ∀ x, E x B ↔ E (j x) W := fun x => by rw [← hB, h.j_mem]
  refine (k x).1 (hW.ind B ((k a).2 (ha.symm ▸ hW.base)) (fun x y _ hxB hxy => (k y).2 ?_) x hx)
  exact hW.step _ _ ((k x).1 hxB) ((hG _ _).2 hxy)
theorem Gen.j_back {G : M → M → Prop} {a W : M} (hW : Gen E G a W) (hG : ∀ x y, G (j x) (j y) ↔ G x y) (ha : j a = a)
    {x : M} (hx : E (j x) W) : E x W := by
  refine (h.j_mem _ _).1 (hW.ind (j W) (ha ▸ (h.j_mem _ _).2 hW.base) (fun u v _ hu huv => ?_) _ hx)
  obtain ⟨u, rfl⟩ := h.j_surj u; obtain ⟨v, rfl⟩ := h.j_surj v
  exact (h.j_mem _ _).2 (hW.step _ _ ((h.j_mem _ _).1 hu) ((hG _ _).1 huv))
end

section
variable (h : IsBoffaZF E lower j)
include h
theorem zf_cantor {A P : M} (hP : Pow E A P) : ¬ Le' E P A := fun ⟨f, hf⟩ => by
  haveI := zf_ne h
  obtain ⟨D, hD⟩ := fcmp h (p := fun x => ∃ s, SRel E f s x ∧ ¬ E x s) (by fo) A
  obtain ⟨d, hd⟩ := hf.ex ((hP D).2 fun w hw => ((hD w).1 hw).1)
  have : E d D ↔ ¬ E d D := (hD d).trans ⟨fun ⟨_, s, h1, h2⟩ => by rw [← (hf.iff h1 hd).2 rfl]; exact h2,
    fun h1 => ⟨(hf.ty hd).2, D, hd, h1⟩⟩
  exact iff_not_self this
theorem omega_cases {o ω : M} (hω : Gen E (Suc E) o ω) : ∀ x, E x ω → x = o ∨ ∃ y, E y ω ∧ Suc E y x := by
  haveI := zf_ne h
  exact hω.cases h (by fo)
/-- Two numbers that can be injected into each other are equal. -/
theorem nat_as {o ω : M} (ho : ∀ z, ¬ E z o) (hω : Gen E (Suc E) o ω) :
    ∀ n, E n ω → ∀ m, E m ω → Le' E n m → Le' E m n → n = m := by
  haveI := zf_ne h
  have a : ∀ {n n'}, Suc E n n' → ¬ Le' E n' o := fun hn ⟨f, hf⟩ => by
    obtain ⟨b, hb⟩ := hf.ex ((hn _).2 (.inr rfl)); exact ho b (hf.ty hb).2
  refine hω.induct h (by fo) (fun m hm _ h1 => ?_) fun n n' hn ih hnn m hm h1 h2 => ?_
  · rcases omega_cases h hω m hm with rfl | ⟨k, _, hk⟩
    · rfl
    · exact absurd h1 (a hk)
  · rcases omega_cases h hω m hm with rfl | ⟨k, hk, hkm⟩
    · exact absurd h1 (a hnn)
    · have := ih k hk (le_pred (zf_core h) hnn hkm h1) (le_pred (zf_core h) hkm hnn h2)
      subst this; exact suc_uniq h hnn hkm
theorem nat_ns {o ω n n' : M} (ho : ∀ z, ¬ E z o) (hω : Gen E (Suc E) o ω) (hn : E n ω) (hs : Suc E n n') :
    ¬ Le' E n' n := fun h1 => by
  have := nat_as h ho hω n hn n' (hω.step _ _ hn hs) (le_sub (zf_core h) fun x hx => (hs x).2 (.inl hx)) h1
  exact zf_irrefl h n (by have := (hs n).2 (.inr rfl); simp_all)
/-- A number is comparable with every set. -/
theorem nat_cmp {o ω : M} (ho : ∀ z, ¬ E z o) (hω : Gen E (Suc E) o ω) :
    ∀ n, E n ω → ∀ v, Le' E n v ∨ Le' E v n := by
  haveI := zf_ne h
  refine hω.induct h (by fo) (fun v => .inl (le_sub (zf_core h) fun x hx => absurd hx (ho x))) ?_
  intro n n' _ ih hs v
  have up := fun (x : M) (hx : E x n) => (hs x).2 (.inl hx)
  rcases ih v with ⟨f, hf⟩ | h1
  · exact (le_ext (zf_core h) hs hf).imp id fun h1 => h1.trans (zf_core h) (le_sub (zf_core h) up)
  · exact .inr (h1.trans (zf_core h) (le_sub (zf_core h) up))

/-- If all numbers can be injected into `X`, then the second power set of `X` is infinite. -/
theorem inf_pp {o ω X P Q : M} (ho : ∀ z, ¬ E z o) (hω : Gen E (Suc E) o ω) (hX : ∀ n, E n ω → Le' E n X)
    (hP : Pow E X P) (hQ : Pow E P Q) : Inf E Q := by
  haveI := zf_ne h
  have h0 := zf_core h
  -- `s` is the set of the subsets of `X` of size `n`
  let T : M → M → Prop := fun n s => ∀ Y, E Y s ↔ E Y P ∧ Le' E Y n ∧ Le' E n Y
  have Tex : ∀ n, ∃ s, E s Q ∧ T n s := fun n => by
    obtain ⟨s, hs⟩ := fcmp h (p := fun Y => Le' E Y n ∧ Le' E n Y) (by fo) P
    exact ⟨s, (hQ s).2 fun w hw => ((hs w).1 hw).1, hs⟩
  have Tu : ∀ {n s s'}, T n s → T n s' → s = s' := fun h1 h2 => h.ext _ _ fun Y => (h1 Y).trans (h2 Y).symm
  have Ti : ∀ {n m s}, E n ω → E m ω → T n s → T m s → n = m := fun {n m s} hn hm h1 h2 => by
    obtain ⟨f, hf⟩ := hX n hn
    obtain ⟨Y, g, hY, hg, hg'⟩ := hf.inv h0
    have a : Le' E n Y := by
      obtain ⟨k, hk, _⟩ := hf.restr h0 (A' := n) (B' := Y) (fun _ h => h) fun a b _ hab => (hY b).2 ⟨a, hab⟩
      exact ⟨k, hk⟩
    have : E Y s := (h1 Y).2 ⟨(hP Y).2 fun w hw => by obtain ⟨a, ha⟩ := (hY w).1 hw; exact (hf.ty ha).2, ⟨g, hg⟩, a⟩
    obtain ⟨_, h3, h4⟩ := (h2 Y).1 this
    exact nat_as h ho hω n hn m hm (a.trans h0 h3) (h4.trans h0 ⟨g, hg⟩)
  have hR : FDef E [0,0,0] (fun e => (∃ n n', E n ω ∧ Suc E n n' ∧ T n e.1 ∧ T n' e.2.1) ∨
      ((¬ ∃ n, E n ω ∧ T n e.1) ∧ e.2.1 = e.1)) := by fo
  -- set-coded, by Separation in the set of pairs
  obtain ⟨r0, hr0⟩ := rel_ex h0 0 (R := fun _ _ => True) (by haveI := h0.ne; st) Q Q
  obtain ⟨i, hi⟩ := fcmp h (p := fun p => ∃ a b, SPair E p a b ∧ ((∃ n n', E n ω ∧ Suc E n n' ∧ T n a ∧ T n' b) ∨
      ((¬ ∃ n, E n ω ∧ T n a) ∧ b = a))) (by unfold SPair; fo) r0
  have hi : ∀ a b, SRel E i a b ↔ (E a Q ∧ E b Q) ∧ ((∃ n n', E n ω ∧ Suc E n n' ∧ T n a ∧ T n' b) ∨
      ((¬ ∃ n, E n ω ∧ T n a) ∧ b = a)) := fun a b => by
    constructor
    · rintro ⟨p, hp, hpp⟩
      obtain ⟨h1, a', b', h2, h3⟩ := (hi p).1 hp
      obtain ⟨rfl, rfl⟩ := spair_inj h0 hpp h2
      have := (hr0 a b).1 ⟨p, h1, hpp⟩
      exact ⟨⟨this.1, this.2.1⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨p, hp, hpp⟩ := (hr0 a b).2 ⟨h1, h2, trivial⟩
      exact ⟨p, (hi p).2 ⟨hp, a, b, hpp, h3⟩, hpp⟩
  obtain ⟨c, hc, hTc⟩ := Tex o
  refine ⟨i, c, hc, fun a ha => ?_, fun a a' b b' h1 h2 => ?_⟩
  · by_cases hn : ∃ n, E n ω ∧ T n a
    · obtain ⟨n, hn, hna⟩ := hn
      obtain ⟨n', hs⟩ := suc_ex h n
      obtain ⟨b, hb, hnb⟩ := Tex n'
      refine ⟨b, hb, fun e => ?_, (hi _ _).2 ⟨⟨ha, hb⟩, .inl ⟨n, n', hn, hs, hna, hnb⟩⟩⟩
      have := Ti (hω.step _ _ hn hs) hω.base hnb (e ▸ hTc)
      exact ho n (this ▸ (hs n).2 (.inr rfl))
    · exact ⟨a, ha, fun e => hn ⟨o, hω.base, e ▸ hTc⟩, (hi _ _).2 ⟨⟨ha, ha⟩, .inr ⟨hn, rfl⟩⟩⟩
  · rcases ((hi _ _).1 h1).2 with ⟨n, n', a1, a2, a3, a4⟩ | ⟨a1, rfl⟩ <;>
      rcases ((hi _ _).1 h2).2 with ⟨m, m', b1, b2, b3, b4⟩ | ⟨b1, rfl⟩
    · constructor
      · rintro rfl
        have := Ti a1 b1 a3 b3; subst this
        have := suc_uniq h a2 b2; subst this
        exact Tu a4 b4
      · rintro rfl
        have := Ti (hω.step _ _ a1 a2) (hω.step _ _ b1 b2) a4 b4; subst this
        have := suc_inj h a2 b2; subst this
        exact Tu a3 b3
    · exact ⟨by rintro rfl; exact absurd ⟨n, a1, a3⟩ b1, by rintro rfl; exact absurd ⟨n', hω.step _ _ a1 a2, a4⟩ b1⟩
    · exact ⟨by rintro rfl; exact absurd ⟨m, b1, b3⟩ a1, by rintro rfl; exact absurd ⟨m', hω.step _ _ b1 b2, b4⟩ a1⟩
    · exact Iff.rfl

/-- A set equinumerous to a number has no shift: the number of iterated power sets of `∅` that can be
injected into it would be moved by `j` by exactly one, against parity. -/
theorem not_fin {o ω X P k : M} (ho : ∀ z, ¬ E z o) (hω : Gen E (Suc E) o ω) (hk : E k ω) (h1 : Le' E k X)
    (h2 : Le' E X k) (hP : Pow E X P) (h3 : Le' E (j X) P) (h4 : Le' E P (j X)) : False := by
  haveI := zf_ne h
  have h0 := zf_core h
  have tr : ∀ {A B C}, Le' E A B → Le' E B C → Le' E A C := fun a b => a.trans h0 b
  have lj : ∀ {A B}, Le' E (j A) (j B) ↔ Le' E A B := ⟨fun ⟨_, hf⟩ => let ⟨g, hg, _⟩ := hf.un_j h0; ⟨g, hg⟩,
    fun ⟨_, hf⟩ => ⟨_, hf.do_j h0⟩⟩
  obtain ⟨N, hN⟩ := gen_ex h (G := Pow E) (by fo) h.power (fun _ _ _ => pow_uniq h0) o
  obtain ⟨V, hV⟩ := gen_ex h (G := fun u v => ∃ w, Pow E u w ∧ Pow E w v) (by fo)
    (fun u => let ⟨w, hw⟩ := h.power u; let ⟨v, hv⟩ := h.power w; ⟨v, w, hw, hv⟩)
    (fun u v v' ⟨w, a, b⟩ ⟨w', a', b'⟩ => by rw [pow_uniq h0 a a'] at b; exact pow_uniq h0 b b') o
  have cN := hN.cases h (by fo)
  have cV := hV.cases h (by fo)
  have hop : ∀ {x p}, Pow E x p → E o p := fun hp => (hp o).2 fun w hw => absurd hw (ho w)
  have hpo : ∀ {x}, ¬ Pow E x o := fun hp => ho o (hop hp)
  -- parity
  have par : ∀ v, E v N → ∀ v', Pow E v v' → (E v V ↔ ¬ E v' V) := by
    refine hN.induct h (by fo) (fun v' hv' => ?_) fun v v' _ ih hv w hw => ?_
    · refine ⟨fun _ h5 => ?_, fun _ => hV.base⟩
      rcases cV v' h5 with rfl | ⟨y, _, z, hyz, hz⟩
      · exact hpo hv'
      · rw [pow_inj h0 hv' hz] at hpo; exact hpo hyz
    · have : E w V ↔ E v V := ⟨fun h5 => by
        rcases cV w h5 with rfl | ⟨y, hy, z, hyz, hz⟩
        · exact absurd hw hpo
        · rw [pow_inj h0 hz hw] at hyz; rw [pow_inj h0 hv hyz]; exact hy, fun h5 => hV.step _ _ h5 ⟨v', hv, hw⟩⟩
      rw [this, ih v' hv]; exact Classical.not_not.symm
  have jo := j_emp h0 ho
  have jN : ∀ {x}, E x N → E (j x) N := fun hx => hN.j_mem h0 (fun _ _ => pow_j h0) jo hx
  have g2 : ∀ x y, (∃ w, Pow E (j x) w ∧ Pow E w (j y)) ↔ ∃ w, Pow E x w ∧ Pow E w y := fun x y =>
    ⟨fun ⟨w, a, b⟩ => by obtain ⟨w, rfl⟩ := h0.j_surj w; exact ⟨w, (pow_j h0).1 a, (pow_j h0).1 b⟩,
      fun ⟨w, a, b⟩ => ⟨j w, (pow_j h0).2 a, (pow_j h0).2 b⟩⟩
  have jV : ∀ {x}, E (j x) V ↔ E x V := ⟨hV.j_back h0 g2 jo, hV.j_mem h0 g2 jo⟩
  have nofix : ∀ {m m'}, E m N → Pow E m m' → j m ≠ m' := fun hm hp e => by
    have := par _ hm _ hp; rw [← e, jV] at this; exact iff_not_self this
  -- the iterated power sets are linearly ordered
  have lin : ∀ u, E u N → ∀ v, E v N → (∀ x, E x v → E x u) ∨ ∀ u', Pow E u u' → ∀ x, E x u' → E x v := by
    refine hN.induct h (by fo) (fun v hv => ?_) fun u u' _ ih hu v hv => ?_
    · rcases cN v hv with rfl | ⟨w, _, hw⟩
      · exact .inl fun _ h => h
      · exact .inr fun u' hu' x hx => (hw x).2 fun y hy => absurd ((hu' x).1 hx y hy) (ho y)
    · rcases cN v hv with rfl | ⟨w, hwN, hw⟩
      · exact .inl fun x hx => absurd hx (ho x)
      · rcases ih w hwN with h5 | h5
        · exact .inl fun x hx => (hu x).2 fun y hy => h5 y ((hw x).1 hx y hy)
        · exact .inr fun u'' hu'' x hx => (hw x).2 fun y hy => h5 u' hu y ((hu'' x).1 hx y hy)
  -- they are transitive, and every number is included in one of them
  have trN : ∀ v, E v N → ∀ x, E x v → ∀ y, E y x → E y v := by
    refine hN.induct h (by fo) (fun x hx => absurd hx (ho x)) fun v v' _ ih hv x hx y hy => ?_
    exact (hv y).2 (ih y ((hv x).1 hx y hy))
  have big : ∀ n, E n ω → ∃ v, E v N ∧ ∀ x, E x n → E x v := by
    refine hω.induct h (by fo) ⟨o, hN.base, fun _ h => h⟩ fun n n' _ ⟨v, hv, hnv⟩ hs => ?_
    obtain ⟨v', hv'⟩ := h.power v
    refine ⟨v', hN.step _ _ hv hv', fun x hx => (hv' x).2 ?_⟩
    rcases (hs x).1 hx with h5 | rfl
    · exact trN v hv x (hnv x h5)
    · exact hnv
  -- the largest one that can be injected into `X`
  have mx : ∃ m, E m N ∧ Le' E m X ∧ ∃ p, Pow E m p ∧ ¬ Le' E p X := by
    refine Classical.byContradiction fun hh => ?_
    have all : ∀ v, E v N → Le' E v X := hN.induct h (by fo) (le_sub h0 fun x hx => absurd hx (ho x))
      fun v v' hv ih hp => Classical.byContradiction fun hq => hh ⟨v, hv, ih, v', hp, hq⟩
    obtain ⟨k', hs⟩ := suc_ex h k
    obtain ⟨v, hv, hkv⟩ := big k' (hω.step _ _ hk hs)
    exact nat_ns h ho hω hk hs (tr (le_sub h0 hkv) (tr (all v hv) h2))
  obtain ⟨m, hm, hmX, p, hp, hpX⟩ := mx
  have hpN := hN.step _ _ hm hp
  have hpjX : Le' E p (j X) := tr (le_pow h0 hp hP hmX) h4
  have hXp : Le' E X p := by
    rcases nat_cmp h ho hω k hk p with h5 | h5
    · exact tr h2 h5
    · exact absurd (tr h5 h1) hpX
  obtain ⟨pp, hpp⟩ := h.power p
  rcases lin p hpN (j m) (jN hm) with h5 | h5
  · rcases lin (j m) (jN hm) p hpN with h6 | h6
    · exact nofix hm hp (h.ext _ _ fun x => ⟨h5 x, h6 x⟩)
    · exact hpX (lj.1 (tr (le_sub h0 (h6 (j p) ((pow_j h0).2 hp))) hpjX))
  · have h6 := le_sub h0 (h5 pp hpp)
    have h7 : Le' E X m := lj.1 (tr h3 (tr (le_pow h0 hP hpp hXp) h6))
    exact zf_cantor h hpp (tr h6 (tr (lj.2 hmX) (tr h3 (le_pow h0 hP hp h7))))

/-- The shift of version 3, for cardinals, gives a set-coded bijection of `j(X)` onto the power set. -/
theorem sh_ex : ∃ X β, Sh E (fun _ => True) j X β := by
  have h0 := zf_core h
  obtain ⟨κ, a, c, ha, hκ, hc, hjκ⟩ := h.shift
  obtain ⟨⟨g, g1, g2⟩, _⟩ := (hjκ.2 (j a)).1 ((h.j_mem _ _).2 ha)
  obtain ⟨β, hβ⟩ := rel_ex h0 0 (R := SRel E g) (by haveI := h0.ne; st) (j a) c
  refine ⟨a, β, fun y hy => ?_, fun s _ hs => ?_, fun y y' s hy hy' h1 h2 => ?_⟩
  · obtain ⟨s, ⟨h1, h2⟩, h3⟩ := g1 y hy
    exact ⟨s, trivial, (hc s).1 h1, fun s' => (hβ y s').trans
      ⟨fun h4 => h3 s' h4.2, by rintro rfl; exact ⟨hy, h1, h2⟩⟩⟩
  · obtain ⟨y, ⟨h1, h2⟩, _⟩ := g2 s ((hc s).2 hs)
    exact ⟨y, h1, (hβ y s).2 ⟨h1, (hc s).2 hs, h2⟩⟩
  · have h1 := (hβ y s).1 h1
    have h2 := (hβ y' s).1 h2
    obtain ⟨x, _, h3⟩ := g2 s h1.2.1
    rw [h3 y ⟨hy, h1.2.2⟩, h3 y' ⟨hy', h2.2.2⟩]

/-- Some set with a shift is infinite. -/
theorem sh_inf : ∃ X β, Sh E (fun _ => True) j X β ∧ Inf E X := by
  haveI := zf_ne h
  have h0 := zf_core h
  obtain ⟨X, β, hs⟩ := sh_ex h
  obtain ⟨o, ω, ho, hω⟩ := omega_ex h
  obtain ⟨P, hP⟩ := h.power X
  obtain ⟨Q, hQ⟩ := h.power P
  have pw : ∀ {x p}, Pow E x p → ∀ s, E s p ↔ True ∧ ∀ q, E q s → E q x := fun hp s => (hp s).trans ⟨fun a => ⟨trivial, a⟩, fun a => a.2⟩
  by_cases hX : ∀ n, E n ω → Le' E n X
  · obtain ⟨_, s1⟩ := hs.pw h0 (pw hP)
    obtain ⟨β', s2⟩ := s1.pw h0 (pw hQ)
    exact ⟨Q, β', s2, inf_pp h ho hω hX hP hQ⟩
  · exfalso
    have : ∃ k k', E k ω ∧ Suc E k k' ∧ Le' E k X ∧ ¬ Le' E k' X := Classical.byContradiction fun hh =>
      hX (hω.induct h (by fo) (le_sub h0 fun x hx => absurd hx (ho x)) fun n n' hn ih hnn =>
        Classical.byContradiction fun hq => hh ⟨n, n', hn, hnn, ih, hq⟩)
    obtain ⟨k, k', hk, hkk, ⟨f, hf⟩, hk'⟩ := this
    have hXk := (le_ext h0 hkk hf).resolve_left hk'
    obtain ⟨b, hb, _⟩ := emb_of h0 0 (R := SRel E β) (by st) (A := j X) (B := P)
      (fun y hy => by obtain ⟨s, _, h1, h2⟩ := hs.ex y hy; exact ⟨s, (hP s).2 h1, (h2 s).2 rfl⟩)
      (fun y y' s s' hy hy' _ _ h1 h2 => ⟨by
        rintro rfl; obtain ⟨t, _, _, h3⟩ := hs.ex y hy; rw [(h3 s).1 h1, (h3 s').1 h2], by
        rintro rfl; exact hs.inj _ _ _ hy hy' h1 h2⟩)
    obtain ⟨b', hb', _⟩ := emb_of h0 0 (R := fun s y => SRel E β y s) (by st) (A := P) (B := j X)
      (fun s h1 => hs.surj s trivial ((hP s).1 h1))
      (fun s s' y y' _ _ hy hy' h1 h2 => ⟨by
        rintro rfl; exact hs.inj _ _ _ hy hy' h1 h2, by
        rintro rfl; obtain ⟨t, _, _, h3⟩ := hs.ex y hy; rw [(h3 s).1 h1, (h3 s').1 h2]⟩)
    exact not_fin h ho hω hk ⟨f, hf⟩ hXk hP ⟨b, hb⟩ ⟨b', hb'⟩

/-- **Consistency of the starting theory.**  Every model of the theory of version 3 is a model of the
starting theory, with the same membership and the same automorphism; all its objects are sets. -/
theorem zf_boffa : IsBoffa E (fun _ => True) j :=
  { zf_core h with
    rep := fun φ _ v a hf => by
      haveI := zf_ne h
      obtain ⟨a', ha'⟩ := h.sep (Fm.imp (.all 1 (.imp φ .fls)) .fls) v a
      have ha' : ∀ x, E x a' ↔ E x a ∧ ∃ y, φ.sat E (upd (upd v 0 x) 1 y) := fun x => by
        rw [ha']; simp only [Fm.sat, ← Classical.not_forall_not (p := fun y => φ.sat E (upd (upd v 0 x) 1 y))]; rfl
      obtain ⟨b, hb⟩ := h.rep φ v a' fun x hx => by
        obtain ⟨h1, y, hy⟩ := (ha' x).1 hx
        exact ⟨y, hy, fun y' hy' => hf x h1 _ _ hy' hy⟩
      exact ⟨b, trivial, fun y => (hb y).trans ⟨fun ⟨x, h1, h2⟩ => ⟨x, ((ha' x).1 h1).1, h2⟩,
        fun ⟨x, h1, h2⟩ => ⟨x, (ha' x).2 ⟨h1, y, h2⟩, h2⟩⟩⟩
    cover := zf_cover h
    acyc := fun _ y _ => zf_acyc h y
    shift := by
      obtain ⟨X, β, hs, i, c, h1, h2, h3⟩ := sh_inf h
      exact ⟨X, β, hs.ex, hs.surj, hs.inj, i, c, h1, h2, h3⟩ }

/-- From the theory of version 3 to the integer-indexed hierarchy with acyclic sets. -/
theorem zf_to_hza : ∃ (U : Type u) (A : Str U), IsHZA A := boffa_to_hza (zf_boffa h)
end
end IZ.Dir
