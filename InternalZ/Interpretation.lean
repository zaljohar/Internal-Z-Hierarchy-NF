/-
Every tier of a model of the fragment `H_Z^-` carries a model of `NF`,
with membership `x E y ↔ x ∈ F(y)`.
-/
import InternalZ.Theory
namespace IZ
universe u
variable {U : Type u} {A : Str U}

/-- `F^i`. -/
def it (A : Str U) : Nat → U → U
  | 0, x => x
  | i+1, x => A.F (it A i x)

/-- A sequence of consecutive indices, with their tiers. -/
structure Seq (A : Str U) (a p : Nat → U) : Prop where
  mem : ∀ i, A.mem (a i) A.J
  sing : ∀ i, A.Sing (a (i+1)) (a i)
  tier : ∀ i, A.App A.P (a i) (p i)

theorem Seq.exists (H : A.Core) {a0 : U} (h0 : A.mem a0 A.J) : ∃ a p, a 0 = a0 ∧ Seq A a p := by
  have hs : ∀ x : {x // A.mem x A.J}, ∃ y : {x // A.mem x A.J}, A.Sing y.1 x.1 := fun x => by
    obtain ⟨s, _, hs⟩ := H.pairing x.1 x.1
    have : A.Sing s x.1 := fun z => (hs z).trans (or_self_iff)
    exact ⟨⟨s, H.J_succ _ _ x.2 this⟩, this⟩
  let nx := fun x => (hs x).choose
  let b : Nat → {x // A.mem x A.J} := fun n => Nat.rec ⟨a0, h0⟩ (fun _ x => nx x) n
  have hp : ∀ i, ∃ p, A.App A.P (b i).1 p := fun i => by
    obtain ⟨p, h, _⟩ := H.P_fun.2.2 _ (b i).2; exact ⟨p, h⟩
  exact ⟨fun i => (b i).1, fun i => (hp i).choose, rfl, fun i => (b i).2,
    fun i => (hs (b i)).choose_spec, fun i => (hp i).choose_spec⟩

section
variable {a p : Nat → U} (H : A.Core) (S : Seq A a p)
include H S

theorem tier_ne (i : Nat) : A.NE (p i) := by
  obtain ⟨b, hb, hs⟩ := H.J_pred _ (S.mem i)
  obtain ⟨q, hq, _⟩ := H.P_fun.2.2 b hb
  obtain ⟨u, hu, _⟩ := H.e_fun.2.2 b hb
  exact ⟨u, (H.P_step b _ q _ u hb hs hq (S.tier i) hu u).2 (.inr rfl)⟩

theorem mem_succ {i : Nat} {u : U} (hu : A.App A.e (a i) u) (x : U) :
    A.mem x (p (i+1)) ↔ (A.NE x ∧ A.Sub x (p i)) ∨ x = u :=
  H.P_step _ _ _ _ u (S.mem i) (S.sing i) (S.tier i) (S.tier (i+1)) hu x

theorem hier_of {i : Nat} {x : U} (h : A.mem x (p i)) : A.Hier x :=
  ⟨p i, ⟨a i, S.mem i, S.tier i⟩, h⟩

theorem tier_mem (i : Nat) : A.mem (p i) (p (i+1)) := by
  obtain ⟨u, hu, _⟩ := H.e_fun.2.2 _ (S.mem i)
  exact (mem_succ H S hu _).2 (.inl ⟨tier_ne H S i, fun _ h => h⟩)

theorem F_bij' (i : Nat) :
    (∀ x, A.mem x (p i) → A.mem (A.F x) (p (i+1))) ∧
    (∀ x y, A.mem x (p i) → A.mem y (p i) → A.F x = A.F y → x = y) ∧
    (∀ y, A.mem y (p (i+1)) → ∃ x, A.mem x (p i) ∧ A.F x = y) := H.F_bij _ _ _ _ (S.mem i) (S.sing i) (S.tier i) (S.tier (i+1))

theorem e_empty {i : Nat} {u : U} (hu : A.App A.e (a i) u) : ¬ A.NE u := fun h =>
  (H.e_ur u).2 ⟨_, S.mem i, hu⟩ (.inr h)

/-- `F` preserves membership between consecutive tiers. -/
theorem shift {i : Nat} {x y : U} (hx : A.mem x (p i)) (hy : A.mem y (p (i+1))) :
    A.mem x y ↔ A.mem (A.F x) (A.F y) := by
  rw [H.F_coh y (hier_of H S hy)]
  constructor
  · exact fun h => ⟨x, h, rfl⟩
  · rintro ⟨u, hu, e⟩
    obtain ⟨w, hw, _⟩ := H.e_fun.2.2 _ (S.mem i)
    have hu' : A.mem u (p i) := by
      rcases (mem_succ H S hw y).1 hy with h | rfl
      · exact h.2 u hu
      · exact absurd ⟨u, hu⟩ (e_empty H S hw)
    rw [(F_bij' H S i).2.1 x u hx hu' e]; exact hu

theorem it_mem (i : Nat) {x : U} (h : A.mem x (p 0)) : A.mem (it A i x) (p i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact (F_bij' H S i).1 _ ih
theorem it_inj (i : Nat) {x y : U} (hx : A.mem x (p 0)) (hy : A.mem y (p 0))
    (e : it A i x = it A i y) : x = y := by
  induction i with
  | zero => exact e
  | succ i ih => exact ih ((F_bij' H S i).2.1 _ _ (it_mem H S i hx) (it_mem H S i hy) e)
theorem it_surj (i : Nat) : ∀ y, A.mem y (p i) → ∃ x, A.mem x (p 0) ∧ it A i x = y := by
  induction i with
  | zero => exact fun y h => ⟨y, h, rfl⟩
  | succ i ih =>
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (F_bij' H S i).2.2 y hy
    obtain ⟨x, hx, rfl⟩ := ih z hz
    exact ⟨x, hx, rfl⟩
end

/-- The collapsed world: the elements of one tier. -/
def Dom (A : Str U) (q : U) : Type u := {x : U // A.mem x q}
/-- The collapsed membership `x ∈ F(y)`. -/
def Col (A : Str U) (q : U) (x y : Dom A q) : Prop := A.mem x.1 (A.F y.1)

section
variable {a p : Nat → U} (H : A.Core) (S : Seq A a p)
include H S

theorem col_iff (i : Nat) (x y : Dom A (p 0)) :
    Col A (p 0) x y ↔ A.mem (it A i x.1) (it A (i+1) y.1) := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    exact ih.trans (shift H S (it_mem H S i x.2) (it_mem H S (i+1) y.2))

/-- The typed translation: a stratified formula about the collapsed world becomes a
stratified tier-bounded formula about membership between tiers.  Variable `n` becomes `2n`,
and `2k+1` names the `k`-th tier. -/
theorem translate (φ : Fm) : ∀ σ : Nat → Nat, φ.StratN σ → ∃ ψ : Fm,
    ψ.TB (fun n => n % 2 = 1) ∧
    (∀ τ : Nat → Nat, (∀ n, τ (2*n) = σ n) → (∀ k, τ (2*k+1) = k+1) → ψ.StratN τ) ∧
    ∀ (v : Nat → Dom A (p 0)) (v' : Nat → U), (∀ n, v' (2*n) = it A (σ n) (v n).1) →
      (∀ k, v' (2*k+1) = p k) → (ψ.sat A.mem v' ↔ φ.sat (Col A (p 0)) v) := by
  induction φ with
  | mem i j =>
    intro σ h
    refine ⟨.mem (2*i) (2*j), trivial, fun τ h1 _ => ?_, fun v v' h1 _ => ?_⟩
    · simp only [Fm.StratN, h1] at *; exact h
    · simp only [Fm.StratN] at h
      simp only [Fm.sat, h1, h]; exact (col_iff H S _ _ _).symm
  | eq i j =>
    intro σ h
    refine ⟨.eq (2*i) (2*j), trivial, fun τ h1 _ => ?_, fun v v' h1 _ => ?_⟩
    · simp only [Fm.StratN, h1] at *; exact h
    · simp only [Fm.StratN] at h
      simp only [Fm.sat, h1, h]
      exact ⟨fun e => Subtype.ext (it_inj H S _ (v i).2 (v j).2 e), fun e => by rw [e]⟩
  | fls => intro σ _; exact ⟨.fls, trivial, fun _ _ _ => trivial, fun _ _ _ _ => Iff.rfl⟩
  | imp q r hq hr =>
    intro σ h
    obtain ⟨q', a1, a2, a3⟩ := hq σ h.1
    obtain ⟨r', b1, b2, b3⟩ := hr σ h.2
    exact ⟨.imp q' r', ⟨a1, b1⟩, fun τ h1 h2 => ⟨a2 τ h1 h2, b2 τ h1 h2⟩,
      fun v v' h1 h2 => by simp only [Fm.sat, a3 v v' h1 h2, b3 v v' h1 h2]⟩
  | all i q hq =>
    intro σ ⟨k, h⟩
    obtain ⟨q', a1, a2, a3⟩ := hq _ h
    have n1 : ∀ m, 2*m+1 ≠ 2*i := fun m => by omega
    have n2 : ∀ m, (2*m = 2*i) = (m = i) := fun m => propext (by omega)
    refine ⟨.all (2*i) (.imp (.mem (2*i) (2*k+1)) q'), ⟨rfl, ?_, ?_, a1⟩,
      fun τ h1 h2 => ⟨k, ?_, a2 _ ?_ ?_⟩, fun v v' h1 h2 => ?_⟩
    · show ¬ (2*i) % 2 = 1; omega
    · show (2*k+1) % 2 = 1; omega
    · show upd τ (2*i) k (2*k+1) = upd τ (2*i) k (2*i) + 1; simp [upd, n1, h2]
    · intro n; show upd τ (2*i) k (2*n) = upd σ i k n; simp only [upd, n2, h1]
    · intro m; show upd τ (2*i) k (2*m+1) = m+1; simp only [upd, n1, h2, ite_false]
    · have key : ∀ x : Dom A (p 0), q'.sat A.mem (upd v' (2*i) (it A k x.1)) ↔
          q.sat (Col A (p 0)) (upd v i x) := fun x => by
        refine a3 _ _ (fun n => ?_) (fun m => ?_)
        · simp only [upd, n2, h1]; split <;> rfl
        · simp only [upd, n1, h2, ite_false]
      have e1 : ∀ x, upd v' (2*i) x (2*i) = x := fun x => by simp [upd]
      have e2 : ∀ x, upd v' (2*i) x (2*k+1) = p k := fun x => by simp [upd, n1, h2]
      simp only [Fm.sat, e1, e2]
      constructor
      · intro h x; exact (key x).1 (h _ (it_mem H S k x.2))
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := it_surj H S k y hy
        exact (key ⟨x, hx⟩).2 (h _)
end

/-- **Every tier of a model of `H_Z^-` is a model of `NF`** under `x E y ↔ x ∈ F(y)`. -/
theorem isNF_tier (H : IsHZbC A) {q : U} (hq : A.Tier q) : IsNF (Dom A q) (Col A q) := by
  obtain ⟨a0, ha0, hq⟩ := hq
  have B := H.toCore
  obtain ⟨a, p, h0, S⟩ := Seq.exists B ha0
  have e : q = p 0 := by
    obtain ⟨r, _, hr⟩ := B.P_fun.2.2 a0 ha0
    rw [hr q hq, hr (p 0) (h0 ▸ S.tier 0)]
  subst e
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := tier_ne B S 0; exact ⟨⟨x, hx⟩⟩
  · intro x y h
    obtain ⟨u, hu, _⟩ := B.e_fun.2.2 _ (S.mem 0)
    have hx := (mem_succ B S hu _).1 ((F_bij' B S 0).1 _ x.2)
    have hy := (mem_succ B S hu _).1 ((F_bij' B S 0).1 _ y.2)
    have he := e_empty B S hu
    have hh : A.F x.1 = A.F y.1 := by
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · refine B.ext _ _ (.inr hx.1) (.inr hy.1) fun z => ⟨fun hz => ?_, fun hz => ?_⟩
        · exact (h ⟨z, hx.2 z hz⟩).1 hz
        · exact (h ⟨z, hy.2 z hz⟩).2 hz
      · obtain ⟨z, hz⟩ := hx.1
        have := (h ⟨z, hx.2 z hz⟩).1 hz
        exact absurd ⟨z, by rw [← hy]; exact this⟩ he
      · obtain ⟨z, hz⟩ := hy.1
        have := (h ⟨z, hy.2 z hz⟩).2 hz
        exact absurd ⟨z, by rw [← hx]; exact this⟩ he
      · rw [hx, hy]
    exact Subtype.ext ((F_bij' B S 0).2.1 _ _ x.2 y.2 hh)
  · intro φ ⟨σ', hs⟩ v
    obtain ⟨c, hc⟩ := hs.toNat
    have hN := hc c (Int.le_refl _)
    generalize hσ : (fun n => (σ' n + c).toNat) = σ at hN
    obtain ⟨ψ, h1, h2, h3⟩ := translate B S φ σ hN
    let w : Nat → U := fun n => if n % 2 = 0 then it A (σ (n/2)) (v (n/2)).1 else p (n/2)
    have w0 : ∀ n, w (2*n) = it A (σ n) (v n).1 := fun n => by
      have a1 : (2*n) % 2 = 0 := by omega
      have a2 : (2*n) / 2 = n := by omega
      simp only [w, a1, a2, ite_true]
    have w1 : ∀ n, w (2*n+1) = p n := fun n => by
      have a1 : (2*n+1) % 2 ≠ 0 := by omega
      have a2 : (2*n+1) / 2 = n := by omega
      simp only [w, a1, a2, ite_false]
    have hψ : ψ.Stratified := by
      refine ⟨_, Fm.StratN.toInt (h2 (fun n => if n % 2 = 0 then σ (n/2) else n/2+1) ?_ ?_)⟩
      · intro n
        have a1 : (2*n) % 2 = 0 := by omega
        have a2 : (2*n) / 2 = n := by omega
        simp only [a1, a2, ite_true]
      · intro n
        have a1 : (2*n+1) % 2 ≠ 0 := by omega
        have a2 : (2*n+1) / 2 = n := by omega
        simp only [a1, a2, ite_false]
    have hsep := H.sep ψ _ hψ h1 (by show ¬ 0 % 2 = 1; omega) w (fun n _ => by
        by_cases hn : n % 2 = 0
        · simp only [w, hn, ite_true]; exact hier_of B S (it_mem B S _ (v _).2)
        · simp only [w, hn, ite_false]; exact hier_of B S (tier_mem B S _))
      (fun n hn => by
        have hn : ¬ n % 2 = 0 := by have : n % 2 = 1 := hn; omega
        simp only [w, hn, ite_false]; exact ⟨_, S.mem _, S.tier _⟩) (p (σ 0))
    obtain ⟨s, _, hs⟩ := hsep
    obtain ⟨u, hu, _⟩ := B.e_fun.2.2 _ (S.mem (σ 0))
    have ht : ∃ t, A.mem t (p (σ 0 + 1)) ∧ ∀ x, A.mem x t ↔ A.mem x s := by
      by_cases hn : A.NE s
      · exact ⟨s, (mem_succ B S hu _).2 (.inl ⟨hn, fun z hz => ((hs z).1 hz).1⟩), fun _ => Iff.rfl⟩
      · exact ⟨u, (mem_succ B S hu _).2 (.inr rfl), fun x =>
          ⟨fun h => absurd ⟨x, h⟩ (e_empty B S hu), fun h => absurd ⟨x, h⟩ hn⟩⟩
    obtain ⟨t, ht, hts⟩ := ht
    obtain ⟨y, hy, rfl⟩ := it_surj B S _ t ht
    refine ⟨⟨y, hy⟩, fun x => ?_⟩
    refine (col_iff B S (σ 0) x ⟨y, hy⟩).trans ?_
    rw [hts, hs]
    have := h3 (upd v 0 x) (upd w 0 (it A (σ 0) x.1)) (fun n => by
        by_cases hn : n = 0
        · subst hn; simp [upd]
        · have : 2*n ≠ 0 := by omega
          simp only [upd, hn, this, ite_false, w0]) (fun k => by
        have : 2*k+1 ≠ 0 := by omega
        simp only [upd, this, ite_false, w1])
    rw [this]
    exact ⟨fun h => h.2, fun h => ⟨it_mem B S _ x.2, h⟩⟩
end IZ
