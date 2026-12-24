/-
The shift `F` in the model built from `NF`: its restriction to each tier is a set, and
`F` itself is a set if and only if Rosser's Axiom of Counting holds.
-/
import InternalZ.Model
namespace IZ
universe u
variable {K : Type u} [M : NFM K]

/-- A stratified homogeneous relation is given by a set of pairs of the new structure. -/
theorem relS (i : Nat) {R : K → K → Prop} (h : D [i+9, i+9] (fun e => R e.2.1 e.1)) :
    ∃ f, ∀ x y, (str K).App f x y ↔ R x y := by
  have h' : D [i+9, i+9, i+11] (fun e => R e.2.1 e.1) := Def.wk2 _ h
  have hd : D [i+11] (fun e : Env K [i+11] => ∃ x y, R x y ∧ OP e.1 x y) :=
    Def.ex (i+9) (q := fun x (e : Env K [i+11]) => ∃ y, R x y ∧ OP e.1 x y)
      (Def.ex (i+9) (q := fun y (e : Env K [i+9, i+11]) => R e.1 y ∧ OP e.2.1 e.1 y)
        (Def.and h' (Def.opF Fn.v2 Fn.v1 Fn.v0)))
  obtain ⟨f, _, hf⟩ := compS (i+11) (p := fun p => ∃ x y, R x y ∧ OP p x y) hd
  refine ⟨f, fun x y => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨p, hp, ho⟩
    obtain ⟨x', y', h, ho'⟩ := (hf p).1 hp
    obtain ⟨rfl, rfl⟩ := op_inj ho ho'
    exact h
  · obtain ⟨p, hp⟩ := op_ex x y
    exact ⟨p, (hf p).2 ⟨x, y, h, hp⟩, hp⟩

/-- For each index `a`, the restriction of `F` to `P(a)` is a set. -/
theorem F_restr {a p : K} (h : (str K).App PP a p) :
    ∃ f, ∀ x y, (str K).App f x y ↔ memS x p ∧ y = FF x := by
  obtain ⟨z, z', hz, _, rfl⟩ := app_P.1 h
  obtain ⟨f, hf⟩ := relS (K := K) 0 (R := fun x y => ∃ t, x = tt t z ∧ y = tt t z') (by strat)
  refine ⟨f, fun x y => (hf x y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨t, rfl, rfl⟩; exact ⟨mem_tau.2 ⟨t, rfl⟩, (FF_tt hz).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨t, rfl⟩ := mem_tau.1 h
    exact ⟨t, rfl, FF_tt hz⟩

/-- Any two tiers of the model are equinumerous, by a bijection that is a set of the model. -/
theorem tiers_equinumerous {a b p q : K} (h : (str K).App PP a p) (h' : (str K).App PP b q) :
    ∃ f, (∀ x y, (str K).App f x y → memS x p ∧ memS y q) ∧
      (∀ x, memS x p → ∃ y, (str K).App f x y ∧ ∀ y', (str K).App f x y' → y' = y) ∧
      ∀ y, memS y q → ∃ x, (str K).App f x y ∧ ∀ x', (str K).App f x' y → x' = x := by
  obtain ⟨z, _, _, _, rfl⟩ := app_P.1 h
  obtain ⟨w, _, _, _, rfl⟩ := app_P.1 h'
  obtain ⟨f, hf⟩ := relS (K := K) 0 (R := fun x y => ∃ t, x = tt t z ∧ y = tt t w) (by strat)
  refine ⟨f, fun x y hh => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨t, rfl, rfl⟩ := (hf x y).1 hh; exact ⟨mem_tau.2 ⟨t, rfl⟩, mem_tau.2 ⟨t, rfl⟩⟩
  · obtain ⟨t, rfl⟩ := mem_tau.1 hx
    refine ⟨tt t w, (hf _ _).2 ⟨t, rfl, rfl⟩, fun y' hh => ?_⟩
    obtain ⟨t', e, rfl⟩ := (hf _ _).1 hh; rw [(tt_inj e).1]
  · obtain ⟨t, rfl⟩ := mem_tau.1 hy
    refine ⟨tt t z, (hf _ _).2 ⟨t, rfl, rfl⟩, fun y' hh => ?_⟩
    obtain ⟨t', rfl, e⟩ := (hf _ _).1 hh; rw [(tt_inj e).1]

/-- Rosser's Axiom of Counting, in the form `T n = n` for all natural numbers `n`. -/
def Counting (K : Type u) [NFM K] : Prop := ∀ n : K, n ε NN → T n = n

/-- `z' = z + 1` on the integers. -/
def Pl (z z' : K) : Prop := ∃ n, n ε NN ∧
  ((z = pos n ∧ z' = pos (suc n)) ∨ (z = neg zero ∧ z' = pos zero) ∨
   (z = neg (suc n) ∧ z' = neg n))

/-- `F` is a set of the model if and only if the Axiom of Counting holds. -/
theorem F_set_iff : (∃ f, ∀ x y, (str K).App f x y ↔ y = FF x) ↔ Counting K := by
  constructor
  · rintro ⟨f, hf⟩ n hn
    have key : ∀ n : K, n ε NN → ((str K).App f (tt emp (pos n)) (tt emp (pos (suc n))) ↔ T n = n) :=
      fun n hn => by
        rw [hf, FF_tt ⟨n, hn, .inl ⟨rfl, rfl⟩⟩]
        constructor
        · intro e; exact (suc_inj_nn hn (T_nn hn) (pos_inj (tt_inj e).2)).symm
        · intro e; rw [e]
    refine (key n hn).1 (ind 5 (p := fun n => (str K).App f (tt emp (pos n)) (tt emp (pos (suc n)))) ?_
      ((key _ nn_zero).2 T_zero) (fun m hm ih => ?_) hn)
    · show D [5] (fun e => ∃ p, memS p f ∧ OP p (tt emp (pos e.1)) (tt emp (pos (suc e.1))))
      strat
    · rw [key _ (nn_suc hm), T_suc' hm, (key m hm).1 ih]
  · intro hc
    have hp : ∀ z z' : K, Pl z z' ↔ Sr z z' := fun z z' => by
      refine exists_congr fun n => and_congr_right fun hn => ?_
      rw [hc n hn]
    have hd : D [9, 9] (fun e : Env K [9, 9] =>
        (∃ t z z', Pl z z' ∧ e.2.1 = tt t z ∧ e.1 = tt t z') ∨
        (¬ (∃ t z, ZZ z ∧ e.2.1 = tt t z) ∧ e.1 = e.2.1)) := by
      unfold Pl; strat
    obtain ⟨f, hf⟩ := relS (K := K) 0 (R := fun x y =>
      (∃ t z z', Pl z z' ∧ x = tt t z ∧ y = tt t z') ∨ (¬ (∃ t z, ZZ z ∧ x = tt t z) ∧ y = x)) hd
    refine ⟨f, fun x y => (hf x y).trans ?_⟩
    by_cases h : ∃ t z, ZZ z ∧ x = tt t z
    · obtain ⟨t, z, hz, rfl⟩ := h
      obtain ⟨z', hz'⟩ := sr_ex hz
      rw [FF_tt hz']
      constructor
      · rintro (⟨t', w, w', h1, e, rfl⟩ | ⟨h, _⟩)
        · obtain ⟨rfl, rfl⟩ := tt_inj e
          rw [sr_fun ((hp _ _).1 h1) hz']
        · exact absurd ⟨t, z, hz, rfl⟩ h
      · rintro rfl; exact .inl ⟨t, z, z', (hp _ _).2 hz', rfl, rfl⟩
    · have : FF x = x := by
        unfold FF; rw [dite_eq_right]
        rintro ⟨t, z, z', h1, rfl⟩; exact h ⟨t, z, (sr_zz h1).1, rfl⟩
      rw [this]
      constructor
      · rintro (⟨t', w, w', h1, rfl, _⟩ | ⟨_, h⟩)
        · exact absurd ⟨t', w, (sr_zz ((hp _ _).1 h1)).1, rfl⟩ h
        · exact h
      · exact fun e => .inr ⟨h, e⟩
end IZ
