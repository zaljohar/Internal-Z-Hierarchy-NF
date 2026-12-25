/-
A set with a shift gives an infinite set with a shift, without the clause on infinity of the starting
theory.  For finite sets the parity of the iterated logarithm is defined by type-level conditions.
It is preserved by `j` and by the passage to singletons, and changed by the passage to the power set.
-/
import InternalZ.Direct.Size
import InternalZ.Direct.Source
namespace IZ.Dir
universe u
variable {M : Type u} {E : M → M → Prop} {S : M → Prop} {j : M → M}

/-- `K` is a parity for the subsets of `A`: it changes from the logarithm of a set to the set. -/
def Gd (E : M → M → Prop) (K A : M) : Prop := (∀ Y, E Y K → ∃ y, E y Y) ∧
  ∀ Z, (∀ q, E q Z → E q A) → (∃ z, E z Z) → ∀ Y, (∀ q, E q Y → E q Z) → Lg E Y Z → (E Z K ↔ ¬ E Y K)
theorem Def.gd [Nonempty M] {Γ i} {k a : Env M Γ → M} (hk : Tm Γ k (i+2)) (ha : Tm Γ a (i+1)) :
    Def E Γ (fun e => Gd E (k e) (a e)) := Def.sub2 (R := Gd E) (by unfold Gd; st) hk ha
macro_rules | `(tactic| st_step) => `(tactic| with_reducible apply Def.gd)

section
variable (h : IsBoffa0 E S j)
include h
omit h in
theorem Gd.sub {K A B : M} (hK : Gd E K A) (hs : ∀ q, E q B → E q A) : Gd E K B :=
  ⟨hK.1, fun Z h1 => hK.2 Z fun q hq => hs q (h1 q hq)⟩
/-- Parity depends on the size only. -/
theorem Gd.agree {K1 K2 B1 B2 : M} (t1 : TF E B1) (t2 : TF E B2) (g1 : Gd E K1 B1) (g2 : Gd E K2 B2) {Y1 Y2 : M}
    (s1 : ∀ q, E q Y1 → E q B1) (s2 : ∀ q, E q Y2 → E q B2) (l1 : Le E Y1 Y2) (l2 : Le E Y2 Y1) :
    E Y1 K1 ↔ E Y2 K2 := by
  haveI := h.ne
  have em : ∀ {A B : M}, Le E A B → (∃ x, E x A) → ∃ x, E x B := fun ⟨_, hf⟩ ⟨x, hx⟩ =>
    let ⟨y, hy⟩ := hf.ex hx; ⟨y, (hf.ty hy).2⟩
  refine Classical.byContradiction fun hn => ?_
  have ne1 : ∃ x, E x Y1 := Classical.byContradiction fun he => hn
    ⟨fun hh => absurd (g1.1 _ hh) he, fun hh => absurd (em l2 (g2.1 _ hh)) he⟩
  obtain ⟨Z1, _, b1, ⟨Z2, b2, b3, b4, b5⟩, b6⟩ := t1.min h (p := fun Y1 => ∃ Y2, (∀ q, E q Y2 → E q B2) ∧ Le E Y1 Y2 ∧
    Le E Y2 Y1 ∧ ¬ (E Y1 K1 ↔ E Y2 K2)) (by st) ⟨Y1, let ⟨x, hx⟩ := ne1; h.nonempty_set _ _ hx, s1, Y2, s2, l1, l2, hn⟩
  have ne1 : ∃ x, E x Z1 := Classical.byContradiction fun he => b5
    ⟨fun hh => absurd (g1.1 _ hh) he, fun hh => absurd (em b4 (g2.1 _ hh)) he⟩
  have ne2 := em b3 ne1
  obtain ⟨z1, hz1⟩ := ne1
  obtain ⟨z2, hz2⟩ := ne2
  obtain ⟨L1, c1, c2, c3⟩ := Lg.ex h (t1.sub b1) hz1
  obtain ⟨L2, _, d2, d3⟩ := Lg.ex h (t2.sub b2) hz2
  have e1 := c3.mono h ((t1.sub b1).sub c2) d3 b3
  have e2 := d3.mono h ((t2.sub b2).sub d2) c3 b4
  have e3 : E L1 K1 ↔ E L2 K2 := Classical.byContradiction fun hh => by
    have := b6 L1 c1 ⟨L2, fun q hq => b2 q (d2 q hq), e1, e2, hh⟩ c2
    subst this; exact c3.1.cantor h (Le.sub h fun _ h => h)
  exact b5 ((g1.2 Z1 b1 ⟨z1, hz1⟩ L1 c2 c3).trans ((not_congr e3).trans (g2.2 Z2 b2 ⟨z2, hz2⟩ L2 d2 d3).symm))
/-- Every finite set has a parity. -/
theorem Gd.ex {A : M} (t : TF E A) : ∃ K, Gd E K A := by
  haveI := h.ne
  obtain ⟨o, _, h0⟩ := h.empty
  have emp : ∀ {A}, (¬ ∃ x, E x A) → ∃ K, Gd E K A := fun he =>
    ⟨o, fun Y hY => absurd hY (h0 Y), fun Z h1 ⟨z, hz⟩ => absurd ⟨z, h1 z hz⟩ he⟩
  refine Classical.byContradiction fun hn => ?_
  have hA : S A := Classical.byContradiction fun hs => hn (emp fun ⟨x, hx⟩ => hs (h.nonempty_set _ _ hx))
  obtain ⟨B, b1, b2, b3, b4⟩ := t.min h (p := fun A => ¬ ∃ K, Gd E K A) (by st) ⟨A, hA, fun _ h => h, hn⟩
  have tB := t.sub b2
  have sm : ∀ Z, S Z → (∀ q, E q Z → E q B) → Z ≠ B → ∃ K, Gd E K Z := fun Z h1 h2 h3 =>
    Classical.byContradiction fun hh => h3 (b4 Z h1 hh h2)
  obtain ⟨P, _, hP⟩ := pw_ex h B
  obtain ⟨K, _, hK⟩ := cmp h 1 (p := fun Y => (∃ y, E y Y) ∧ ((Y ≠ B ∧ ∃ K, Gd E K Y ∧ E Y K) ∨
    (Y = B ∧ ∃ L, (∀ q, E q L → E q B) ∧ Lg E L B ∧ ∃ K, Gd E K L ∧ ¬ E L K))) (by st) P
  refine b3 ⟨K, fun Y hY => ((hK Y).1 hY).2.1, fun Z z1 ⟨z, hz⟩ Y y1 y2 => ?_⟩
  have sZ := h.nonempty_set _ _ hz
  have hZP : E Z P := (hP Z).2 ⟨sZ, z1⟩
  have ne : ∀ {Y Z}, Lg E Y Z → (∀ q, E q Z → E q B) → (∀ q, E q Y → E q Z) → Y ≠ B := fun l h1 _ e =>
    l.1.cantor h (Le.sub h (e ▸ h1))
  have refl : ∀ {A : M}, Le E A A := Le.sub h fun _ h => h
  have hY : ∀ {K'}, Gd E K' Y → (E Y K ↔ E Y K') := fun {K'} g => by
    have tY := tB.sub fun q hq => z1 q (y1 q hq)
    have nB := ne y2 z1 y1
    constructor
    · intro hh
      rcases ((hK Y).1 hh).2.2 with ⟨_, K2, g2, m2⟩ | ⟨e, _⟩
      · exact (Gd.agree h tY tY g2 g (fun _ h => h) (fun _ h => h) refl refl).1 m2
      · exact absurd e nB
    · intro hh
      have hy := g.1 _ hh
      exact (hK Y).2 ⟨(hP Y).2 ⟨let ⟨_, hy⟩ := hy; h.nonempty_set _ _ hy, fun q hq => z1 q (y1 q hq)⟩, hy, .inl ⟨nB, K', g, hh⟩⟩
  by_cases e : Z = B
  · subst e
    have hYK : ∃ K', Gd E K' Y := by
      by_cases hy : ∃ y, E y Y
      · obtain ⟨y, hy⟩ := hy
        exact sm Y (h.nonempty_set _ _ hy) y1 (ne y2 z1 y1)
      · exact emp hy
    obtain ⟨K', g⟩ := hYK
    rw [hY g]
    constructor
    · intro hh
      rcases ((hK Z).1 hh).2.2 with ⟨a, _⟩ | ⟨_, L, l1, l2, K2, g2, m2⟩
      · exact absurd rfl a
      · exact fun m => m2 ((Gd.agree h (tB.sub y1) (tB.sub l1) g g2 (fun _ h => h) (fun _ h => h)
          (y2.mono h (tB.sub y1) l2 refl) (l2.mono h (tB.sub l1) y2 refl)).1 m)
    · exact fun m => (hK Z).2 ⟨hZP, ⟨z, hz⟩, .inr ⟨rfl, Y, y1, y2, K', g, m⟩⟩
  · obtain ⟨K', g⟩ := sm Z sZ z1 e
    have hZ : E Z K ↔ E Z K' := by
      have tZ := tB.sub z1
      constructor
      · intro hh
        rcases ((hK Z).1 hh).2.2 with ⟨_, K2, g2, m2⟩ | ⟨a, _⟩
        · exact (Gd.agree h tZ tZ g2 g (fun _ h => h) (fun _ h => h) refl refl).1 m2
        · exact absurd a e
      · exact fun hh => (hK Z).2 ⟨hZP, ⟨z, hz⟩, .inl ⟨e, K', g, hh⟩⟩
    rw [hY (g.sub y1), hZ]
    exact g.2 Z (fun _ h => h) ⟨z, hz⟩ Y y1 y2

/-! Invariance under `j`. -/
theorem all_j {p : M → Prop} : (∀ x, p x) ↔ ∀ x, p (j x) :=
  ⟨fun H _ => H _, fun H y => by obtain ⟨x, rfl⟩ := h.j_surj y; exact H x⟩
theorem ex_j {p : M → Prop} : (∃ x, p x) ↔ ∃ x, p (j x) :=
  ⟨fun ⟨y, hy⟩ => by obtain ⟨x, rfl⟩ := h.j_surj y; exact ⟨x, hy⟩, fun ⟨x, hx⟩ => ⟨_, hx⟩⟩
theorem sub_j {A B : M} : (∀ q, E q (j A) → E q (j B)) ↔ ∀ q, E q A → E q B :=
  (all_j h).trans (forall_congr' fun q => by rw [h.j_mem, h.j_mem])
theorem eq_j {a b : M} : j a = j b ↔ a = b := ⟨h.j_inj _ _, congrArg j⟩
theorem Le.jj {A B : M} : Le E (j A) (j B) ↔ Le E A B :=
  ⟨fun ⟨_, hf⟩ => let ⟨g, hg, _⟩ := hf.un_j h; ⟨g, hg⟩, fun ⟨_, hf⟩ => ⟨_, hf.do_j h⟩⟩
theorem Cd.jj {R Y s z : M} : Cd E (j R) (j Y) (j s) (j z) ↔ Cd E R Y s z :=
  (all_j h).trans (forall_congr' fun y => by rw [h.j_mem, h.j_mem, srel_j h])
theorem PLe.jj {Y Z : M} : PLe E (j Y) (j Z) ↔ PLe E Y Z := by
  refine (ex_j h).trans (exists_congr fun R => (ex_j h).trans (exists_congr fun D => (all_j h).trans (forall_congr' fun s =>
    imp_congr (sub_j h) ((ex_j h).trans (exists_congr fun z => and_congr ?_ ((all_j h).trans (forall_congr' fun z' => ?_)))))))
  · rw [h.j_mem, h.j_mem, Cd.jj h]
  · rw [h.j_mem, h.j_mem, Cd.jj h, eq_j h]
theorem Lg.jj {Y Z : M} : Lg E (j Y) (j Z) ↔ Lg E Y Z :=
  and_congr (PLe.jj h) ((all_j h).trans (forall_congr' fun Y' => by rw [sub_j h, PLe.jj h, Le.jj h]))
theorem ne_j {A : M} : (∃ x, E x (j A)) ↔ ∃ x, E x A := (ex_j h).trans (exists_congr fun x => h.j_mem _ _)
theorem Gd.jj {K A : M} : Gd E (j K) (j A) ↔ Gd E K A :=
  and_congr ((all_j h).trans (forall_congr' fun Y => by rw [h.j_mem, ne_j h]))
    ((all_j h).trans (forall_congr' fun Z => imp_congr (sub_j h) (imp_congr (ne_j h) ((all_j h).trans (forall_congr' fun Y =>
      imp_congr (sub_j h) (imp_congr (Lg.jj h) (by rw [h.j_mem, h.j_mem])))))))
theorem TF.jj {A : M} : TF E (j A) ↔ TF E A :=
  (all_j h).trans (forall_congr' fun F => imp_congr ((all_j h).trans (forall_congr' fun Y => imp_congr (h.j_mem _ _) (sub_j h)))
    (imp_congr (ne_j h) ((ex_j h).trans (exists_congr fun Y => and_congr (h.j_mem _ _) ((all_j h).trans (forall_congr' fun Z =>
      imp_congr (h.j_mem _ _) (imp_congr (sub_j h) (sub_j h))))))))

/-! Invariance under the passage to singletons. -/
/-- `B` is the set of the singletons of the members of `A`. -/
abbrev Ps (E : M → M → Prop) (A B : M) : Prop := ∀ c, E c B ↔ ∃ a, E a A ∧ Sg E c a
omit h in
theorem Ps.mem {A B a c : M} (hB : Ps E A B) (hc : Sg E c a) : E c B ↔ E a A :=
  (hB c).trans ⟨fun ⟨_, h1, h2⟩ => sg_inj hc h2 ▸ h1, fun h1 => ⟨a, h1, hc⟩⟩
theorem Ps.le {A B A1 B1 : M} (hA : Ps E A A1) (hB : Ps E B B1) (hl : Le E A B) : Le E A1 B1 := by
  haveI := h.ne
  obtain ⟨f, hf⟩ := hl
  obtain ⟨g, hg, _⟩ := emb_of h 1 (R := fun c d => ∃ a b, Sg E c a ∧ Sg E d b ∧ SRel E f a b) (by st) (A := A1) (B := B1)
    (fun c hc => by
      obtain ⟨a, ha, hca⟩ := (hA c).1 hc
      obtain ⟨b, hb⟩ := hf.ex ha
      obtain ⟨d, hd⟩ := sg_ex h b
      exact ⟨d, (hB.mem hd).2 (hf.ty hb).2, a, b, hca, hd, hb⟩)
    (fun c c' d d' _ _ _ _ ⟨a, b, h1, h2, h3⟩ ⟨a', b', h1', h2', h3'⟩ => by
      have := hf.iff h3 h3'
      constructor
      · rintro rfl; have e := this.1 (sg_inj h1 h1'); subst e; exact sg_uniq h h2 h2'
      · rintro rfl; have e := this.2 (sg_inj h2 h2'); subst e; exact sg_uniq h h1 h1')
  exact ⟨g, hg⟩
theorem Ps.ple {Y Z Y1 Z1 : M} (hY : Ps E Y Y1) (hZ : Ps E Z Z1) : PLe E Y1 Z1 ↔ PLe E Y Z := by
  haveI := h.ne
  constructor
  · rintro ⟨R, D, hR⟩
    obtain ⟨R', hR'⟩ := rel_ex h 0 (R := fun z y => ∃ c d, Sg E c z ∧ Sg E d y ∧ SRel E R c d) (by st) Z Y
    obtain ⟨D', _, hD'⟩ := cmp h 0 (p := fun z => ∃ c, Sg E c z ∧ E c D) (by st) Z
    have key : ∀ {z y c d}, Sg E c z → Sg E d y → E z Z → E y Y → (SRel E R' z y ↔ SRel E R c d) := fun {z y c d} h1 h2 h3 h4 =>
      (hR' z y).trans ⟨fun ⟨_, _, c', d', a1, a2, a3⟩ => by rwa [sg_uniq h h1 a1, sg_uniq h h2 a2], fun hh => ⟨h3, h4, c, d, h1, h2, hh⟩⟩
    refine ⟨R', D', fun s hs => ?_⟩
    obtain ⟨t, _, ht⟩ := psg_ex h s
    have ht : Ps E s t := ht
    obtain ⟨c, ⟨c1, c2, c3⟩, c4⟩ := hR t fun q hq => by obtain ⟨a, h1, h2⟩ := (ht q).1 hq; exact (hY.mem h2).2 (hs a h1)
    obtain ⟨z, hz, hcz⟩ := (hZ c).1 c1
    refine ⟨z, ⟨hz, (hD' z).2 ⟨hz, c, hcz, c2⟩, fun y hy => ?_⟩, fun z' hz' d1 d2 => ?_⟩
    · obtain ⟨d, hd⟩ := sg_ex h y
      rw [key hcz hd hz hy, ← c3 d ((hY.mem hd).2 hy), ht.mem hd]
    · obtain ⟨_, c', e1, e2⟩ := (hD' z').1 d1
      have : c' = c := c4 c' ((hZ.mem e1).2 hz') e2 fun d hd => by
        obtain ⟨y, hy, hdy⟩ := (hY d).1 hd
        rw [ht.mem hdy, d2 y hy, key e1 hdy hz' hy]
      subst this; exact sg_inj e1 hcz
  · rintro ⟨R, D, hR⟩
    obtain ⟨R', hR'⟩ := rel_ex h 1 (R := fun c d => ∃ z y, Sg E c z ∧ Sg E d y ∧ SRel E R z y) (by st) Z1 Y1
    obtain ⟨D', _, hD'⟩ := psg_ex h D
    have hD' : Ps E D D' := hD'
    have key : ∀ {z y c d}, Sg E c z → Sg E d y → E z Z → E y Y → (SRel E R' c d ↔ SRel E R z y) := fun {z y c d} h1 h2 h3 h4 =>
      (hR' c d).trans ⟨fun ⟨_, _, c', d', a1, a2, a3⟩ => by rwa [sg_inj h1 a1, sg_inj h2 a2],
        fun hh => ⟨(hZ.mem h1).2 h3, (hY.mem h2).2 h4, z, y, h1, h2, hh⟩⟩
    refine ⟨R', D', fun t ht => ?_⟩
    obtain ⟨s, _, hs⟩ := cmp h 0 (p := fun y => ∃ d, Sg E d y ∧ E d t) (by st) Y
    have hs' : ∀ {d y}, Sg E d y → E y Y → (E y s ↔ E d t) := fun {d y} h1 h2 => (hs y).trans
      ⟨fun ⟨_, d', a1, a2⟩ => by rwa [sg_uniq h h1 a1], fun hh => ⟨h2, d, h1, hh⟩⟩
    obtain ⟨z, ⟨c1, c2, c3⟩, c4⟩ := hR s fun q hq => ((hs q).1 hq).1
    obtain ⟨c, hc⟩ := sg_ex h z
    refine ⟨c, ⟨(hZ.mem hc).2 c1, (hD'.mem hc).2 c2, fun d hd => ?_⟩, fun c' d0 d1 d2 => ?_⟩
    · obtain ⟨y, hy, hdy⟩ := (hY d).1 hd
      rw [← hs' hdy hy, c3 y hy, key hc hdy c1 hy]
    · obtain ⟨z', hz', hcz⟩ := (hZ c').1 d0
      have : z' = z := c4 z' hz' ((hD'.mem hcz).1 d1) fun y hy => by
        obtain ⟨d, hd⟩ := sg_ex h y
        rw [hs' hd hy, d2 d ((hY.mem hd).2 hy), key hcz hd hz' hy]
      subst this; exact sg_uniq h hcz hc
/-- A parity for the set of singletons gives a parity for the set. -/
theorem Gd.un_sg {X A K : M} (hX : S X) (hA : Ps E X A) (hK : Gd E K A) : ∃ K', Gd E K' X ∧ (E X K' ↔ E A K) := by
  haveI := h.ne
  obtain ⟨P, _, hP⟩ := pw_ex h X
  obtain ⟨K', _, hK'⟩ := cmp h 1 (p := fun Y => ∃ Y1, (∀ c, E c Y1 ↔ ∃ a, E a Y ∧ Sg E c a) ∧ E Y1 K) (by st) P
  have psu : ∀ {Y Y1 Y2}, Ps E Y Y1 → Ps E Y Y2 → (∃ y, E y Y) → Y1 = Y2 := fun {Y Y1 Y2} h1 h2 ⟨y, hy⟩ => by
    obtain ⟨c, hc⟩ := sg_ex h y
    exact h.ext _ _ (h.nonempty_set _ _ ((h1.mem hc).2 hy)) (h.nonempty_set _ _ ((h2.mem hc).2 hy)) fun z => (h1 z).trans (h2 z).symm
  have neu : ∀ {Y Y1}, Ps E Y Y1 → E Y1 K → ∃ y, E y Y := fun h1 h2 => by
    obtain ⟨c, hc⟩ := hK.1 _ h2; obtain ⟨a, ha, _⟩ := (h1 c).1 hc; exact ⟨a, ha⟩
  have key : ∀ {Y Y1}, (∀ q, E q Y → E q X) → Ps E Y Y1 → (E Y K' ↔ E Y1 K) := fun {Y Y1} h1 h2 => (hK' Y).trans
    ⟨fun ⟨_, Y2, a1, a2⟩ => by rwa [psu h2 a1 (neu a1 a2)],
      fun hh => ⟨(hP Y).2 ⟨let ⟨_, hy⟩ := neu h2 hh; h.nonempty_set _ _ hy, h1⟩, Y1, h2, hh⟩⟩
  refine ⟨K', ⟨fun Y hY => ?_, fun Z z1 ⟨z, hz⟩ Y y1 y2 => ?_⟩, key (fun _ h => h) hA⟩
  · obtain ⟨_, Y1, a1, a2⟩ := (hK' Y).1 hY; exact neu a1 a2
  · obtain ⟨Z1, _, hZ1⟩ := psg_ex h Z
    obtain ⟨Y1, _, hY1⟩ := psg_ex h Y
    have hZ1 : Ps E Z Z1 := hZ1
    have hY1 : Ps E Y Y1 := hY1
    have up : ∀ {A B A1 B1}, Ps E A A1 → Ps E B B1 → (∀ q, E q A → E q B) → ∀ q, E q A1 → E q B1 := fun h1 h2 hs q hq => by
      obtain ⟨a, ha, hq⟩ := (h1 q).1 hq; exact (h2.mem hq).2 (hs a ha)
    rw [key z1 hZ1, key (fun q hq => z1 q (y1 q hq)) hY1]
    refine hK.2 Z1 (up hZ1 hA z1) ?_ Y1 (up hY1 hZ1 y1) ⟨(hY1.ple h hZ1).2 y2.1, fun W1 w1 w2 => ?_⟩
    · obtain ⟨c, hc⟩ := sg_ex h z; exact ⟨c, (hZ1.mem hc).2 hz⟩
    · obtain ⟨W, _, hW⟩ := cmp h 0 (p := fun y => ∃ d, Sg E d y ∧ E d W1) (by st) Z
      have hW1 : Ps E W W1 := fun c => by
        constructor
        · intro hc
          obtain ⟨a, ha, hca⟩ := (hZ1 c).1 (w1 c hc); exact ⟨a, (hW a).2 ⟨ha, c, hca, hc⟩, hca⟩
        · rintro ⟨a, ha, hca⟩
          obtain ⟨_, d, d1, d2⟩ := (hW a).1 ha; rwa [sg_uniq h hca d1]
      exact hW1.le h hY1 (y2.2 W (fun q hq => ((hW q).1 hq).1) ((hW1.ple h hZ1).1 w2))

/-- No finite set has a shift. -/
theorem Sh.not_fin {X β P A : M} (hs : Sh E S j X β) (hP : ∀ s, E s P ↔ S s ∧ ∀ q, E q s → E q X) (hA : Ps E X A)
    (tX : TF E X) (tP : TF E P) (tA : TF E A) : False := by
  haveI := h.ne
  obtain ⟨o, so, h0⟩ := h.empty
  have neX : ∃ x, E x X := by
    obtain ⟨y, hy, _⟩ := hs.surj o so fun q hq => absurd hq (h0 q)
    exact (ne_j h).1 ⟨y, hy⟩
  have sX : S X := let ⟨_, hx⟩ := neX; h.nonempty_set _ _ hx
  have oP : E o P := (hP o).2 ⟨so, fun q hq => absurd hq (h0 q)⟩
  obtain ⟨KP, gP⟩ := Gd.ex h tP
  obtain ⟨KA, gA⟩ := Gd.ex h tA
  obtain ⟨KX, gX, hKX⟩ := gA.un_sg h sX hA
  have refl : ∀ {A : M}, Le E A A := Le.sub h fun _ h => h
  -- `j(X)` and the power set of `X` have the same parity
  obtain ⟨b, hb, _⟩ := emb_of h 0 (R := SRel E β) (by st) (A := j X) (B := P)
    (fun y hy => by obtain ⟨s, a1, a2, a3⟩ := hs.ex y hy; exact ⟨s, (hP s).2 ⟨a1, a2⟩, (a3 s).2 rfl⟩)
    (fun y y' s s' hy hy' _ _ h1 h2 => ⟨by
      rintro rfl; obtain ⟨t, _, _, h3⟩ := hs.ex y hy; rw [(h3 s).1 h1, (h3 s').1 h2], by
      rintro rfl; exact hs.inj _ _ _ hy hy' h1 h2⟩)
  obtain ⟨b', hb', _⟩ := emb_of h 0 (R := fun s y => SRel E β y s) (by st) (A := P) (B := j X)
    (fun s h1 => hs.surj s ((hP s).1 h1).1 ((hP s).1 h1).2)
    (fun s s' y y' _ _ hy hy' h1 h2 => ⟨by
      rintro rfl; exact hs.inj _ _ _ hy hy' h1 h2, by
      rintro rfl; obtain ⟨t, _, _, h3⟩ := hs.ex y hy; rw [(h3 s).1 h1, (h3 s').1 h2]⟩)
  have e1 := Gd.agree h ((TF.jj h).2 tX) tP ((Gd.jj h).2 gX) gP (fun _ h => h) (fun _ h => h) ⟨b, hb⟩ ⟨b', hb'⟩
  rw [h.j_mem, hKX] at e1
  -- the logarithm of the power set is the set of singletons
  obtain ⟨R, hR⟩ := rel_ex h 1 (R := fun s c => ∃ x, Sg E c x ∧ E x s) (by st) P A
  have key : ∀ {s c x}, E s P → Sg E c x → E x X → (SRel E R s c ↔ E x s) := fun {s c x} h1 h2 h3 => (hR s c).trans
    ⟨fun ⟨_, _, x', a1, a2⟩ => by rwa [sg_inj h2 a1], fun hh => ⟨h1, (hA.mem h2).2 h3, x, h2, hh⟩⟩
  have uq : ∀ s s', E s P → E s' P → (∀ c, E c A → (SRel E R s c ↔ SRel E R s' c)) → s = s' := fun s s' h1 h2 h3 => by
    have k : ∀ x, E x X → (E x s ↔ E x s') := fun x hx => by
      obtain ⟨c, hc⟩ := sg_ex h x
      rw [← key h1 hc hx, ← key h2 hc hx]; exact h3 c ((hA.mem hc).2 hx)
    exact h.ext _ _ ((hP s).1 h1).1 ((hP s').1 h2).1 fun x => ⟨fun hx => (k x (((hP s).1 h1).2 x hx)).1 hx,
      fun hx => (k x (((hP s').1 h2).2 x hx)).2 hx⟩
  have lA : Lg E A P := by
    refine Lg.exact h tA tP ⟨R, P, fun t ht => ?_⟩ uq
    obtain ⟨s, s1, s2⟩ := cmp h 0 (p := fun x => ∃ c, Sg E c x ∧ E c t) (by st) X
    have sP : E s P := (hP s).2 ⟨s1, fun q hq => ((s2 q).1 hq).1⟩
    have cs : Cd E R A t s := fun c hc => by
      obtain ⟨x, hx, hcx⟩ := (hA c).1 hc
      rw [key sP hcx hx, s2]
      exact ⟨fun hh => ⟨hx, c, hcx, hh⟩, fun ⟨_, c', a1, a2⟩ => by rwa [sg_uniq h hcx a1]⟩
    exact ⟨s, ⟨sP, sP, cs⟩, fun s' a1 _ a2 => uq s' s a1 sP fun c hc => (a2 c hc).symm.trans (cs c hc)⟩
  obtain ⟨L, _, l1, l2⟩ := Lg.ex h tP oP
  have e2 := gP.2 P (fun _ h => h) ⟨o, oP⟩ L l1 l2
  have e3 := Gd.agree h tP tA gP gA l1 (fun _ h => h) (l2.mono h (tP.sub l1) lA refl) (lA.mono h tA l2 refl)
  rw [e3] at e2
  exact iff_not_self (e1.trans e2)

/-- One element can be removed from both sides. -/
theorem Le.pred {A A' B B' a b : M} (hA : ∀ x, E x A' ↔ E x A ∨ x = a) (ha : ¬ E a A) (hB : ∀ x, E x B' ↔ E x B ∨ x = b) :
    Le E A' B' → Le E A B := fun ⟨f, hf⟩ => by
  haveI := h.ne
  have haa : E a A' := (hA a).2 (.inr rfl)
  have k : ∀ {x y}, SRel E f x y → y ≠ b → E y B := fun h1 h2 => ((hB _).1 (hf.ty h1).2).resolve_right h2
  have ne : ∀ {x}, E x A → x ≠ a := fun h1 e => ha (e ▸ h1)
  obtain ⟨g, hg, _⟩ := emb_of h 0 (R := fun x y => (SRel E f x y ∧ y ≠ b) ∨ (SRel E f x b ∧ SRel E f a y)) (by st)
    (A := A) (B := B) (fun x hx => by
      obtain ⟨y, hy⟩ := hf.ex ((hA x).2 (.inl hx))
      by_cases e : y = b
      · subst e
        obtain ⟨z, hz⟩ := hf.ex haa
        exact ⟨z, k hz fun e => ne hx ((hf.iff hy hz).2 e.symm), .inr ⟨hy, hz⟩⟩
      · exact ⟨y, k hy e, .inl ⟨hy, e⟩⟩) (fun x x' y y' hx hx' _ _ h1 h2 => by
      rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
      · exact hf.iff h1 h2
      · exact ⟨fun e => absurd ((hf.iff h1 h2).1 e) h1', fun e => absurd ((hf.iff h1 h2').2 e) (ne hx)⟩
      · exact ⟨fun e => absurd ((hf.iff h2 h1).1 e.symm) h2', fun e => absurd ((hf.iff h2 h1').2 e.symm) (ne hx')⟩
      · exact ⟨fun _ => (hf.iff h1' h2').1 rfl, fun _ => (hf.iff h1 h2).2 rfl⟩)
  exact ⟨g, hg⟩
theorem Le.add {A A' B B' a b : M} (hA : ∀ x, E x A' ↔ E x A ∨ x = a) (ha : ¬ E a A) (hB : ∀ x, E x B' ↔ E x B ∨ x = b)
    (hb : ¬ E b B) : Le E A B → Le E A' B' := fun ⟨f, hf⟩ => by
  obtain ⟨g, hg, hg'⟩ := hf.restr h (A' := A) (B' := B') (fun _ h => h) fun a b _ hab => (hB b).2 (.inl (hf.ty hab).2)
  exact hg.ext1 h (fun x => (hA x).1) ha ((hB b).2 (.inr rfl)) fun x hx => hb (hf.ty ((hg' _ _).1 hx).2).2
/-- Finite sets are closed under adding one element. -/
theorem TF.add {Y Y' a : M} (hY : TF E Y) (hY' : ∀ x, E x Y' ↔ E x Y ∨ x = a) : TF E Y' := by
  haveI := h.ne
  by_cases ha : E a Y
  · exact hY.sub fun q hq => ((hY' q).1 hq).elim id fun e => e ▸ ha
  intro F hF ⟨V0, hV0⟩
  obtain ⟨W0, w1, w2⟩ := Dir.cmp h 0 (p := fun q => E q V0) (by st) Y
  have tr : ∀ {V}, E V F → ∀ q, E q V → q = a ∨ E q Y := fun hV q hq => ((hY' q).1 (hF _ hV q hq)).symm
  obtain ⟨W, _, m1, ⟨V, m2, m3⟩, m4⟩ := hY.min h (p := fun W => ∃ V, E V F ∧ ∀ q, E q W ↔ E q Y ∧ E q V) (by st)
    ⟨W0, w1, fun q hq => ((w2 q).1 hq).1, V0, hV0, w2⟩
  have low : ∀ Z, E Z F → (∀ q, E q Z → E q Y → E q V) → ∀ q, E q W → E q Z := fun Z hZ hs q hq => by
    obtain ⟨W', a1, a2⟩ := Dir.cmp h 0 (p := fun q => E q Z) (by st) Y
    have := m4 W' a1 ⟨Z, hZ, a2⟩ fun q hq => (m3 q).2 ⟨((a2 q).1 hq).1, hs q ((a2 q).1 hq).2 ((a2 q).1 hq).1⟩
    subst this; exact ((a2 q).1 hq).2
  by_cases hc : ∃ V', E V' F ∧ ¬ E a V' ∧ ∀ q, E q V' → E q V
  · obtain ⟨V', c1, c2, c3⟩ := hc
    refine ⟨V', c1, fun Z hZ hs q hq => low Z hZ (fun q hq _ => c3 q (hs q hq)) q ((m3 q).2 ⟨?_, c3 q hq⟩)⟩
    exact (tr c1 q hq).resolve_left fun e => c2 (e ▸ hq)
  · refine ⟨V, m2, fun Z hZ hs q hq => ?_⟩
    rcases tr m2 q hq with rfl | hh
    · exact Classical.byContradiction fun hz => hc ⟨Z, hZ, hz, hs⟩
    · exact low Z hZ (fun q hq _ => hs q hq) q ((m3 q).2 ⟨hh, hq⟩)

/-- The second power set of a set that is not finite can be injected into itself without being covered:
the set of the subsets of size `n` goes to that of the subsets of size `n+1`. -/
theorem inf_of_not_tf {Q P R : M} (hQ : ¬ TF E Q) (hP : ∀ s, E s P ↔ S s ∧ ∀ q, E q s → E q Q)
    (hR : ∀ s, E s R ↔ S s ∧ ∀ q, E q s → E q P) : Inf E R := by
  haveI := h.ne
  obtain ⟨o, so, h0⟩ := h.empty
  let T : M → M → Prop := fun Y s => ∀ W, E W s ↔ E W P ∧ Le E W Y ∧ Le E Y W
  have refl : ∀ {A : M}, Le E A A := Le.sub h fun _ h => h
  have Tex : ∀ Y, ∃ s, E s R ∧ T Y s := fun Y => by
    obtain ⟨s, s1, hs⟩ := cmp h 1 (p := fun W => Le E W Y ∧ Le E Y W) (by st) P
    exact ⟨s, (hR s).2 ⟨s1, fun w hw => ((hs w).1 hw).1⟩, hs⟩
  have Ts : ∀ {Y Y' s s'}, S s → S s' → Le E Y Y' → Le E Y' Y → T Y s → T Y' s' → s = s' := fun a1 a2 h1 h2 h3 h4 =>
    h.ext _ _ a1 a2 fun W => (h3 W).trans ((and_congr_right fun _ => ⟨fun ⟨b1, b2⟩ => ⟨b1.trans h h1, h2.trans h b2⟩,
      fun ⟨b1, b2⟩ => ⟨b1.trans h h2, h1.trans h b2⟩⟩).trans (h4 W).symm)
  have Tl : ∀ {Y Y' s}, E Y P → T Y s → T Y' s → Le E Y Y' ∧ Le E Y' Y := fun h1 h2 h3 =>
    ((h3 _).1 ((h2 _).2 ⟨h1, refl, refl⟩)).2
  -- successor of the size of a finite subset
  let N : M → M → Prop := fun s s' => ∃ Y Y' a, (E Y P ∧ TF E Y ∧ T Y s) ∧ (E Y' P ∧ T Y' s') ∧ ¬ E a Y ∧ ∀ x, E x Y' ↔ E x Y ∨ x = a
  let C : M → Prop := fun s => ∃ Y, E Y P ∧ TF E Y ∧ T Y s
  obtain ⟨i, hi⟩ := rel_ex h 2 (R := fun s s' => N s s' ∨ (¬ C s ∧ s' = s)) (by
    show Def E [2,2] (fun e => (∃ Y Y' a, (E Y P ∧ TF E Y ∧ ∀ W, E W e.2.1 ↔ E W P ∧ Le E W Y ∧ Le E Y W) ∧
      (E Y' P ∧ ∀ W, E W e.1 ↔ E W P ∧ Le E W Y' ∧ Le E Y' W) ∧ ¬ E a Y ∧ ∀ x, E x Y' ↔ E x Y ∨ x = a) ∨
      (¬ (∃ Y, E Y P ∧ TF E Y ∧ ∀ W, E W e.2.1 ↔ E W P ∧ Le E W Y ∧ Le E Y W) ∧ e.1 = e.2.1))
    st) R R
  have oP : E o P := (hP o).2 ⟨so, fun q hq => absurd hq (h0 q)⟩
  have to : TF E o := fun F hF ⟨Y, hY⟩ => ⟨Y, hY, fun _ _ _ q hq => absurd (hF Y hY q hq) (h0 q)⟩
  have hC : ∀ {s s'}, N s s' → C s ∧ C s' := fun ⟨Y, Y', a, ⟨a1, a2, a3⟩, ⟨a4, a5⟩, _, a6⟩ => ⟨⟨Y, a1, a2, a3⟩, Y', a4, a2.add h a6, a5⟩
  have sR : ∀ {s}, E s R → S s := fun hs => ((hR _).1 hs).1
  obtain ⟨c, hc, hTc⟩ := Tex o
  refine ⟨i, c, hc, fun s hs => ?_, fun s t s' t' h1 h2 => ?_⟩
  · by_cases hn : C s
    · obtain ⟨Y, y1, y2, y3⟩ := hn
      have : ∃ a, E a Q ∧ ¬ E a Y := Classical.byContradiction fun hh => hQ (y2.sub fun q hq =>
        Classical.byContradiction fun hq' => hh ⟨q, hq, hq'⟩)
      obtain ⟨a, ha, ha'⟩ := this
      obtain ⟨Y', z1, z2⟩ := ins_ex h Y a
      have z3 : E Y' P := (hP Y').2 ⟨z1, fun q hq => ((z2 q).1 hq).elim (((hP Y).1 y1).2 q) fun e => e ▸ ha⟩
      obtain ⟨s', s1, s2⟩ := Tex Y'
      refine ⟨s', s1, ?_, (hi _ _).2 ⟨hs, s1, .inl ⟨Y, Y', a, ⟨y1, y2, y3⟩, ⟨z3, s2⟩, ha', z2⟩⟩⟩
      rintro rfl
      obtain ⟨⟨f, hf⟩, _⟩ := Tl z3 s2 hTc
      obtain ⟨b, hb⟩ := hf.ex ((z2 a).2 (.inr rfl))
      exact h0 b (hf.ty hb).2
    · exact ⟨s, hs, fun e => hn ⟨o, oP, to, e ▸ hTc⟩, (hi _ _).2 ⟨hs, hs, .inr ⟨hn, rfl⟩⟩⟩
  · obtain ⟨r1, r1', h1⟩ := (hi _ _).1 h1
    obtain ⟨r2, r2', h2⟩ := (hi _ _).1 h2
    rcases h1 with h1 | ⟨a1, rfl⟩ <;> rcases h2 with h2 | ⟨b1, rfl⟩
    · obtain ⟨Y, Y', a, ⟨a1, _, a3⟩, ⟨a4, a5⟩, a6, a7⟩ := h1
      obtain ⟨Z, Z', b, ⟨b1, _, b3⟩, ⟨b4, b5⟩, b6, b7⟩ := h2
      constructor
      · rintro rfl
        obtain ⟨c1, c2⟩ := Tl a1 a3 b3
        exact Ts (sR r1') (sR r2') (Le.add h a7 a6 b7 b6 c1) (Le.add h b7 b6 a7 a6 c2) a5 b5
      · rintro rfl
        obtain ⟨c1, c2⟩ := Tl a4 a5 b5
        exact Ts (sR r1) (sR r2) (Le.pred h a7 a6 b7 c1) (Le.pred h b7 b6 a7 c2) a3 b3
    · exact ⟨by rintro rfl; exact absurd (hC h1).1 b1, by rintro rfl; exact absurd (hC h1).2 b1⟩
    · exact ⟨by rintro rfl; exact absurd (hC h2).1 a1, by rintro rfl; exact absurd (hC h2).2 a1⟩
    · exact Iff.rfl

/-- **Infinity follows from the shift.**  If some set has a shift, then some infinite set has a shift. -/
theorem Sh.inf {X β : M} (hs : Sh E S j X β) : ∃ X' β', Sh E S j X' β' ∧ Inf E X' := by
  have key : ∀ {Q β}, Sh E S j Q β → ¬ TF E Q → ∃ X' β', Sh E S j X' β' ∧ Inf E X' := fun {Q β} hs hQ => by
    obtain ⟨P, _, hP⟩ := pw_ex h Q
    obtain ⟨R, _, hR⟩ := pw_ex h P
    obtain ⟨_, s1⟩ := hs.pw h hP
    obtain ⟨β', s2⟩ := s1.pw h hR
    exact ⟨R, β', s2, inf_of_not_tf h hQ hP hR⟩
  obtain ⟨P, _, hP⟩ := pw_ex h X
  obtain ⟨A, _, hA⟩ := psg_ex h X
  obtain ⟨_, s1⟩ := hs.pw h hP
  obtain ⟨_, s2⟩ := hs.sg h hA
  by_cases t1 : TF E X
  · by_cases t2 : TF E P
    · by_cases t3 : TF E A
      · exact (hs.not_fin h hP hA t1 t2 t3).elim
      · exact key s2 t3
    · exact key s1 t2
  · exact key hs t1
/-- The construction of the integer-indexed hierarchy without the clause on infinity. -/
theorem sh_to_hza {X β : M} (hs : Sh E S j X β) : ∃ (U : Type u) (A : Str U), IsHZA A := by
  obtain ⟨_, _, s, i, c, i1, i2, i3⟩ := hs.inf h
  obtain ⟨F⟩ := fr_ex h s i1 i2 i3
  exact ⟨_, _, F.isHZA⟩
end
end IZ.Dir
