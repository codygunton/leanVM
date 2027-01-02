import Csl2.Pool.Proof

/-!
# Every move keeps the site's invariant
-/

namespace Csl2.Pool

open ProverAsm.Threads

variable {S : Site} {V : Mem}

/-- The invariant's phases, on the components of a state. -/
def Ph (S : Site) (V : Mem) (pD : Nat) (rD : Regs) (pW : Nat) (rW : Regs) (cl : Option Bool)
    (b0 b1 : List (List Ent)) (m : Mem) : Prop :=
  (Pre0 S V pD pW rW b0 b1 m ∧ cl = none) ∨ Pub S V pD rD pW rW cl b0 b1 m

/-! ## Fenced buffers -/

theorem hasMarker_append {s : List (List Ent)} (c : List (List Ent)) (h : HasMarker s) : HasMarker (s ++ c) := by
  obtain ⟨g, hg, f, hf, hm⟩ := h; exact ⟨g, List.mem_append_left _ hg, f, hf, hm⟩

theorem fenced_append : ∀ (b : List (List Ent)) (es : List Ent), Fenced b → (∀ a ∈ es, ¬ Unf a) →
    Fenced (b ++ [es])
  | [], _, _, h => ⟨fun ⟨a, ha, hu⟩ => absurd hu (h a ha), trivial⟩
  | _ :: s, es, ⟨h1, h2⟩, h => ⟨fun hu => hasMarker_append _ (h1 hu), fenced_append s es h2 h⟩

theorem fenced_addG {b : List (List Ent)} {es : List Ent} (hb : Fenced b) (h : ∀ a ∈ es, ¬ Unf a) :
    Fenced (addG b es) := by
  unfold addG; split; exact hb; exact fenced_append b es hb h

/-- A prefix whose markers are all its own is fenced by itself. -/
theorem fenced_prefix : ∀ (b c : List (List Ent)), Fenced (b ++ c) → ¬ HasMarker c → Fenced b
  | [], _, _, _ => trivial
  | g :: s, c, ⟨h1, h2⟩, hc => ⟨fun hu => by
      obtain ⟨g', hg', f, hf, hm⟩ := h1 hu
      rcases List.mem_append.mp hg' with hg' | hg'
      · exact ⟨g', hg', f, hf, hm⟩
      · exact absurd ⟨g', hg', f, hf, hm⟩ hc, fenced_prefix s c h2 hc⟩

/-- **The handover at the flag's flush, with streaming stores**: a plain entry lands after a fenced buffer only when
no entry of it is left. -/
theorem fenced_pass {e : Ent} (he : e.nt = false) : ∀ (b : List (List Ent)), Fenced b →
    (∀ a ∈ b.flatten, Ent.Pass a e) → b.flatten = []
  | [], _, _ => rfl
  | g :: s, ⟨h1, h2⟩, hp => by
    have hs : s.flatten = [] := fenced_pass he s h2 (fun a ha => hp a (by simp; exact .inr (List.mem_flatten.mp ha)))
    have hg : g = [] := by
      rcases g with _ | ⟨a, g⟩
      · rfl
      · exfalso
        have hpa := hp a (by simp)
        obtain ⟨g', hg', f, hf, hm⟩ := h1 ⟨a, List.mem_cons_self, plain_first he hpa, hpa.1⟩
        have hpf := hp f (List.mem_flatten.mpr ⟨g', List.mem_cons_of_mem _ hg', hf⟩)
        exact absurd (hm.1.symm.trans hpf.1) (by decide)
    simp [hg, hs]

theorem not_unf_of_plain {a : Ent} (h : a.nt = false) : ¬ Unf a := fun hu => by rw [hu.1] at h; cases h

/-! ## The claim's run -/

theorem seqRun_snoc {x : Nat × Regs × Mem} : ∀ {pc : Nat} {r : Regs} {m : Mem}, SeqRun S x (pc, r, m) →
    S.c0 ≤ pc → pc < S.c1 →
    SeqRun S x ((S.step pc r m).1, (S.step pc r m).2.1, (S.step pc r m).2.2.foldl Ent.apply m) := by
  intro pc r m h
  generalize hy : (pc, r, m) = y at h
  induction h generalizing pc r m with
  | refl x =>
    subst hy; intro h1 h2
    exact .step h1 h2 (.refl _)
  | step h1 h2 _ ih =>
    intro h3 h4
    exact .step h1 h2 (ih hy h3 h4)

theorem claimAt_agree {pc : Nat} {r : Regs} {v v' : Mem} (h : ClaimAt S V pc r v) (ha : Agree S.X v' v) :
    ClaimAt S V pc r v' := by
  obtain ⟨r0, m1, hr, hm⟩ := h
  exact ⟨r0, m1, hr, fun a hx => (ha a hx).trans (hm a hx)⟩

theorem claimAt_step (hS : S.Ok) {pc : Nat} {r : Regs} {v : Mem} (h : ClaimAt S V pc r v) (h1 : S.c0 ≤ pc)
    (h2 : pc < S.c1) :
    ClaimAt S V (S.step pc r v).1 (S.step pc r v).2.1 ((S.step pc r v).2.2.foldl Ent.apply v) := by
  obtain ⟨r0, m1, hr, hm⟩ := h
  have he := hS.reads pc r v m1 hm
  refine ⟨r0, (S.step pc r m1).2.2.foldl Ent.apply m1, ?_, ?_⟩
  · rw [he]; exact seqRun_snoc hr h1 h2
  · rw [he]; exact agree_foldl _ hm

theorem claimAt_post (hS : S.Ok) (hV : S.Pre V) {r : Regs} {v : Mem} (h : ClaimAt S V S.c1 r v) : S.Post v := by
  obtain ⟨r0, m1, hr, hm⟩ := h
  exact hS.postX _ _ (fun a hx => (hm a hx).symm) (hS.triple r0 V hV r m1 hr)

/-! ## Words and bytes -/

theorem agree_symm {X : Addr → Prop} {m m' : Mem} (h : Agree X m m') : Agree X m' m := fun a ha => (h a ha).symm

theorem agree_trans {X : Addr → Prop} {m m' m'' : Mem} (h : Agree X m m') (h' : Agree X m' m'') :
    Agree X m m'' := fun a ha => (h a ha).trans (h' a ha)

/-- A write of one pool word leaves the claim's bytes of any view. -/
theorem agree_word (hS : S.Ok) {w : Addr} (hw : S.W w) (m : Mem) (v : UInt8) (b : List (List Ent)) :
    Agree S.X (vw (Ent.apply m ⟨[(w, some v)], false, false⟩) b) (vw m b) := by
  intro q hq
  apply view_pt
  apply apply_ne
  have := hS.apart q hq
  rcases hw with rfl | rfl | rfl | rfl <;> simp_all [eq_comm]

theorem frame_word {w : Addr} (hw : S.W w) {m : Mem} (v : UInt8)
    (h : ∀ q, ¬ S.X q → ¬ S.W q → m q = V q) :
    ∀ q, ¬ S.X q → ¬ S.W q → Ent.apply m ⟨[(w, some v)], false, false⟩ q = V q := by
  intro q hq hq'
  rw [apply_ne m v (fun h' : w = q => hq' (h' ▸ hw))]
  exact h q hq hq'

theorem get_word_ne {w q : Addr} (m : Mem) (v : UInt8) (h : w ≠ q) :
    get (Ent.apply m ⟨[(w, some v)], false, false⟩) q = get m q := get_apply_ne m v h

theorem not_wr_of_W (hS : S.Ok) {q : Addr} (hq : S.W q) : ¬ S.wr q := fun h => by
  have := hS.apart q (.inr h)
  rcases hq with rfl | rfl | rfl | rfl <;> simp_all

theorem get_vw_W (hS : S.Ok) {b : List (List Ent)} (hb : OnWr S b) {q : Addr} (hq : S.W q) (m : Mem) :
    get (vw m b) q = get m q := by
  unfold get; rw [word_off hb (not_wr_of_W hS hq)]

theorem W_ctr : S.W S.ctr := .inl rfl
theorem W_exi : S.W S.exi := .inr (.inl rfl)
theorem W_ent : S.W S.ent := .inr (.inr (.inl rfl))
theorem W_gen : S.W S.gen := .inr (.inr (.inr rfl))

theorem inCC_ge (hS : S.Ok) {pc : Nat} (h : inCC S pc) : 20 ≤ pc := Nat.le_trans hS.c0 h.1

theorem cnt_true {p : Prop} [Decidable p] (h : p) : cnt p = 1 := by simp [cnt, h]
theorem cnt_false {p : Prop} [Decidable p] (h : ¬ p) : cnt p = 0 := by simp [cnt, h]

/-! ## Rebuilding the invariant after one thread's step -/

/-- **Thread 0 moved** (memory as it was): the facts about the worker carry over. -/
theorem pub_d {pD pD' pW : Nat} {rD rD' rW : Regs} {cl : Option Bool} {b0 b0' b1 : List (List Ent)} {m : Mem}
    (hP : Pub S V pD rD pW rW cl b0 b1 m) (hpD : (3 ≤ pD' ∧ pD' ≤ 9) ∨ inCC S pD') (wr0 : OnWr S b0')
    (d0 : DisjG b0') (e0 : b0'.flatten = [] ∨ (cl = some false ∧ (inCC S pD' ∨ pD' = 6)))
    (h5 : 5 ≤ pD' ↔ 5 ≤ pD) (h7 : (7 ≤ pD' ∧ pD' ≤ 9) ↔ (7 ≤ pD ∧ pD ≤ 9))
    (rd5 : pD' = 5 → (rD' 0 = 0 ↔ cl = some false)) (dC : inCC S pD' → cl = some false)
    (xD : cl = some false → (pD' = 5 → Agree S.X m V) ∧ (inCC S pD' → ClaimAt S V pD' rD' (vw m b0')) ∧
      (6 ≤ pD' ∧ pD' ≤ 9 → S.Post (vw m b0')))
    (j : 7 ≤ pD' ∧ pD' ≤ 9 → rD' 1 = cnt (Wj pW rW))
    (r2 : (pD' = 8 ∨ pD' = 9) → rD' 2 = 0 ∨ (rD' 2 = 1 ∧ pW = 8))
    (r9 : pD' = 9 → rD' 2 = rD' 1 &&& 0x7f) (b0n : 7 ≤ pD' ∧ pD' ≤ 9 → b0' = []) :
    Pub S V pD' rD' pW rW cl b0' b1 m where
  hpD := hpD
  hpW := hP.hpW
  wr0 := wr0
  wr1 := hP.wr1
  d0 := d0
  d1 := hP.d1
  e0 := e0
  e1 := hP.e1
  ctr := by rw [hP.ctr]; simp only [cnt, h5]
  exi := hP.exi
  ent := by rw [hP.ent]; simp only [h7]
  w1 := hP.w1
  w23 := hP.w23
  clN := by rw [hP.clN, h5]
  clD := fun h => h5.mpr (hP.clD h)
  clW := hP.clW
  rd5 := rd5
  rw6 := hP.rw6
  dC := dC
  wC := hP.wC
  xN := hP.xN
  xD := xD
  xW := hP.xW
  j := j
  r2 := r2
  r9 := r9
  b8 := hP.b8
  n1 := hP.n1
  w4 := hP.w4
  b0n := b0n
  frame := hP.frame

/-- **The worker moved** (memory as it was): the facts about thread 0 carry over. -/
theorem pub_w {pD pW pW' : Nat} {rD rW rW' : Regs} {cl : Option Bool} {b0 b1 b1' : List (List Ent)} {m : Mem}
    (hP : Pub S V pD rD pW rW cl b0 b1 m) (hpW : pW' ≤ 8 ∨ inCC S pW') (wr1 : OnWr S b1') (d1 : DisjG b1')
    (e1 : b1'.flatten = [] ∨ (cl = some true ∧ (inCC S pW' ∨ pW' = 7)))
    (h6 : 6 ≤ pW' ↔ 6 ≤ pW) (h8 : pW' = 8 ↔ pW = 8) (hj : Wj pW' rW' ↔ Wj pW rW)
    (w1 : pW' = 1 → rW' 0 = 0 ∨ rW' 0 &&& 0x80 ≠ 0)
    (w23 : (pW' = 2 ∨ pW' = 3) → rW' 0 = 0 ∧ (pW' = 3 → rW' 1 = 1))
    (rw6 : pW' = 6 → (rW' 3 = 0 ↔ cl = some true)) (wC : inCC S pW' → cl = some true)
    (xW : cl = some true → (pW' = 6 → Agree S.X m V) ∧ (inCC S pW' → ClaimAt S V pW' rW' (vw m b1')) ∧
      (pW' = 7 → S.Post (vw m b1')) ∧ (pW' = 8 → S.Post m))
    (b8 : pW' = 8 → b1' = []) (n1 : cl ≠ some true → b1' = []) (w4 : pW' = 4 → rW' 2 = 0 ∨ rW' 2 = 1) :
    Pub S V pD rD pW' rW' cl b0 b1' m where
  hpD := hP.hpD
  hpW := hpW
  wr0 := hP.wr0
  wr1 := wr1
  d0 := hP.d0
  d1 := d1
  e0 := hP.e0
  e1 := e1
  ctr := by rw [hP.ctr]; simp only [cnt, h6]
  exi := by rw [hP.exi]; simp only [cnt, h8]
  ent := by rw [hP.ent]; simp only [cnt, hj]
  w1 := w1
  w23 := w23
  clN := by rw [hP.clN, h6]
  clD := hP.clD
  clW := fun h => h6.mpr (hP.clW h)
  rd5 := hP.rd5
  rw6 := rw6
  dC := hP.dC
  wC := wC
  xN := hP.xN
  xD := hP.xD
  xW := xW
  j := fun h => by rw [hP.j h]; simp only [cnt, hj]
  r2 := fun h => by rcases hP.r2 h with h' | h'; exact .inl h'; exact .inr ⟨h'.1, h8.mpr h'.2⟩
  r9 := hP.r9
  b8 := b8
  n1 := n1
  w4 := w4
  b0n := hP.b0n
  frame := hP.frame

/-! ## Thread 0's plain steps -/

/-- An opening store of `0` to the word `w` keeps `Pre0`. -/
theorem pre0_st (hS : S.Ok) {pD pW : Nat} {rW : Regs} {b0 b1 : List (List Ent)} {m : Mem}
    (hP : Pre0 S V pD pW rW b0 b1 m) (hpD : pD ≤ 2) {w : Addr} (hw : w = S.ctr ∨ w = S.exi ∨ w = S.ent)
    (hnoE : pD + 1 ≤ 2 → w ≠ S.ent) (hlast : pD + 1 = 3 → w = S.ent)
    (hvctr : 1 ≤ pD + 1 → get (Ent.apply (vw m b0) ⟨[(w, some 0)], false, false⟩) S.ctr = 0)
    (hvexi : 2 ≤ pD + 1 → get (Ent.apply (vw m b0) ⟨[(w, some 0)], false, false⟩) S.exi = 0) :
    Pre0 S V (pD + 1) pW rW (addG b0 [⟨[(w, some 0)], false, false⟩]) b1 m := by
  have hW : S.W w := by rcases hw with h | h | h <;> simp [Site.W, h]
  have ha : addG b0 [⟨[(w, some 0)], false, false⟩] = b0 ++ [[⟨[(w, some 0)], false, false⟩]] := rfl
  exact {
    hpD := by omega
    closed := hP.closed
    hpW := hP.hpW
    w1 := hP.w1
    b1 := hP.b1
    fenced := fenced_addG hP.fenced (by simp [Unf])
    onXW := fun e he x hx => by
      rw [addG_flatten] at he
      rcases List.mem_append.mp he with he | he
      · exact hP.onXW e he x hx
      · simp at he; subst he; simp at hx; subst hx; exact .inr hw
    d0 := addG_disj hP.d0 (List.pairwise_singleton _ _)
    noE := fun h e he ⟨x, hx, hxe⟩ => by
      rw [addG_flatten] at he
      rcases List.mem_append.mp he with he | he
      · exact hP.noE hpD e he ⟨x, hx, hxe⟩
      · simp at he; subst he; simp at hx; subst hx; exact hnoE h hxe
    last := fun h => ⟨b0, [], by rw [ha, hlast h]; rfl, rfl, hP.noE hpD⟩
    view := by
      rw [addG_vw]
      intro q hq
      simp only [List.foldl_cons, List.foldl_nil]
      rw [apply_ne _ _ (fun h' : w = q => by
        have := hS.apart q hq; rcases hw with rfl | rfl | rfl <;> simp_all)]
      exact hP.view q hq
    vctr := fun h => by rw [addG_vw]; exact hvctr h
    vexi := fun h => by rw [addG_vw]; exact hvexi h
    frame := hP.frame }

theorem next_st {w : Bool} {pc : Nat} {r : Regs} {m : Mem} {a : Addr} {v : UInt8} (h : prog S w pc = .st a v) :
    next S ⟨w, pc, r⟩ m = (⟨w, pc + 1, r⟩, [⟨[(a, some v)], false, false⟩]) := by simp [next, h]

theorem next_ld {w : Bool} {pc : Nat} {r : Regs} {m : Mem} {k : Nat} {a : Addr} (h : prog S w pc = .ld k a) :
    next S ⟨w, pc, r⟩ m = (⟨w, pc + 1, setR r k (get m a)⟩, []) := by simp [next, h]

theorem next_br {w : Bool} {pc : Nat} {r : Regs} {m : Mem} {c : Regs → Bool} {t : Nat} (h : prog S w pc = .br c t) :
    next S ⟨w, pc, r⟩ m = (⟨w, if c r then t else pc + 1, r⟩, []) := by simp [next, h]

theorem next_op {w : Bool} {pc : Nat} {r : Regs} {m : Mem} {k : Nat} {f : Regs → UInt8} (h : prog S w pc = .op k f) :
    next S ⟨w, pc, r⟩ m = (⟨w, pc + 1, setR r k (f r)⟩, []) := by simp [next, h]

theorem next_cl {w : Bool} {pc : Nat} {r : Regs} {m : Mem} (h : prog S w pc = .cl) :
    next S ⟨w, pc, r⟩ m = (⟨w, (S.step pc r m).1, (S.step pc r m).2.1⟩, (S.step pc r m).2.2) := by simp [next, h]

theorem dP (hS : S.Ok) {pc : Nat} (h : pc < 20) : prog S false pc = dlo S pc := by
  simp [prog, dprog_lo hS h]

theorem wP (hS : S.Ok) {pc : Nat} (h : pc < 20) : prog S true pc = wlo S pc := by
  simp [prog, wprog_lo hS h]

/-- **Thread 0's plain step keeps the invariant.** -/
theorem d_exec (hS : S.Ok) (hV : S.Pre V) {pD pW : Nat} {rD rW : Regs} {cl : Option Bool}
    {b0 b1 : List (List Ent)} {m : Mem} (hP : Ph S V pD rD pW rW cl b0 b1 m)
    (hl : (prog S false pD).locked = false) (hh : (prog S false pD).isHalt = false) :
    ∃ cl', Ph S V (next S ⟨false, pD, rD⟩ (vw m b0)).1.pc (next S ⟨false, pD, rD⟩ (vw m b0)).1.r pW rW cl'
      (addG b0 (next S ⟨false, pD, rD⟩ (vw m b0)).2) b1 m := by
  rcases hP with ⟨hP, rfl⟩ | hP
  · have hc := hS.ce; have hn := hS.cn; have he := hS.en
    rcases (show pD = 0 ∨ pD = 1 ∨ pD = 2 ∨ pD = 3 by have := hP.hpD; omega) with rfl | rfl | rfl | rfl
    · rw [next_st (by rw [dP hS (by omega)]; rfl)]
      exact ⟨none, .inl ⟨pre0_st hS hP (by omega) (.inl rfl) (fun _ => hn) (by omega)
        (fun _ => get_apply_eq _ _ _) (by omega), rfl⟩⟩
    · rw [next_st (by rw [dP hS (by omega)]; rfl)]
      exact ⟨none, .inl ⟨pre0_st hS hP (by omega) (.inr (.inl rfl)) (fun _ => he) (by omega)
        (fun _ => by rw [get_word_ne _ _ (Ne.symm hc)]; exact hP.vctr (by omega))
        (fun _ => get_apply_eq _ _ _), rfl⟩⟩
    · rw [next_st (by rw [dP hS (by omega)]; rfl)]
      exact ⟨none, .inl ⟨pre0_st hS hP (by omega) (.inr (.inr rfl)) (by omega) (fun _ => rfl)
        (fun _ => by rw [get_word_ne _ _ (Ne.symm hn)]; exact hP.vctr (by omega))
        (fun _ => by rw [get_word_ne _ _ (Ne.symm he)]; exact hP.vexi (by omega)), rfl⟩⟩
    · rw [dP hS (by omega)] at hl; simp [dlo, Instr.locked] at hl
  · refine ⟨cl, .inr ?_⟩
    have e0' : b0.flatten = [] ∨ (cl = some false ∧ (inCC S pD ∨ pD = 6)) := hP.e0
    by_cases hc : S.c0 ≤ pD ∧ pD < S.c1
    · -- a step of the claim
      have hcl := hP.dC ⟨hc.1, Nat.le_of_lt hc.2⟩
      rw [next_cl (prog_cl hc)]
      have hst := hS.stays pD rD (vw m b0) hc.1 hc.2
      have h20 := hS.c0
      simp only
      refine pub_d hP (.inr hst) (addG_wr hP.wr0 (hS.writes _ _ _)) (addG_disj hP.d0 (hS.disj _ _ _))
        (.inr ⟨hcl, .inl hst⟩) (by omega) (by omega) (by omega) (fun _ => hcl) (fun _ => ⟨by omega, fun _ => ?_,
        by omega⟩) (by omega) (by omega) (by omega) (by omega)
      rw [addG_vw]
      exact claimAt_step hS ((hP.xD hcl).2.1 ⟨hc.1, Nat.le_of_lt hc.2⟩) hc.1 hc.2
    by_cases hc1 : pD = S.c1
    · subst hc1
      have hcl := hP.dC ⟨Nat.le_of_lt hS.c01, Nat.le_refl _⟩
      rw [next_br (c := fun _ => true) (t := 6) (by simp [prog, dprog_c1 hS])]
      have h20 := hS.c0; have h01 := hS.c01
      simp only [ite_true, addG_nil]
      have hpost := claimAt_post hS hV ((hP.xD hcl).2.1 ⟨Nat.le_of_lt h01, Nat.le_refl _⟩)
      refine pub_d hP (.inl (by omega)) hP.wr0 hP.d0 ?_ (by omega) (by omega) (by omega)
        (fun h => absurd h.1 (by omega)) (fun _ => ⟨by omega, fun h => absurd h.1 (by omega), fun _ => hpost⟩)
        (by omega) (by omega) (by omega) (by omega)
      rcases hP.e0 with h | ⟨h1, _⟩; exact .inl h; exact .inr ⟨h1, .inr rfl⟩
    have hlt : pD < 20 := by
      rcases hP.hpD with h | h; omega; exfalso; exact hc1 (by have := h.1; have := h.2; have := hc; omega)
    have hdP := dP hS hlt
    have h20 := hS.c0
    have hb0 : b0.flatten = [] ∨ 5 ≤ pD ∧ pD = 6 := by
      rcases hP.e0 with h | ⟨_, h | h⟩; exact .inl h; exact absurd h.1 (by omega); exact .inr ⟨by omega, h⟩
    rcases (show pD = 3 ∨ pD = 4 ∨ pD = 5 ∨ pD = 6 ∨ pD = 7 ∨ pD = 8 ∨ pD = 9 by
      rcases hP.hpD with h | h; omega; exact absurd h.1 (by omega)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hdP] at hl; simp [dlo, Instr.locked] at hl
    · rw [hdP] at hl; simp [dlo, Instr.locked] at hl
    · -- the branch on the counter's old value
      have hf : b0.flatten = [] := by rcases hb0 with h | h; exact h; omega
      rw [next_br (by rw [hdP]; rfl)]
      by_cases hr : rD 0 = 0
      · have hcl : cl = some false := (hP.rd5 rfl).mp hr
        simp only [hr, beq_self_eq_true, ite_true, addG_nil, Nat.reduceAdd]
        refine pub_d hP (.inr ⟨Nat.le_refl _, Nat.le_of_lt hS.c01⟩) hP.wr0 hP.d0 (.inl hf) (by omega) (by omega)
          (by omega) (fun _ => hcl) (fun _ => ⟨by omega, fun _ => ⟨rD, V, .refl _, ?_⟩, by omega⟩) (by omega)
          (by omega) (by omega) (by omega)
        rw [vw_nil hf]; exact (hP.xD hcl).1 rfl
      · have hcl : cl ≠ some false := fun h => hr ((hP.rd5 rfl).mpr h)
        simp only [hr, beq_iff_eq, if_false, addG_nil, Nat.reduceAdd]
        refine pub_d hP (.inl (by omega)) hP.wr0 hP.d0 (.inl hf) (by omega) (by omega) (by omega)
          (fun h => absurd h.1 (by omega)) (fun h => absurd h hcl) (by omega) (by omega) (by omega) (by omega)
    · rw [hdP] at hl; simp [dlo, Instr.locked] at hl
    · -- the load of `exited`
      rw [next_ld (by rw [hdP]; rfl)]
      simp only [addG_nil, Nat.reduceAdd]
      have hx : get (vw m b0) S.exi = cnt (pW = 8) := by rw [get_vw_W hS hP.wr0 W_exi, hP.exi]
      refine pub_d hP (.inl (by omega)) hP.wr0 hP.d0 (.inl (by rcases hb0 with h | h; exact h; omega)) (by omega) (by omega) (by omega)
        (fun h => absurd h.1 (by omega)) (fun h => ⟨by omega, fun h' => absurd h'.1 (by omega),
          fun _ => (hP.xD h).2.2 (by omega)⟩)
        (fun _ => by simp only [setR]; exact hP.j (by omega)) (fun _ => ?_) (by omega)
        (fun _ => hP.b0n (by omega))
      simp only [setR, ite_true, hx, cnt]
      by_cases h8 : pW = 8 <;> simp [h8]
    · -- the branch on `exited`
      rw [next_br (by rw [hdP]; rfl)]
      simp only [addG_nil, Nat.reduceAdd]
      by_cases hr : (rD 2 != (rD 1 &&& 0x7f)) = true
      · simp only [hr, ite_true]
        refine pub_d hP (.inl (by omega)) hP.wr0 hP.d0 (.inl (by rcases hb0 with h | h; exact h; omega)) (by omega) (by omega) (by omega)
          (fun h => absurd h.1 (by omega)) (fun h => ⟨by omega, fun h' => absurd h'.1 (by omega),
            fun _ => (hP.xD h).2.2 (by omega)⟩) (fun _ => hP.j (by omega)) (by omega) (by omega)
          (fun _ => hP.b0n (by omega))
      · simp only [hr, Bool.false_eq_true, if_false]
        refine pub_d hP (.inl (by omega)) hP.wr0 hP.d0 (.inl (by rcases hb0 with h | h; exact h; omega)) (by omega) (by omega) (by omega)
          (fun h => absurd h.1 (by omega)) (fun h => ⟨by omega, fun h' => absurd h'.1 (by omega),
            fun _ => (hP.xD h).2.2 (by omega)⟩) (fun _ => hP.j (by omega)) (fun _ => hP.r2 (.inl rfl))
          (fun _ => by simpa using hr) (fun _ => hP.b0n (by omega))
    · rw [hdP] at hh; simp [dlo, Instr.isHalt] at hh

/-! ## The worker's plain steps -/

theorem pre0_w {pD pW pW' : Nat} {rW rW' : Regs} {b0 b1 : List (List Ent)} {m : Mem}
    (hP : Pre0 S V pD pW rW b0 b1 m) (h : pW' ≤ 1) (h1 : pW' = 1 → rW' 0 &&& 0x80 ≠ 0) :
    Pre0 S V pD pW' rW' b0 b1 m :=
  { hP with hpW := h, w1 := h1 }

theorem wj_lo {pW : Nat} {rW : Regs} (h : pW ≤ 3) : ¬ Wj pW rW := by unfold Wj; omega

/-- **The worker's plain step keeps the invariant.** -/
theorem w_exec (hS : S.Ok) (hV : S.Pre V) {pD pW : Nat} {rD rW : Regs} {cl : Option Bool}
    {b0 b1 : List (List Ent)} {m : Mem} (hP : Ph S V pD rD pW rW cl b0 b1 m)
    (hl : (prog S true pW).locked = false) (hh : (prog S true pW).isHalt = false) :
    ∃ cl', Ph S V pD rD (next S ⟨true, pW, rW⟩ (vw m b1)).1.pc (next S ⟨true, pW, rW⟩ (vw m b1)).1.r cl' b0
      (addG b1 (next S ⟨true, pW, rW⟩ (vw m b1)).2) m := by
  have h20 := hS.c0; have h01 := hS.c01
  rcases hP with ⟨hP, rfl⟩ | hP
  · refine ⟨none, .inl ⟨?_, rfl⟩⟩
    have hb1 := hP.b1; subst hb1
    rcases (show pW = 0 ∨ pW = 1 by have := hP.hpW; omega) with rfl | rfl
    · rw [next_ld (by rw [wP hS (by omega)]; rfl)]
      simp only [addG_nil, Nat.reduceAdd]
      refine pre0_w hP (by omega) (fun _ => ?_)
      simp only [setR, ite_true]; rw [vw_nil (show ([] : List (List Ent)).flatten = [] from rfl)]; exact hP.closed
    · rw [next_br (by rw [wP hS (by omega)]; rfl)]
      have hc := hP.w1 rfl
      simp only [addG_nil, show (rW 0 &&& 0x80 != 0) = true by simpa using hc, ite_true]
      exact pre0_w hP (by omega) (by omega)
  · refine ⟨cl, .inr ?_⟩
    by_cases hc : S.c0 ≤ pW ∧ pW < S.c1
    · have hcl := hP.wC ⟨hc.1, Nat.le_of_lt hc.2⟩
      rw [next_cl (prog_cl hc)]
      have hst := hS.stays pW rW (vw m b1) hc.1 hc.2
      simp only
      refine pub_w hP (.inr hst) (addG_wr hP.wr1 (hS.writes _ _ _)) (addG_disj hP.d1 (hS.disj _ _ _))
        (.inr ⟨hcl, .inl hst⟩) (by omega) (by omega) (by unfold Wj; omega) (by omega) (by omega) (by omega)
        (fun _ => hcl) (fun _ => ⟨by omega, fun _ => ?_, by omega, by omega⟩) (by omega)
        (fun h => absurd hcl h) (by omega)
      rw [addG_vw]
      exact claimAt_step hS ((hP.xW hcl).2.1 ⟨hc.1, Nat.le_of_lt hc.2⟩) hc.1 hc.2
    by_cases hc1 : pW = S.c1
    · subst hc1
      have hcl := hP.wC ⟨Nat.le_of_lt h01, Nat.le_refl _⟩
      rw [next_br (c := fun _ => true) (t := 7) (by simp [prog, wprog_c1 hS])]
      simp only [ite_true, addG_nil]
      have hpost := claimAt_post hS hV ((hP.xW hcl).2.1 ⟨Nat.le_of_lt h01, Nat.le_refl _⟩)
      refine pub_w hP (.inl (by omega)) hP.wr1 hP.d1 ?_ (by omega) (by omega) (by unfold Wj; omega) (by omega)
        (by omega) (by omega) (fun h => absurd h.1 (by omega))
        (fun _ => ⟨by omega, fun h => absurd h.1 (by omega), fun _ => hpost, by omega⟩) (by omega)
        (fun h => absurd hcl h) (by omega)
      rcases hP.e1 with h | ⟨h1, _⟩; exact .inl h; exact .inr ⟨h1, .inr rfl⟩
    have hlt : pW < 20 := by
      rcases hP.hpW with h | h; omega; exfalso; exact hc1 (by have := h.1; have := h.2; have := hc; omega)
    have hwP := wP hS hlt
    have hnt : pW < 6 → b1 = [] := fun h => hP.n1 (fun h' => absurd (hP.clW h') (by omega))
    rcases (show pW = 0 ∨ pW = 1 ∨ pW = 2 ∨ pW = 3 ∨ pW = 4 ∨ pW = 5 ∨ pW = 6 ∨ pW = 7 ∨ pW = 8 by
        rcases hP.hpW with h | h; omega; exact absurd h.1 (by omega))
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- the load of the entry word
      have hb := hnt (by omega)
      rw [next_ld (by rw [hwP]; rfl), hb]
      simp only [addG_nil, Nat.reduceAdd, vw_nil (show ([] : List (List Ent)).flatten = [] from rfl)]
      refine pub_w hP (.inl (by omega)) (by rw [← hb]; exact hP.wr1) (by rw [← hb]; exact hP.d1) (.inl rfl)
        (by omega) (by omega) (by simp [Wj]) (fun _ => ?_) (by omega) (by omega) (fun h => absurd h.1 (by omega))
        (fun h => absurd (hP.clW h) (by omega)) (by omega) (fun _ => rfl) (by omega)
      simp only [setR, ite_true, hP.ent, cnt_false (wj_lo (show 0 ≤ 3 by omega))]
      split <;> decide
    · -- the branch on the closed bit
      have hb := hnt (by omega)
      rw [next_br (by rw [hwP]; rfl)]
      simp only [addG_nil]
      by_cases hr : (rW 0 &&& 0x80 != 0) = true
      · simp only [hr, ite_true]
        refine pub_w hP (.inl (by omega)) hP.wr1 hP.d1 (.inl (by rw [hb]; rfl)) (by omega) (by omega)
          (by simp [Wj]) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by omega))
          (fun h => absurd (hP.clW h) (by omega)) (by omega) (fun _ => hb) (by omega)
      · simp only [hr, Bool.false_eq_true, if_false, Nat.reduceAdd]
        have h0 : rW 0 = 0 := by
          rcases hP.w1 rfl with h | h; exact h; exact absurd (by simpa using h) hr
        refine pub_w hP (.inl (by omega)) hP.wr1 hP.d1 (.inl (by rw [hb]; rfl)) (by omega) (by omega)
          (by simp [Wj]) (by omega) (fun _ => ⟨h0, by omega⟩) (by omega) (fun h => absurd h.1 (by omega))
          (fun h => absurd (hP.clW h) (by omega)) (by omega) (fun _ => hb) (by omega)
    · -- `joins plus one`
      have hb := hnt (by omega)
      rw [next_op (by rw [hwP]; rfl)]
      simp only [addG_nil, Nat.reduceAdd]
      have h0 := (hP.w23 (.inl rfl)).1
      refine pub_w hP (.inl (by omega)) hP.wr1 hP.d1 (.inl (by rw [hb]; rfl)) (by omega) (by omega)
        (by simp [Wj]) (by omega) (fun _ => ⟨by simp [setR, h0], fun _ => by simp [setR, h0]⟩) (by omega)
        (fun h => absurd h.1 (by omega)) (fun h => absurd (hP.clW h) (by omega)) (by omega) (fun _ => hb) (by omega)
    · rw [hwP] at hl; simp [wlo, Instr.locked] at hl
    · -- the branch on the join's success
      have hb := hnt (by omega)
      rw [next_br (by rw [hwP]; rfl)]
      simp only [addG_nil]
      by_cases hr : (rW 2 == 0) = true
      · have h2 : rW 2 = 0 := by simpa using hr
        simp only [hr, ite_true]
        refine pub_w hP (.inl (by omega)) hP.wr1 hP.d1 (.inl (by rw [hb]; rfl)) (by omega) (by omega)
          (by simp [Wj, h2]) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by omega))
          (fun h => absurd (hP.clW h) (by omega)) (by omega) (fun _ => hb) (by omega)
      · have h2 : rW 2 = 1 := by
          rcases hP.w4 rfl with h | h; exact absurd (by simp [h]) hr; exact h
        simp only [hr, Bool.false_eq_true, if_false, Nat.reduceAdd]
        refine pub_w hP (.inl (by omega)) hP.wr1 hP.d1 (.inl (by rw [hb]; rfl)) (by omega) (by omega)
          (by simp [Wj, h2]) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by omega))
          (fun h => absurd (hP.clW h) (by omega)) (by omega) (fun _ => hb) (by omega)
    · rw [hwP] at hl; simp [wlo, Instr.locked] at hl
    · -- the branch on the counter's old value
      have hb : b1.flatten = [] := by
        rcases hP.e1 with h | ⟨_, h | h⟩; exact h; exact absurd h.1 (by omega); omega
      rw [next_br (by rw [hwP]; rfl)]
      simp only [addG_nil]
      by_cases hr : rW 3 = 0
      · have hcl := (hP.rw6 rfl).mp hr
        simp only [hr, beq_self_eq_true, ite_true]
        refine pub_w hP (.inr ⟨Nat.le_refl _, Nat.le_of_lt h01⟩) hP.wr1 hP.d1 (.inl hb) (by omega) (by omega)
          (by unfold Wj; omega) (by omega) (by omega) (by omega) (fun _ => hcl)
          (fun _ => ⟨by omega, fun _ => ⟨rW, V, .refl _, ?_⟩, by omega, by omega⟩) (by omega)
          (fun h => absurd hcl h) (by omega)
        rw [vw_nil hb]; exact (hP.xW hcl).1 rfl
      · have hcl : cl ≠ some true := fun h => hr ((hP.rw6 rfl).mpr h)
        simp only [hr, beq_iff_eq, if_false, Nat.reduceAdd]
        refine pub_w hP (.inl (by omega)) hP.wr1 hP.d1 (.inl hb) (by omega) (by omega) (by unfold Wj; omega)
          (by omega) (by omega) (by omega) (fun h => absurd h.1 (by omega)) (fun h => absurd h hcl) (by omega)
          (fun _ => hP.n1 hcl) (by omega)
    · rw [hwP] at hl; simp [wlo, Instr.locked] at hl
    · rw [hwP] at hh; simp [wlo, Instr.isHalt] at hh

/-! ## Locked steps -/

theorem xW_agree (hS : S.Ok) {pW : Nat} {rW : Regs} {cl : Option Bool} {b1 : List (List Ent)} {m m' : Mem}
    (h : cl = some true → (pW = 6 → Agree S.X m V) ∧ (inCC S pW → ClaimAt S V pW rW (vw m b1)) ∧
      (pW = 7 → S.Post (vw m b1)) ∧ (pW = 8 → S.Post m)) (ha : Agree S.X m' m) :
    cl = some true → (pW = 6 → Agree S.X m' V) ∧ (inCC S pW → ClaimAt S V pW rW (vw m' b1)) ∧
      (pW = 7 → S.Post (vw m' b1)) ∧ (pW = 8 → S.Post m') := fun hc =>
  ⟨fun h6 => agree_trans ha ((h hc).1 h6), fun hi => claimAt_agree ((h hc).2.1 hi) (agree_pt b1 ha),
   fun h7 => hS.postX _ _ (agree_symm (agree_pt b1 ha)) ((h hc).2.2.1 h7),
   fun h8 => hS.postX _ _ (agree_symm ha) ((h hc).2.2.2 h8)⟩

theorem xD_agree (hS : S.Ok) {pD : Nat} {rD : Regs} {cl : Option Bool} {b0 : List (List Ent)} {m m' : Mem}
    (h : cl = some false → (pD = 5 → Agree S.X m V) ∧ (inCC S pD → ClaimAt S V pD rD (vw m b0)) ∧
      (6 ≤ pD ∧ pD ≤ 9 → S.Post (vw m b0))) (ha : Agree S.X m' m) :
    cl = some false → (pD = 5 → Agree S.X m' V) ∧ (inCC S pD → ClaimAt S V pD rD (vw m' b0)) ∧
      (6 ≤ pD ∧ pD ≤ 9 → S.Post (vw m' b0)) := fun hc =>
  ⟨fun h5 => agree_trans ha ((h hc).1 h5), fun hi => claimAt_agree ((h hc).2.1 hi) (agree_pt b0 ha),
   fun h6 => hS.postX _ _ (agree_symm (agree_pt b0 ha)) ((h hc).2.2 h6)⟩

theorem agree_w (hS : S.Ok) {w : Addr} (hw : S.W w) (m : Mem) (v : UInt8) :
    Agree S.X (Ent.apply m ⟨[(w, some v)], false, false⟩) m := by
  have := agree_word hS hw m v []; simpa [vw] using this

theorem next_lxadd {w : Bool} {pc : Nat} {r : Regs} {m : Mem} {k : Nat} {a : Addr} {v : UInt8}
    (h : prog S w pc = .lxadd k a v) :
    next S ⟨w, pc, r⟩ m = (⟨w, pc + 1, setR r k (get m a)⟩, [⟨[(a, some (get m a + v))], false, false⟩]) := by
  simp [next, h]

theorem next_lor {w : Bool} {pc : Nat} {r : Regs} {m : Mem} {k : Nat} {a : Addr} {v : UInt8}
    (h : prog S w pc = .lor k a v) :
    next S ⟨w, pc, r⟩ m = (⟨w, pc + 1, setR r k (get m a)⟩, [⟨[(a, some (get m a ||| v))], false, false⟩]) := by
  simp [next, h]

theorem next_lcas {w : Bool} {pc : Nat} {r : Regs} {m : Mem} {a : Addr} {e n z : Nat}
    (h : prog S w pc = .lcas a e n z) :
    next S ⟨w, pc, r⟩ m = if get m a = r e then (⟨w, pc + 1, setR r z 1⟩, [⟨[(a, some (r n))], false, false⟩])
      else (⟨w, pc + 1, setR (setR r e (get m a)) z 0⟩, []) := by
  simp [next, h]

theorem fold1 (m : Mem) (e : Ent) : [e].foldl Ent.apply m = Ent.apply m e := rfl

theorem nilWr : OnWr S [] := fun e he => by simp at he
theorem nilD : DisjG [] := fun g hg => by simp at hg

theorem cnt01 (p : Prop) [Decidable p] : cnt p ||| 0 = cnt p := by unfold cnt; split <;> decide

/-- **Thread 0's locked step keeps the invariant.** -/
theorem d_direct (hS : S.Ok) {pD pW : Nat} {rD rW : Regs} {cl : Option Bool}
    {b0 b1 : List (List Ent)} {m : Mem} (hP : Ph S V pD rD pW rW cl b0 b1 m) (hb : b0 = [])
    (hl : (prog S false pD).locked = true) :
    ∃ cl', Ph S V (next S ⟨false, pD, rD⟩ m).1.pc (next S ⟨false, pD, rD⟩ m).1.r pW rW cl' []
      b1 ((next S ⟨false, pD, rD⟩ m).2.foldl Ent.apply m) := by
  have h20 := hS.c0; have h01 := hS.c01
  have hce := hS.ce; have hcn := hS.cn; have hen := hS.en; have hgc := hS.gc; have hge := hS.ge; have hgn := hS.gn
  subst hb
  rcases hP with ⟨hP, rfl⟩ | hP
  · exfalso
    rcases (show pD = 0 ∨ pD = 1 ∨ pD = 2 ∨ pD = 3 by have := hP.hpD; omega) with rfl | rfl | rfl | rfl
    · rw [dP hS (by omega)] at hl; simp [dlo, Instr.locked] at hl
    · rw [dP hS (by omega)] at hl; simp [dlo, Instr.locked] at hl
    · rw [dP hS (by omega)] at hl; simp [dlo, Instr.locked] at hl
    · obtain ⟨b, c, he, -, -⟩ := hP.last rfl; simp at he
  by_cases hc : S.c0 ≤ pD ∧ pD < S.c1
  · rw [prog_cl hc] at hl; simp [Instr.locked] at hl
  by_cases hc1 : pD = S.c1
  · subst hc1; simp [prog, dprog_c1 hS, Instr.locked] at hl
  have hlt : pD < 20 := by
    rcases hP.hpD with h | h; omega; exfalso; exact hc1 (by have := h.1; have := h.2; have := hc; omega)
  have hdP := dP hS hlt
  rcases (show pD = 3 ∨ pD = 4 ∨ pD = 5 ∨ pD = 6 ∨ pD = 7 ∨ pD = 8 ∨ pD = 9 by
    rcases hP.hpD with h | h; omega; exact absurd h.1 (by omega)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `lock inc` of the generation
    rw [next_lxadd (by rw [hdP]; rfl)]
    simp only [fold1, Nat.reduceAdd]
    have ha := agree_w hS W_gen m (get m S.gen + 1)
    refine ⟨cl, .inr {
      hpD := .inl (by omega), hpW := hP.hpW, wr0 := nilWr, wr1 := hP.wr1, d0 := nilD, d1 := hP.d1,
      e0 := .inl rfl, e1 := hP.e1
      ctr := by rw [get_word_ne _ _ hgc, hP.ctr]; simp [cnt]
      exi := by rw [get_word_ne _ _ hge, hP.exi]
      ent := by rw [get_word_ne _ _ hgn, hP.ent]; simp
      w1 := hP.w1, w23 := hP.w23
      clN := by rw [hP.clN]; omega
      clD := fun h => absurd (hP.clD h) (by omega)
      clW := hP.clW, rd5 := by omega, rw6 := hP.rw6, dC := fun h => absurd h.1 (by omega), wC := hP.wC
      xN := fun h => agree_trans ha (hP.xN h)
      xD := fun h => absurd (hP.clD h) (by omega)
      xW := xW_agree hS hP.xW ha
      j := by omega, r2 := by omega, r9 := by omega, b8 := hP.b8, n1 := hP.n1, w4 := hP.w4, b0n := by omega
      frame := frame_word W_gen _ hP.frame }⟩
  · -- `lock xadd` of the counter: the claim, if it returns `0`
    rw [next_lxadd (by rw [hdP]; rfl)]
    simp only [fold1, Nat.reduceAdd]
    have ha := agree_w hS W_ctr m (get m S.ctr + 1)
    have hc0 : get m S.ctr = cnt (6 ≤ pW) := by rw [hP.ctr]; simp [cnt]
    have hnc : cl ≠ some false := fun h => absurd (hP.clD h) (by omega)
    by_cases h6 : 6 ≤ pW
    · have hcl : cl = some true := by
        rcases hcl : cl with _ | (_ | _)
        · exact absurd (hP.clN.mp hcl).2 (by omega)
        · exact absurd hcl hnc
        · rfl
      subst hcl
      refine ⟨some true, .inr {
        hpD := .inl (by omega), hpW := hP.hpW, wr0 := nilWr, wr1 := hP.wr1, d0 := nilD, d1 := hP.d1,
        e0 := .inl rfl, e1 := hP.e1
        ctr := by rw [get_apply_eq, hc0]; simp [cnt, h6]
        exi := by rw [get_word_ne _ _ hce, hP.exi]
        ent := by rw [get_word_ne _ _ hcn, hP.ent]; simp
        w1 := hP.w1, w23 := hP.w23
        clN := by simp
        clD := by simp
        clW := fun _ => h6
        rd5 := fun _ => by simp [setR, hc0, cnt, h6]
        rw6 := hP.rw6, dC := fun h => absurd h.1 (by omega), wC := hP.wC
        xN := by simp
        xD := by simp
        xW := xW_agree hS hP.xW ha
        j := by omega, r2 := by omega, r9 := by omega, b8 := hP.b8, n1 := hP.n1, w4 := hP.w4,
        b0n := by omega
        frame := frame_word W_ctr _ hP.frame }⟩
    · have hcl : cl = none := hP.clN.mpr ⟨by omega, h6⟩
      subst hcl
      refine ⟨some false, .inr {
        hpD := .inl (by omega), hpW := hP.hpW, wr0 := nilWr, wr1 := hP.wr1, d0 := nilD, d1 := hP.d1,
        e0 := .inl rfl
        e1 := by rcases hP.e1 with h | ⟨h, _⟩; exact .inl h; simp at h
        ctr := by rw [get_apply_eq, hc0]; simp [cnt, h6]
        exi := by rw [get_word_ne _ _ hce, hP.exi]
        ent := by rw [get_word_ne _ _ hcn, hP.ent]; simp
        w1 := hP.w1, w23 := hP.w23
        clN := by simp
        clD := fun _ => by omega
        clW := by simp
        rd5 := fun _ => by simp [setR, hc0, cnt, h6]
        rw6 := fun h => absurd h (by omega)
        dC := fun h => absurd h.1 (by omega)
        wC := fun h => absurd h.1 (by omega)
        xN := by simp
        xD := fun _ => ⟨fun _ => agree_trans ha (hP.xN rfl), fun h => absurd h.1 (by omega), by omega⟩
        xW := by simp
        j := by omega, r2 := by omega, r9 := by omega, b8 := hP.b8, n1 := fun _ => hP.n1 (by simp),
        w4 := hP.w4, b0n := by omega
        frame := frame_word W_ctr _ hP.frame }⟩
  · rw [hdP] at hl; simp [dlo, Instr.locked] at hl
  · -- the close: `lock or` of the closed bit, the joins in R1
    rw [next_lor (by rw [hdP]; rfl)]
    simp only [fold1, Nat.reduceAdd]
    have ha := agree_w hS W_ent m (get m S.ent ||| 0x80)
    have he0 : get m S.ent = cnt (Wj pW rW) := by rw [hP.ent]; simp [cnt01]
    refine ⟨cl, .inr {
      hpD := .inl (by omega), hpW := hP.hpW, wr0 := nilWr, wr1 := hP.wr1, d0 := nilD, d1 := hP.d1,
      e0 := .inl rfl, e1 := hP.e1
      ctr := by rw [get_word_ne _ _ (Ne.symm hcn), hP.ctr]; simp [cnt]
      exi := by rw [get_word_ne _ _ (Ne.symm hen), hP.exi]
      ent := by rw [get_apply_eq, he0]; simp
      w1 := hP.w1, w23 := hP.w23
      clN := by rw [hP.clN]; omega
      clD := fun _ => by omega
      clW := hP.clW, rd5 := by omega, rw6 := hP.rw6, dC := fun h => absurd h.1 (by omega), wC := hP.wC
      xN := fun h => agree_trans ha (hP.xN h)
      xD := fun h => ⟨by omega, fun h' => absurd h'.1 (by omega), fun _ => by
        have hp := (hP.xD h).2.2 (by omega)
        rw [vw_nil rfl] at hp ⊢
        exact hS.postX _ _ (agree_symm ha) hp⟩
      xW := xW_agree hS hP.xW ha
      j := fun _ => by simp [setR, he0]
      r2 := by omega, r9 := by omega, b8 := hP.b8, n1 := hP.n1, w4 := hP.w4, b0n := fun _ => rfl
      frame := frame_word W_ent _ hP.frame }⟩
  · rw [hdP] at hl; simp [dlo, Instr.locked] at hl
  · rw [hdP] at hl; simp [dlo, Instr.locked] at hl
  · rw [hdP] at hl; simp [dlo, Instr.locked] at hl

theorem or_closed_zero {p : Prop} [Decidable p] (h : ((0 : UInt8) ||| if p then 0x80 else 0) = 0) : ¬ p := by
  intro hp; simp [hp] at h

/-- **The worker's locked step keeps the invariant.** -/
theorem w_direct (hS : S.Ok) {pD pW : Nat} {rD rW : Regs} {cl : Option Bool}
    {b0 b1 : List (List Ent)} {m : Mem} (hP : Ph S V pD rD pW rW cl b0 b1 m) (hb : b1 = [])
    (hl : (prog S true pW).locked = true) :
    ∃ cl', Ph S V pD rD (next S ⟨true, pW, rW⟩ m).1.pc (next S ⟨true, pW, rW⟩ m).1.r cl' b0
      [] ((next S ⟨true, pW, rW⟩ m).2.foldl Ent.apply m) := by
  have h20 := hS.c0; have h01 := hS.c01
  have hce := hS.ce; have hcn := hS.cn; have hen := hS.en
  subst hb
  rcases hP with ⟨hP, rfl⟩ | hP
  · exfalso
    rcases (show pW = 0 ∨ pW = 1 by have := hP.hpW; omega) with rfl | rfl <;>
      (rw [wP hS (by omega)] at hl; simp [wlo, Instr.locked] at hl)
  by_cases hc : S.c0 ≤ pW ∧ pW < S.c1
  · rw [prog_cl hc] at hl; simp [Instr.locked] at hl
  by_cases hc1 : pW = S.c1
  · subst hc1; simp [prog, wprog_c1 hS, Instr.locked] at hl
  have hlt : pW < 20 := by
    rcases hP.hpW with h | h; omega; exfalso; exact hc1 (by have := h.1; have := h.2; have := hc; omega)
  have hwP := wP hS hlt
  have hr2 : (pD = 8 ∨ pD = 9) → rD 2 = 0 ∨ (rD 2 = 1 ∧ pW = 8) := hP.r2
  rcases (show pW = 0 ∨ pW = 1 ∨ pW = 2 ∨ pW = 3 ∨ pW = 4 ∨ pW = 5 ∨ pW = 6 ∨ pW = 7 ∨ pW = 8 by
      rcases hP.hpW with h | h; omega; exact absurd h.1 (by omega))
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hwP] at hl; simp [wlo, Instr.locked] at hl
  · rw [hwP] at hl; simp [wlo, Instr.locked] at hl
  · rw [hwP] at hl; simp [wlo, Instr.locked] at hl
  · -- the join: `lock cmpxchg` of the entry word
    rw [next_lcas (by rw [hwP]; rfl)]
    have ⟨h0, h1⟩ := hP.w23 (.inr rfl)
    have hcl : cl ≠ some true := fun h => absurd (hP.clW h) (by omega)
    have hent := hP.ent
    rw [cnt_false (wj_lo (show 3 ≤ 3 by omega))] at hent
    by_cases hs : get m S.ent = rW 0
    · simp only [hs, if_true, fold1, Nat.reduceAdd]
      have hnc : ¬ (7 ≤ pD ∧ pD ≤ 9) := or_closed_zero (by rw [← hent, hs, h0])
      have ha := agree_w hS W_ent m (rW 1)
      have hj : Wj 4 (setR rW 2 1) := .inr ⟨rfl, by simp [setR]⟩
      refine ⟨cl, .inr {
        hpD := hP.hpD, hpW := .inl (by omega), wr0 := hP.wr0, wr1 := nilWr, d0 := hP.d0, d1 := nilD,
        e0 := hP.e0, e1 := .inl rfl
        ctr := by rw [get_word_ne _ _ (Ne.symm hcn), hP.ctr]; simp [cnt]
        exi := by rw [get_word_ne _ _ (Ne.symm hen), hP.exi]; simp [cnt]
        ent := by rw [get_apply_eq, h1 rfl, cnt_true hj]; simp [hnc]
        w1 := by omega, w23 := by omega
        clN := by rw [hP.clN]; omega
        clD := hP.clD, clW := fun h => absurd (hP.clW h) (by omega), rd5 := hP.rd5, rw6 := by omega, dC := hP.dC
        wC := fun h => absurd h.1 (by omega)
        xN := fun h => agree_trans ha (hP.xN h)
        xD := xD_agree hS hP.xD ha
        xW := fun h => absurd h hcl
        j := fun h => absurd h hnc
        r2 := fun h => by rcases hr2 h with h' | h'; exact .inl h'; omega
        r9 := hP.r9, b8 := by omega, n1 := fun _ => rfl, w4 := fun _ => .inr (by simp [setR])
        b0n := hP.b0n
        frame := frame_word W_ent _ hP.frame }⟩
    · simp only [hs, if_false, List.foldl_nil, Nat.reduceAdd]
      have hj : ¬ Wj 4 (setR (setR rW 0 (get m S.ent)) 2 0) := by simp [Wj, setR]
      refine ⟨cl, .inr {
        hpD := hP.hpD, hpW := .inl (by omega), wr0 := hP.wr0, wr1 := nilWr, d0 := hP.d0, d1 := nilD,
        e0 := hP.e0, e1 := .inl rfl
        ctr := by rw [hP.ctr]; simp [cnt]
        exi := by rw [hP.exi]; simp [cnt]
        ent := by rw [cnt_false hj, hent]
        w1 := by omega, w23 := by omega
        clN := by rw [hP.clN]; omega
        clD := hP.clD, clW := fun h => absurd (hP.clW h) (by omega), rd5 := hP.rd5, rw6 := by omega, dC := hP.dC
        wC := fun h => absurd h.1 (by omega)
        xN := hP.xN, xD := hP.xD
        xW := fun h => absurd h hcl
        j := fun h => by rw [hP.j h, cnt_false hj, cnt_false (wj_lo (show 3 ≤ 3 by omega))]
        r2 := fun h => by rcases hr2 h with h' | h'; exact .inl h'; omega
        r9 := hP.r9, b8 := by omega, n1 := fun _ => rfl, w4 := fun _ => .inl (by simp [setR])
        b0n := hP.b0n, frame := hP.frame }⟩
  · rw [hwP] at hl; simp [wlo, Instr.locked] at hl
  · -- `lock xadd` of the counter: the claim, if it returns `0`
    rw [next_lxadd (by rw [hwP]; rfl)]
    simp only [fold1, Nat.reduceAdd]
    have ha := agree_w hS W_ctr m (get m S.ctr + 1)
    have hc0 : get m S.ctr = cnt (5 ≤ pD) := by rw [hP.ctr]; simp [cnt]
    have hnt : cl ≠ some true := fun h => absurd (hP.clW h) (by omega)
    have hj5 : Wj 6 (setR rW 3 (get m S.ctr)) ↔ Wj 5 rW := by simp [Wj]
    by_cases h5 : 5 ≤ pD
    · have hcl : cl = some false := by
        rcases hcl : cl with _ | (_ | _)
        · exact absurd (hP.clN.mp hcl).1 (by omega)
        · rfl
        · exact absurd hcl hnt
      subst hcl
      refine ⟨some false, .inr {
        hpD := hP.hpD, hpW := .inl (by omega), wr0 := hP.wr0, wr1 := nilWr, d0 := hP.d0, d1 := nilD,
        e0 := hP.e0, e1 := .inl rfl
        ctr := by rw [get_apply_eq, hc0]; simp [cnt, h5]
        exi := by rw [get_word_ne _ _ hce, hP.exi]; simp [cnt]
        ent := by rw [get_word_ne _ _ hcn, hP.ent]; simp only [cnt, hj5]
        w1 := by omega, w23 := by omega
        clN := by simp
        clD := fun _ => h5, clW := by simp, rd5 := hP.rd5
        rw6 := fun _ => by simp [setR, hc0, cnt, h5]
        dC := hP.dC, wC := fun h => absurd h.1 (by omega)
        xN := by simp
        xD := xD_agree hS hP.xD ha
        xW := by simp
        j := fun h => by rw [hP.j h]; simp only [cnt, hj5]
        r2 := fun h => by rcases hr2 h with h' | h'; exact .inl h'; omega
        r9 := hP.r9, b8 := by omega, n1 := fun _ => rfl, w4 := by omega, b0n := hP.b0n
        frame := frame_word W_ctr _ hP.frame }⟩
    · have hcl : cl = none := hP.clN.mpr ⟨h5, by omega⟩
      subst hcl
      refine ⟨some true, .inr {
        hpD := hP.hpD, hpW := .inl (by omega), wr0 := hP.wr0, wr1 := nilWr, d0 := hP.d0, d1 := nilD,
        e0 := by rcases hP.e0 with h | ⟨h, _⟩; exact .inl h; simp at h
        e1 := .inl rfl
        ctr := by rw [get_apply_eq, hc0]; simp [cnt, h5]
        exi := by rw [get_word_ne _ _ hce, hP.exi]; simp [cnt]
        ent := by rw [get_word_ne _ _ hcn, hP.ent]; simp only [cnt, hj5]
        w1 := by omega, w23 := by omega
        clN := by simp
        clD := by simp, clW := fun _ => by omega
        rd5 := fun h => absurd h (by omega)
        rw6 := fun _ => by simp [setR, hc0, cnt, h5]
        dC := fun h => absurd (Nat.le_trans h20 h.1) (by omega)
        wC := fun h => absurd h.1 (by omega)
        xN := by simp
        xD := by simp
        xW := fun _ => ⟨fun _ => agree_trans ha (hP.xN rfl), fun h => absurd h.1 (by omega), by omega, by omega⟩
        j := fun h => absurd h.1 (by omega)
        r2 := fun h => absurd h (by omega)
        r9 := fun h => absurd h (by omega)
        b8 := by omega, n1 := fun _ => rfl, w4 := by omega
        b0n := fun h => absurd h.1 (by omega)
        frame := frame_word W_ctr _ hP.frame }⟩
  · rw [hwP] at hl; simp [wlo, Instr.locked] at hl
  · -- the exit: `lock inc` of `exited`
    rw [next_lxadd (by rw [hwP]; rfl)]
    simp only [fold1, Nat.reduceAdd]
    have ha := agree_w hS W_exi m (get m S.exi + 1)
    have hx : get m S.exi = 0 := by rw [hP.exi]; simp [cnt]
    refine ⟨cl, .inr {
      hpD := hP.hpD, hpW := .inl (by omega), wr0 := hP.wr0, wr1 := nilWr, d0 := hP.d0, d1 := nilD,
      e0 := hP.e0, e1 := .inl rfl
      ctr := by rw [get_word_ne _ _ (Ne.symm hce), hP.ctr]; simp [cnt]
      exi := by rw [get_apply_eq, hx]; simp [cnt]
      ent := by rw [get_word_ne _ _ hen, hP.ent]; simp [Wj]
      w1 := by omega, w23 := by omega
      clN := by rw [hP.clN]; omega
      clD := hP.clD, clW := fun _ => by omega, rd5 := hP.rd5, rw6 := by omega, dC := hP.dC
      wC := fun h => absurd h.1 (by omega)
      xN := fun h => agree_trans ha (hP.xN h)
      xD := xD_agree hS hP.xD ha
      xW := fun h => ⟨by omega, fun h' => absurd h'.1 (by omega), by omega, fun _ => by
        have hp := (hP.xW h).2.2.1 rfl
        rw [vw_nil rfl] at hp
        exact hS.postX _ _ (agree_symm ha) hp⟩
      j := fun h => by rw [hP.j h]; simp [cnt, Wj]
      r2 := fun h => by rcases hr2 h with h' | h'; exact .inl h'; omega
      r9 := hP.r9, b8 := fun _ => rfl, n1 := fun _ => rfl, w4 := by omega, b0n := hP.b0n
      frame := frame_word W_exi _ hP.frame }⟩
  · rw [hwP] at hl; simp [wlo, Instr.locked] at hl

/-! ## Flushes -/

theorem fenced_flush {g1 g2 : List Ent} {e : Ent} {c : List (List Ent)} : ∀ (b : List (List Ent)),
    Fenced (b ++ (g1 ++ e :: g2) :: c) → (∀ a ∈ b.flatten, Ent.Pass a e) → Fenced (b ++ (g1 ++ g2) :: c)
  | [], ⟨h1, h2⟩, _ => ⟨fun ⟨a, ha, hu⟩ => h1 ⟨a, List.mem_append.mpr (by
      rcases List.mem_append.mp ha with h | h; exact .inl h; exact .inr (List.mem_cons_of_mem _ h)), hu⟩, h2⟩
  | h :: b, ⟨h1, h2⟩, hp => by
    refine ⟨fun hu => ?_, fenced_flush b h2 (fun a ha => hp a (by simp; exact .inr (List.mem_flatten.mp ha)))⟩
    obtain ⟨a, ha, hua⟩ := hu
    obtain ⟨g', hg', f, hf, hm⟩ := h1 ⟨a, ha, hua⟩
    have hg'' : g' ∈ b ∨ g' = g1 ++ e :: g2 ∨ g' ∈ c := by
      have : g' ∈ b ++ (g1 ++ e :: g2) :: c := hg'
      simpa using this
    rcases hg'' with hg' | rfl | hg'
    · exact ⟨g', by simp [hg'], f, hf, hm⟩
    · simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hf | rfl | hf
      · exact ⟨g1 ++ g2, by simp, f, by simp [hf], hm⟩
      · have hpa := hp a (by simp; exact .inl ha)
        rcases hpa.2.1 with h' | h'
        · rw [hm.1] at h'; cases h'
        · rw [hm.2] at h'; cases h'
      · exact ⟨g1 ++ g2, by simp, f, by simp [hf], hm⟩
    · exact ⟨g', by simp [hg'], f, hf, hm⟩

/-- Groups of one list, around one group. -/
theorem split_at {b c bb cc : List (List Ent)} {X Y : List Ent} (h : b ++ X :: c = bb ++ Y :: cc) :
    (b = bb ∧ X = Y ∧ c = cc) ∨ (∃ a, bb = b ++ X :: a ∧ c = a ++ Y :: cc) ∨
      (∃ a, b = bb ++ Y :: a ∧ cc = a ++ X :: c) := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hb, hx⟩ | ⟨c', hb, hx⟩
  · rcases a' with _ | ⟨x, a'⟩
    · simp at hb hx; exact .inl ⟨hb.symm, hx.1, hx.2⟩
    · simp at hx; exact .inr (.inl ⟨a', by rw [hb, hx.1], hx.2⟩)
  · rcases c' with _ | ⟨x, c'⟩
    · simp at hb hx; exact .inl ⟨hb, hx.1.symm, hx.2.symm⟩
    · simp at hx; exact .inr (.inr ⟨c', by rw [hb, ← hx.1], hx.2⟩)

theorem names_E0 : Names S.ent (E0 S) := ⟨(S.ent, some 0), by simp [E0], rfl⟩

theorem mem_group {e : Ent} {g1 g2 : List Ent} {b : List (List Ent)} (h : g1 ++ e :: g2 ∈ b) : e ∈ b.flatten :=
  List.mem_flatten.mpr ⟨_, h, by simp⟩

/-- Thread 0's flush after the publication, or the worker's: the other thread's facts carry over. -/
theorem pub_flush0 {pD pW : Nat} {rD rW : Regs} {cl : Option Bool} {b0 b0' b1 : List (List Ent)} {m m' : Mem}
    (hS : S.Ok) (hP : Pub S V pD rD pW rW cl b0 b1 m) (hsub : ∀ e ∈ b0'.flatten, e ∈ b0.flatten)
    (hd : DisjG b0') (hv : vw m' b0' = vw m b0) (hw : ∀ q, ¬ S.wr q → m' q = m q)
    (hm : cl ≠ some false → m' = m) (hb0 : b0 ≠ []) : Pub S V pD rD pW rW cl b0' b1 m' := by
  have hwd : ∀ q, S.W q → get m' q = get m q := fun q hq => by unfold get; rw [hw q (not_wr_of_W hS hq)]
  have hnil : b0.flatten = [] → m' = m := fun hf => by
    have : b0'.flatten = [] := List.eq_nil_of_subset_nil (fun e he => by simpa [hf] using hsub e he)
    rw [← vw_nil (m := m') this, hv, vw_nil hf]
  exact {
    hP with
    wr0 := fun e he => hP.wr0 e (hsub e he)
    d0 := hd
    e0 := by
      rcases hf : b0'.flatten with _ | ⟨e, l⟩
      · exact .inl rfl
      · rcases hP.e0 with h | h
        · exact absurd (hsub e (by rw [hf]; simp)) (by rw [h]; simp)
        · exact .inr h
    ctr := by rw [hwd _ W_ctr]; exact hP.ctr
    exi := by rw [hwd _ W_exi]; exact hP.exi
    ent := by rw [hwd _ W_ent]; exact hP.ent
    xN := fun h => by rw [hm (by simp [h])]; exact hP.xN h
    xD := fun h => by
      refine ⟨fun h5 => ?_, fun hi => by rw [hv]; exact (hP.xD h).2.1 hi, fun h6 => by rw [hv]; exact (hP.xD h).2.2 h6⟩
      subst h5
      have hf : b0.flatten = [] := by
        rcases hP.e0 with h' | ⟨_, h' | h'⟩; exact h'; exact absurd (Nat.le_trans hS.c0 h'.1) (by omega); omega
      rw [hnil hf]; exact (hP.xD h).1 rfl
    xW := fun h => by rw [hm (by simp [h])]; exact hP.xW h
    b0n := fun h => absurd (hP.b0n h) hb0
    frame := fun q hq hq' => by rw [hw q (fun h => hq (.inr h))]; exact hP.frame q hq hq' }

theorem pub_flush1 {pD pW : Nat} {rD rW : Regs} {cl : Option Bool} {b0 b1 b1' : List (List Ent)} {m m' : Mem}
    (hS : S.Ok) (hP : Pub S V pD rD pW rW cl b0 b1 m) (hsub : ∀ e ∈ b1'.flatten, e ∈ b1.flatten)
    (hd : DisjG b1') (hv : vw m' b1' = vw m b1) (hw : ∀ q, ¬ S.wr q → m' q = m q)
    (hm : cl ≠ some true → m' = m) (hb1 : b1 ≠ []) : Pub S V pD rD pW rW cl b0 b1' m' := by
  have hwd : ∀ q, S.W q → get m' q = get m q := fun q hq => by unfold get; rw [hw q (not_wr_of_W hS hq)]
  have hnil : b1.flatten = [] → m' = m := fun hf => by
    have : b1'.flatten = [] := List.eq_nil_of_subset_nil (fun e he => by simpa [hf] using hsub e he)
    rw [← vw_nil (m := m') this, hv, vw_nil hf]
  exact {
    hP with
    wr1 := fun e he => hP.wr1 e (hsub e he)
    d1 := hd
    e1 := by
      rcases hf : b1'.flatten with _ | ⟨e, l⟩
      · exact .inl rfl
      · rcases hP.e1 with h | h
        · exact absurd (hsub e (by rw [hf]; simp)) (by rw [h]; simp)
        · exact .inr h
    ctr := by rw [hwd _ W_ctr]; exact hP.ctr
    exi := by rw [hwd _ W_exi]; exact hP.exi
    ent := by rw [hwd _ W_ent]; exact hP.ent
    xN := fun h => by rw [hm (by simp [h])]; exact hP.xN h
    xD := fun h => by rw [hm (by simp [h])]; exact hP.xD h
    xW := fun h => by
      refine ⟨fun h6 => ?_, fun hi => by rw [hv]; exact (hP.xW h).2.1 hi,
        fun h7 => by rw [hv]; exact (hP.xW h).2.2.1 h7, fun h8 => absurd (hP.b8 h8) hb1⟩
      subst h6
      have hf : b1.flatten = [] := by
        rcases hP.e1 with h' | ⟨_, h' | h'⟩; exact h'; exact absurd (Nat.le_trans hS.c0 h'.1) (by omega); omega
      rw [hnil hf]; exact (hP.xW h).1 rfl
    b8 := fun h => absurd (hP.b8 h) hb1
    n1 := fun h => absurd (hP.n1 h) hb1
    frame := fun q hq hq' => by rw [hw q (fun h => hq (.inr h))]; exact hP.frame q hq hq' }

theorem wr_off {e : Ent} (he : ∀ x ∈ e.bytes, S.wr x.1) (m : Mem) : ∀ q, ¬ S.wr q → Ent.apply m e q = m q :=
  fun q hq => apply_off e (fun x hx hxq => hq (by rw [← hxq]; exact he x hx)) m

theorem group_E0 {g1 g2 : List Ent} {e : Ent} (h : g1 ++ e :: g2 = [E0 S]) : g1 = [] ∧ e = E0 S ∧ g2 = [] := by
  rcases g1 with _ | ⟨x, g1⟩
  · simp at h; exact ⟨rfl, h.1, h.2⟩
  · simp at h

theorem flat_sub_group {g1 g2 : List Ent} {e : Ent} (b a : List (List Ent)) :
    ∀ x ∈ (b ++ (g1 ++ g2) :: a).flatten, x ∈ (b ++ (g1 ++ e :: g2) :: a).flatten := by
  intro x hx
  obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hx
  simp only [List.mem_append, List.mem_cons] at hg
  rcases hg with hg | rfl | hg
  · exact List.mem_flatten.mpr ⟨g, by simp [hg], hxg⟩
  · refine List.mem_flatten.mpr ⟨g1 ++ e :: g2, by simp, ?_⟩
    rcases List.mem_append.mp hxg with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · exact List.mem_flatten.mpr ⟨g, by simp [hg], hxg⟩

/-- **Thread 0's flush keeps the invariant**: before the publication; the publication itself (the flush of the
entry word's store); after it. -/
theorem d_flush (hS : S.Ok) {St St' : Sys TL Mem Ent Unit} {pD pW : Nat} {rD rW : Regs} {cl : Option Bool}
    (hP : Ph S V pD rD pW rW cl (St.buf 0) (St.buf 1) St.mem) (h : Flush (arch S) 0 St St') :
    ∃ cl', Ph S V pD rD pW rW cl' (St'.buf 0) (St.buf 1) St'.mem := by
  obtain ⟨-, -, hc⟩ := flush_cases h
  have hce := hS.ce; have hcn := hS.cn; have hen := hS.en
  rcases hP with ⟨hP, rfl⟩ | hP
  · have hv := flush_view h hP.d0
    obtain ⟨hsub, hd⟩ := flush_sub h hP.d0
    have hfen := hP.fenced
    rcases hc with ⟨c, hb, hb', hm⟩ | ⟨b, g1, e, g2, c, hb, hb', hm, hp⟩
    · refine ⟨none, .inl ⟨{
        hP with
        closed := by rw [hm]; exact hP.closed
        fenced := by rw [hb']; rw [hb] at hfen; exact hfen.2
        onXW := fun e he => hP.onXW e (hsub e he)
        d0 := hd
        noE := fun h e he => hP.noE h e (hsub e he)
        last := fun h3 => by
          obtain ⟨bb, cc, he, hcc, hn⟩ := hP.last h3
          rw [hb] at he
          rcases bb with _ | ⟨x, bb⟩
          · simp [E0] at he
          · simp at he
            exact ⟨bb, cc, by rw [hb', he.2], hcc, fun e he' => hn e (by simp; exact .inr (List.mem_flatten.mp he'))⟩
        view := by rw [hv]; exact hP.view
        vctr := fun h => by rw [hv]; exact hP.vctr h
        vexi := fun h => by rw [hv]; exact hP.vexi h
        frame := by rw [hm]; exact hP.frame }, rfl⟩⟩
    have heb : e ∈ (St.buf 0).flatten := by rw [hb]; simp
    by_cases hn : Names S.ent e
    · -- the publication
      have h3 : pD = 3 := by
        rcases Nat.lt_or_ge pD 3 with h' | h'
        · exact absurd hn (hP.noE (by omega) e heb)
        · have := hP.hpD; omega
      subst h3
      obtain ⟨bb, cc, he, hcc, hnb⟩ := hP.last rfl
      have he' := he; rw [hb] at he'
      rcases split_at he' with ⟨rfl, hX, rfl⟩ | ⟨a, rfl, -⟩ | ⟨a, -, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := group_E0 hX
        have hfb : Fenced b := by
          rw [he] at hfen
          refine fenced_prefix b _ hfen ?_
          rintro ⟨g, hg, f, hf, hmk⟩
          rcases List.mem_cons.mp hg with rfl | hg
          · simp [E0] at hf; subst hf; simp [Marker] at hmk
          · exact absurd (List.mem_flatten.mpr ⟨g, hg, hf⟩) (by rw [hcc]; simp)
        have hbf : b.flatten = [] := fenced_pass rfl b hfb hp
        have hf' : (St'.buf 0).flatten = [] := by
          rcases hb' with hb' | ⟨_, _, _, hb'⟩ <;> rw [hb'] <;> simp [hbf, hcc]
        have hvm : vw St'.mem (St'.buf 0) = St'.mem := vw_nil hf'
        have hm0 : get St'.mem S.ent = 0 := by rw [hm]; exact get_apply_eq _ _ _
        have hwj : ¬ Wj pW rW := wj_lo (by have := hP.hpW; omega)
        refine ⟨none, .inr {
          hpD := .inl (by omega), hpW := .inl (by have := hP.hpW; omega)
          wr0 := fun e he => by rw [hf'] at he; simp at he
          wr1 := by rw [hP.b1]; exact nilWr
          d0 := hd, d1 := by rw [hP.b1]; exact nilD
          e0 := .inl hf', e1 := .inl (by rw [hP.b1]; rfl)
          ctr := by
            have := hP.vctr (by omega); rw [← hv, hvm] at this; rw [this]
            simp [cnt]; have := hP.hpW; omega
          exi := by
            have := hP.vexi (by omega); rw [← hv, hvm] at this; rw [this]
            simp [cnt]; have := hP.hpW; omega
          ent := by rw [hm0, cnt_false hwj]; simp
          w1 := fun h => .inr (hP.w1 h)
          w23 := fun h => by have := hP.hpW; omega
          clN := by simp; have := hP.hpW; omega
          clD := by simp, clW := by simp, rd5 := by omega
          rw6 := fun h => by have := hP.hpW; omega
          dC := fun h => absurd (Nat.le_trans hS.c0 h.1) (by omega)
          wC := fun h => absurd (Nat.le_trans hS.c0 h.1) (by have := hP.hpW; omega)
          xN := fun _ => by have := hP.view; rw [← hv, hvm] at this; exact this
          xD := by simp, xW := by simp
          j := by omega, r2 := by omega, r9 := by omega
          b8 := fun h => by have := hP.hpW; omega
          n1 := fun _ => hP.b1
          w4 := fun h => by have := hP.hpW; omega
          b0n := by omega
          frame := fun q hq hq' => by
            rw [hm, show E0 S = ⟨[(S.ent, some 0)], false, false⟩ from rfl,
              apply_ne _ _ (fun h' : S.ent = q => hq' (h' ▸ W_ent))]; exact hP.frame q hq hq' }⟩
      · exact absurd hn (hnb e (by simp))
      · exact absurd (List.mem_flatten.mpr ⟨_, by simp, (by simp : e ∈ g1 ++ e :: g2)⟩ : e ∈ (a ++ (g1 ++ e :: g2) :: c).flatten)
          (by rw [hcc]; simp)
    · -- another entry lands: still before the publication
      have hoff : ∀ x ∈ e.bytes, x.1 ≠ S.ent := fun x hx hxe => hn ⟨x, hx, hxe⟩
      refine ⟨none, .inl ⟨{
        hP with
        closed := by rw [hm]; unfold get; rw [apply_off e hoff]; exact hP.closed
        fenced := by
          rw [hb] at hfen
          rcases hb' with hb' | ⟨rfl, rfl, rfl, hb'⟩
          · rw [hb']; exact fenced_flush b hfen hp
          · rw [hb']; exact hfen.2
        onXW := fun e he => hP.onXW e (hsub e he)
        d0 := hd
        noE := fun h e he => hP.noE h e (hsub e he)
        last := fun h3 => by
          obtain ⟨bb, cc, he, hcc, hnb⟩ := hP.last h3
          have he' := he; rw [hb] at he'
          rcases split_at he' with ⟨-, hX, -⟩ | ⟨a, rfl, rfl⟩ | ⟨a, -, rfl⟩
          · exact absurd ((group_E0 hX).2.1 ▸ names_E0) hn
          · rcases hb' with hb' | ⟨rfl, rfl, rfl, hb'⟩
            · refine ⟨b ++ (g1 ++ g2) :: a, cc, by rw [hb']; simp, hcc, fun x hx => hnb x ?_⟩
              have := flat_sub_group (e := e) b a x hx; simpa using this
            · refine ⟨a, cc, by rw [hb'], hcc, fun x hx => hnb x (by simp; exact .inr (List.mem_flatten.mp hx))⟩
          · exact absurd (List.mem_flatten.mpr ⟨_, by simp, (by simp : e ∈ g1 ++ e :: g2)⟩ :
              e ∈ (a ++ (g1 ++ e :: g2) :: c).flatten) (by rw [hcc]; simp)
        view := by rw [hv]; exact hP.view
        vctr := fun h => by rw [hv]; exact hP.vctr h
        vexi := fun h => by rw [hv]; exact hP.vexi h
        frame := fun q hq hq' => by
          rw [hm, apply_off e (fun x hx hxq => by
            rcases hP.onXW e heb x hx with h | h | h | h
            · exact hq (hxq ▸ h)
            · exact hq' (.inl (hxq ▸ h.symm ▸ rfl))
            · exact hq' (.inr (.inl (hxq ▸ h.symm ▸ rfl)))
            · exact hq' (.inr (.inr (.inl (hxq ▸ h.symm ▸ rfl)))))]
          exact hP.frame q hq hq' }, rfl⟩⟩
  · have hv := flush_view h hP.d0
    obtain ⟨hsub, hd⟩ := flush_sub h hP.d0
    refine ⟨cl, .inr ?_⟩
    rcases hc with ⟨c, hb, hb', hm⟩ | ⟨b, g1, e, g2, c, hb, hb', hm, hp⟩
    · exact pub_flush0 hS hP hsub hd hv (fun q _ => by rw [hm]) (fun _ => hm) (by rw [hb]; simp)
    · have heb : e ∈ (St.buf 0).flatten := by rw [hb]; simp
      refine pub_flush0 hS hP hsub hd hv (by rw [hm]; exact wr_off (hP.wr0 e heb) _) (fun hcl => ?_)
        (by rw [hb]; simp)
      rcases hP.e0 with h' | ⟨h', _⟩
      · rw [h'] at heb; simp at heb
      · exact absurd h' hcl

/-- **The worker's flush keeps the invariant.** -/
theorem w_flush (hS : S.Ok) {St St' : Sys TL Mem Ent Unit} {pD pW : Nat} {rD rW : Regs} {cl : Option Bool}
    (hP : Ph S V pD rD pW rW cl (St.buf 0) (St.buf 1) St.mem) (h : Flush (arch S) 1 St St') :
    Ph S V pD rD pW rW cl (St.buf 0) (St'.buf 1) St'.mem := by
  obtain ⟨-, -, hc⟩ := flush_cases h
  rcases hP with ⟨hP, rfl⟩ | hP
  · rcases hc with ⟨c, hb, -⟩ | ⟨b, g1, e, g2, c, hb, -⟩ <;> rw [hP.b1] at hb <;> simp at hb
  · have hv := flush_view h hP.d1
    obtain ⟨hsub, hd⟩ := flush_sub h hP.d1
    refine .inr ?_
    rcases hc with ⟨c, hb, hb', hm⟩ | ⟨b, g1, e, g2, c, hb, hb', hm, hp⟩
    · exact pub_flush1 hS hP hsub hd hv (fun q _ => by rw [hm]) (fun _ => hm) (by rw [hb]; simp)
    · have heb : e ∈ (St.buf 1).flatten := by rw [hb]; simp
      refine pub_flush1 hS hP hsub hd hv (by rw [hm]; exact wr_off (hP.wr1 e heb) _) (fun hcl => ?_)
        (by rw [hb]; simp)
      rcases hP.e1 with h' | ⟨h', _⟩
      · rw [h'] at heb; simp at heb
      · exact absurd h' hcl

/-! ## Every move -/

theorem thr_mk {l : TL} {w : Bool} (hw : l.w = w) :
    (some (⟨l, 0, .run⟩ : Thr TL)) = some ⟨⟨w, l.pc, l.r⟩, 0, .run⟩ := by
  cases l; simp_all

theorem step_thr {St St' : Sys TL Mem Ent Unit} {i : Nat} (h : Step (arch S) i St St') : ∃ t, St.thr i = some t := by
  cases h <;> exact ⟨_, by assumption⟩

/-- **Every move keeps the site's invariant.** -/
theorem inv_move (hS : S.Ok) (hV : S.Pre V) {St St' : Sys TL Mem Ent Unit} {i : Nat} (h : Inv S V St)
    (hm : Step (arch S) i St St' ∨ Flush (arch S) i St St') : Inv S V St' := by
  obtain ⟨pD, rD, pW, rW, cl, h0, h1, hj, hP⟩ := h
  rcases hm with hs | hf
  · by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨hh, ⟨hl, rfl⟩ | ⟨hl, hb, rfl⟩⟩ := step_cases hs h0 rfl
      · obtain ⟨cl', hP'⟩ := d_exec hS hV hP hl hh
        refine ⟨_, _, pW, rW, cl', thr_mk (next_w _ _), h1, fun j hj' => ?_, hP'⟩
        simp only [Sys.set, show j ≠ 0 by omega, if_false]; exact hj j hj'
      · obtain ⟨cl', hP'⟩ := d_direct hS hP hb hl
        refine ⟨_, _, pW, rW, cl', thr_mk (next_w _ _), h1, fun j hj' => ?_, hP'⟩
        simp only [Sys.set, show j ≠ 0 by omega, if_false]; exact hj j hj'
    by_cases hi1 : i = 1
    · subst hi1
      obtain ⟨hh, ⟨hl, rfl⟩ | ⟨hl, hb, rfl⟩⟩ := step_cases hs h1 rfl
      · obtain ⟨cl', hP'⟩ := w_exec hS hV hP hl hh
        refine ⟨pD, rD, _, _, cl', h0, thr_mk (next_w _ _), fun j hj' => ?_, hP'⟩
        simp only [Sys.set, show j ≠ 1 by omega, if_false]; exact hj j hj'
      · obtain ⟨cl', hP'⟩ := w_direct hS hP hb hl
        refine ⟨pD, rD, _, _, cl', h0, thr_mk (next_w _ _), fun j hj' => ?_, hP'⟩
        simp only [Sys.set, show j ≠ 1 by omega, if_false]; exact hj j hj'
    · obtain ⟨t, ht⟩ := step_thr hs
      rw [(hj i (by omega)).1] at ht; cases ht
  · by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨hthr, hbj, -⟩ := flush_cases hf
      obtain ⟨cl', hP'⟩ := d_flush hS hP hf
      refine ⟨pD, rD, pW, rW, cl', by rw [hthr]; exact h0, by rw [hthr]; exact h1,
        fun j hj' => by rw [hthr, hbj j (by omega)]; exact hj j hj', ?_⟩
      rw [hbj 1 (by omega)]; exact hP'
    by_cases hi1 : i = 1
    · subst hi1
      obtain ⟨hthr, hbj, -⟩ := flush_cases hf
      have hP' := w_flush hS hP hf
      refine ⟨pD, rD, pW, rW, cl, by rw [hthr]; exact h0, by rw [hthr]; exact h1,
        fun j hj' => by rw [hthr, hbj j (by omega)]; exact hj j hj', ?_⟩
      rw [hbj 0 (by omega)]; exact hP'
    · obtain ⟨-, -, hc⟩ := flush_cases hf
      have hb := (hj i (by omega)).2
      rcases hc with ⟨c, hb', -⟩ | ⟨b, g1, e, g2, c, hb', -⟩ <;> rw [hb] at hb' <;> simp at hb'

end Csl2.Pool
