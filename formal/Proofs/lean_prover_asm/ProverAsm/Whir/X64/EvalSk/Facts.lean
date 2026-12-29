module

public import ProverAsm.Commit.X64.RegionsRo
public import ProverAsm.Whir.X64.EvalSk.Contract
public import ProverAsm.Whir.X64.EvalSk.Cuts
public import ProverAsm.Whir.X64.HeapFn

/-!
# `eval_sk_at_vks`: the entry and the regions every cut has

Every cut's first fourteen regions are `rs0`: the frame, the result, the three GOT slots, the nine constants. Their
bases are ghosts below 30, which no edge changes (`GB`); each is the frame or bytes the function does not own but may
read (`std_reg`). `entry_at` puts the call's state at the entry cut.
-/

namespace ProverAsm.Whir.X64.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Whir.X64.HeapFn

@[expose] public section

/-- The state at a cut: 64 bytes of frame. -/
abbrev AtS [Host] (k : Nat) (m0 : MachineData) (σ0 : RtState) (S : Nat) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtH k m0 64 σ0 S c P g st

/-- A cut whose first regions are `rs0`. -/
def Std (c : Cut2) : Bool := c.rs.take 14 == rs0 && c.labels == labsAt && c.dirty == [(0, 0, 64)]

/-- The bases of the regions every cut has. -/
def GB [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 17 = rspOf m0 - BitVec.ofNat 64 64 ∧ g 5 = reg m0 .rdi ∧
    ∀ (j : Nat) (l : Label × Nat), labs[j]? = some l → g (18 + j) = (Kraken.label! l.1).toBitVec

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 64 labs

/-- A literal's value. -/
def litOf : Sym → Nat
  | .lit v => v
  | _ => 0

end

public section

theorem labs_eq : labs = gotLabs syms ++ evalSkTables.map fun t => (t.1, t.2.length) := by decide

theorem labW_eq : labW = gotWords 1 syms ++ labW.drop 3 := by decide

/-- The constants' words are their tables' bytes. -/
theorem labW_bytes : ∀ w ∈ labW.drop 3, w.v = .lit (litOf w.v) ∧ 5 ≤ w.r ∧ w.r ≤ 13 ∧ ∀ i < w.n,
    (evalSkTables[w.r - 5]?.bind fun t => t.2[w.off + i]?) = some (byteOf (BitVec.ofNat 64 (litOf w.v)) i) := by
  decide +kernel

theorem GB.sub [Kraken.Labels] {m0 : MachineData} {g g' : Nat → BitVec 64} (h : GB m0 g) (he : ∀ j < 30, g' j = g j) :
    GB m0 g' := by
  refine ⟨(he 17 (by decide)).trans h.1, (he 5 (by decide)).trans h.2.1, fun j l hl => ?_⟩
  have : j < labs.length := by
    rcases Nat.lt_or_ge j labs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hl; cases hl
  have hlen : labs.length = 12 := by decide
  exact (he _ (by omega)).trans (h.2.2 j l hl)

section
variable [Host] {k : Nat} {rt : Runtime} {S N : Nat} {σ0 σ : RtState} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

theorem gb_entry : GB m0 (g0 m0) := by
  refine ⟨?_, ?_, fun j l hl => ?_⟩
  · rw [g0, entryG_low (by decide)]; rfl
  · rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 64 .rdi
  · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hl
    unfold g0 entryG
    rw [dite_eq_left ⟨by omega, by omega⟩]
    simp only [show 18 + j - 18 = j by omega]

theorem std_rs (hc : Std c = true) {r : Nat} (hr : r < 14) : c.rs[r]? = rs0[r]? := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1, List.getElem?_take_of_lt hr]

theorem std_frame (hc : Std c = true) : c.rs[0]? = some (17, 64 + 8) := std_rs hc (by decide)

theorem std_dirty (hc : Std c = true) : c.dirty = [(0, 0, 64)] := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.2

theorem gb_of (hA : AtS k m0 σ0 S c P g st) (hc : Std c = true) : GB m0 g := by
  refine ⟨base17 hA, hA.fixed.regs .rdi, fun j l hl => ?_⟩
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  have hj12 : j < 12 := hj
  have hlab : c.labels = labsAt := by
    simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.2
  have hk : ∀ j < 12, ∀ h : j < labs.length,
      labsAt.lookup labs[j].1 = some (2 + j) ∧ (rs0[2 + j]?).map (·.1) = some (18 + j) := by decide +kernel
  obtain ⟨h1, h2⟩ := hk j hj12 hj
  have hb := hA.m.labels labs[j].1 (2 + j) (by
    show c.S.labels.lookup _ = _
    simp only [Cut2.S, init]
    rw [hlab]
    exact h1)
  rw [← hb]
  obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.mp h2
  have hreg : (c.envAt k g st.data).regions[2 + j]? = some (g (18 + j), q.2) := by
    show (c.regions g)[2 + j]? = _
    rw [Cut.regions_get, std_rs hc (by omega), hq, Option.map_some, hq']
  exact (Env.base_eq hreg).symm

/-! ## The precondition -/

theorem pre_got (hpre : EvalSkPre rt S σ0 N m0) : GotAt m0 S [] syms ∧
    ∀ l ∈ syms, ∀ i < 8, ¬σ0.own (off (gotAddr l) i) :=
  ProverAsm.Bus.X64.gotAt_of_regions (rs := []) hpre.1 ⟨fun _ h => (List.not_mem_nil h).elim, .nil⟩ (by decide)

/-- **A label region's bytes** are the function's to read, and do not wrap. -/
theorem lab_mine (hpre : EvalSkPre rt S σ0 N m0) {l : Label × Nat} (hl : l ∈ labs) :
    0 < l.2 ∧ NoWrap (Kraken.label! l.1).toBitVec l.2 ∧
      ∀ i < l.2, Mine σ0 S m0 ((Kraken.label! l.1).toBitVec + BitVec.ofNat 64 i) := by
  rw [labs_eq, List.mem_append] at hl
  rcases hl with hl | hl
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hg, hno⟩ := pre_got hpre
    obtain ⟨-, hnw, hap, -⟩ := hg.1 s hs
    exact ⟨by decide, hnw, fun i hi => ProverAsm.Commit.X64.Finish.mineF_of_region hpre.1 (GotAt.mapped hg hs)
      ⟨hnw, hap⟩ (hno s hs) (fun _ _ h => h) hi⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    obtain ⟨⟨hnw, hap⟩, hno, -⟩ := hpre.2.2.2.2.2.2.2.1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hmap := (hpre.2.2.2.2.2.1 t ht).2.1
    refine ⟨(by decide : ∀ t ∈ evalSkTables, 0 < t.2.length) t ht, hnw, fun i hi => ?_⟩
    exact ProverAsm.Commit.X64.Finish.mineF_of_region hpre.1 hmap ⟨hnw, hap⟩ hno (fun _ _ h => h) hi

/-- The result's bytes are the function's. -/
theorem out_mine (hpre : EvalSkPre rt S σ0 N m0) {i : Nat} (hi : i < 24) :
    Mine σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
  region_mine hpre.1 hpre.2.2.2.2.2.2.1 (r := (reg m0 .rdi, 24)) (List.mem_singleton_self _) hpre.2.2.1 hi

theorem out_nw (hpre : EvalSkPre rt S σ0 N m0) : NoWrap (reg m0 .rdi) 24 :=
  (hpre.2.2.2.2.2.2.1.1 (reg m0 .rdi, 24) (List.mem_singleton_self _)).1.1

/-- The frame's region. -/
theorem frame_reg (hg : GB m0 g) (hc : Std c = true) :
    (c.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 64, 64 + 8) := by
  rw [Cut.regions_get, std_rs hc (by decide), ← hg.1]
  rfl

/-- The result's region. -/
theorem out_reg (hg : GB m0 g) (hc : Std c = true) : (c.regions g)[1]? = some (reg m0 .rdi, 24) := by
  rw [Cut.regions_get, std_rs hc (by decide), ← hg.2.1]
  rfl

/-- A label region. -/
theorem lab_reg (hg : GB m0 g) (hc : Std c = true) {j : Nat} (hj : j < 12) :
    ∃ l ∈ labs, (c.regions g)[j + 2]? = some ((Kraken.label! l.1).toBitVec, l.2) := by
  have hk : ∀ j < 12, rs0[j + 2]? = (labs[j]?).map fun l => (18 + j, l.2) := by decide +kernel
  have hl := List.getElem?_eq_getElem (l := labs) (i := j) hj
  refine ⟨_, List.getElem_mem hj, ?_⟩
  rw [Cut.regions_get, std_rs hc (by omega), hk j hj, hl, ← hg.2.2 j _ hl]
  rfl

/-- **The regions every cut has but the frame**: bytes the function only reads until the exit. -/
theorem std_mine (hpre : EvalSkPre rt S σ0 N m0) (hg : GB m0 g) (hc : Std c = true) {r : Nat} (h1 : 1 ≤ r)
    (hr : r < 14) {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    0 < n ∧ NoWrap b n ∧ ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  match r, h1 with
  | 1, _ =>
    rw [out_reg hg hc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, out_nw hpre, fun i hi => out_mine hpre hi⟩
  | j + 2, _ =>
    obtain ⟨l, hl, hj⟩ := lab_reg hg hc (j := j) (by omega)
    rw [hj, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact lab_mine hpre hl

/-- The frame does not wrap. -/
theorem frame_nw (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S) :
    NoWrap (rspOf m0 - BitVec.ofNat 64 64) (64 + 8) := by
  have hS0 := hpre.1.1.1
  have hS1 := hpre.1.1.2.1
  unfold NoWrap
  rw [toNat_sub_ofNat (by omega)]
  omega

/-- A frame byte is on the stack. -/
theorem frame_ret (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S) {i : Nat} (hi : i < 64 + 8) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i) := by
  have := frame_nw hpre hS
  unfold NoWrap at this
  refine frame_byte hpre.1 hS (lo := 0) (hi := 72) (by decide) ?_
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The regions every cut has**: the frame, or bytes the function only reads until the exit. -/
theorem std_reg (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S) (hg : GB m0 g) (hc : Std c = true) {r : Nat}
    (hr : r < 14) {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    0 < n ∧ NoWrap b n ∧ ((b = rspOf m0 - BitVec.ofNat 64 64 ∧ n = 64 + 8) ∨
      ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i)) := by
  rcases Nat.eq_zero_or_pos r with rfl | h1
  · rw [frame_reg hg hc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, frame_nw hpre hS, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨h0, h2, h3⟩ := std_mine hpre hg hc h1 hr h
    exact ⟨h0, h2, .inr h3⟩

/-- The regions every cut has hold bytes in use at the entry. -/
theorem std_nb (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S) (hg : GB m0 g) (hc : Std c = true) {r : Nat}
    (hr : r < 14) {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    0 < n ∧ NoWrap b n ∧ ∀ i < n, Nb σ0 m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨h0, h1, h2⟩ := std_reg hpre hS hg hc hr h
  refine ⟨h0, h1, fun i hi => ?_⟩
  rcases h2 with ⟨rfl, rfl⟩ | h2
  · exact stack_nb hpre.1 (frame_ret hpre hS hi)
  · exact (h2 i hi).nb

/-- **The constants the code loads with an aligned move are aligned.** -/
theorem alignB_ok (hpre : EvalSkPre rt S σ0 N m0) (hg : GB m0 g) (hc : Std c = true) (hb : c.bounds = alignB)
    (d : MachineData) : ∀ q ∈ c.bounds, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  have key : ∀ r j t, r = j + 5 → j < 9 → evalSkTables[j]? = some t →
      (c.envAt k g d).base r = (Kraken.label! t.1).toBitVec := fun r j t hr hj ht => by
    subst hr
    have hk : ∀ j < 9, rs0[j + 5]? = (evalSkTables[j]?).map (fun t => (21 + j, t.2.length)) ∧
        labs[3 + j]? = (evalSkTables[j]?).map (fun t => (t.1, t.2.length)) := by decide +kernel
    obtain ⟨h1, h2⟩ := hk j hj
    rw [ht] at h1 h2
    have hr : (c.envAt k g d).regions[j + 5]? = some (g (21 + j), t.2.length) := by
      show (c.regions g)[j + 5]? = _
      rw [Cut.regions_get, std_rs hc (by omega), h1]
      rfl
    rw [Env.base_eq hr, show 21 + j = 18 + (3 + j) by omega]
    exact hg.2.2 _ _ h2
  have e5 := key 5 0 _ rfl (by decide) rfl
  have e13 := key 13 8 _ rfl (by decide) rfl
  have h5 := (hpre.2.2.2.2.2.1 (".LCPI685_0", [1, 2, 3, 4].flatMap wordBytes) (by decide +kernel)).1.2
  have h13 := (hpre.2.2.2.2.2.1 (".LCPI685_8", shuffleB) (by decide +kernel)).1.2
  rw [show tableAlign (".LCPI685_0", [1, 2, 3, 4].flatMap wordBytes).1 = 32 by decide +kernel] at h5
  rw [show tableAlign (".LCPI685_8", shuffleB).1 = 16 by decide +kernel] at h13
  rw [hb]
  intro q hq
  simp only [alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hand : ∀ (x : BitVec 64) (n : Nat), n ≤ 63 → x.toNat % 2 ^ n = 0 →
      (BinOp.apply .and .W64 (x + BitVec.ofInt 64 0) (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1 := fun x n hn h => by
    have hp : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hn
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod, h]
    decide
  rcases hq with rfl | rfl
  · have := hand _ 5 (by decide) h5
    rw [← e5] at this
    exact this
  · have := hand _ 4 (by decide) h13
    rw [← e13] at this
    exact this

/-! ## The entry -/

/-- The entry's regions, its frame, the result and the label regions. -/
theorem entry_std : Std entry = true := by decide +kernel

theorem entry_nil {r : Nat} (hr : 14 ≤ r) (g : Nat → BitVec 64) : (entry.regions g)[r]? = none := by
  rw [Cut.regions_get, List.getElem?_eq_none (show entry.rs.length ≤ r from hr)]
  rfl

theorem entry_wf (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  have lt14 : ∀ {r b n}, (entry.regions (g0 m0))[r]? = some (b, n) → r < 14 := fun {r _ _} h => by
    rcases Nat.lt_or_ge r 14 with h' | h'
    · exact h'
    · rw [entry_nil h'] at h; cases h
  refine ⟨fun r b n hb => (std_nb hpre hS gb_entry entry_std (lt14 hb) hb).2.1,
    fun r b n hb i hi => ((std_nb hpre hS gb_entry entry_std (lt14 hb) hb).2.2 i hi).1,
    fun r r' b b' n n' hro hne hb hb' => ?_⟩
  have hb2 : (entry.regions (g0 m0))[r]? = some (b, n) := hb
  have hb2' : (entry.regions (g0 m0))[r']? = some (b', n') := hb'
  have hr2 : r < 2 := by
    by_contra h
    exact hro ((by decide : ∀ r < 14, 2 ≤ r → r ∈ roL) r (lt14 hb2) (by omega))
  have hfr : ∀ {r b n}, 1 ≤ r → (entry.regions (g0 m0))[r]? = some (b, n) →
      Apart (rspOf m0 - BitVec.ofNat 64 64) (64 + 8) b n := fun h1 h => by
    obtain ⟨h0, hw, hM⟩ := std_mine hpre gb_entry entry_std h1 (lt14 h) h
    exact apart_of_bytes (frame_nw hpre hS) hw (by decide) h0 fun i hi j hj he =>
      (hM j hj).2.2.1 (he ▸ frame_ret hpre hS hi)
  match r, r', hr2, hne with
  | 0, 0, _, hne => exact absurd rfl hne
  | 1, 1, _, hne => exact absurd rfl hne
  | 0, j + 1, _, _ =>
    rw [frame_reg gb_entry entry_std, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact hfr (by omega) hb2'
  | 1, 0, _, _ =>
    rw [frame_reg gb_entry entry_std, Option.some.injEq, Prod.mk.injEq] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    exact ProverAsm.Commit.X64.Apart.symm (hfr (by decide) hb2)
  | 1, j + 2, _, _ =>
    rw [out_reg gb_entry entry_std, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    have hj := lt14 hb2'
    obtain ⟨l, hmem, hl⟩ := lab_reg gb_entry entry_std (j := j) (by omega)
    rw [hl, Option.some.injEq, Prod.mk.injEq] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    rw [labs_eq, List.mem_append] at hmem
    refine ProverAsm.Commit.X64.Apart.symm ?_
    rcases hmem with hmem | hmem
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
      exact ProverAsm.Bus.X64.slot_apart (out_nw hpre) (by decide) fun i hi =>
        (hpre.2.2.2.2.2.2.1.1 (reg m0 .rdi, 24) (List.mem_singleton_self _)).2.2 s
          ((by decide : ∀ s ∈ syms, s ∈ runtimeSyms) s hs) i hi
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
      exact hpre.2.2.2.2.2.2.2.2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩) _ (List.mem_singleton_self _)
  | _ + 2, _, h, _ => omega

/-- **At the entry.** -/
theorem entry_at (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S) :
    AtS k m0 σ0 S entry (fun _ d => Run rt σ0 m0 σ0 d) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hrt := hpre.1
  refine At2.toRel (At2.entry2b (entry_wf hpre hS) (fun w hw i hi => ?_)
    (fun r b n hr i hi => ?_) (alignB_ok hpre gb_entry entry_std rfl m0)
    ⟨hpre.2.1, ⟨hrt.2.1, ⟨hrt.2.2.1, hrt.2.2.2.2.1, rfl, rfl⟩, fun _ h => .inl h⟩, HoleKept.refl _⟩)
  · rw [labW_eq, List.mem_append] at hw
    rcases hw with hw | hw
    · simp only [gotWords, List.mem_mapIdx] at hw
      obtain ⟨j, hj, rfl⟩ := hw
      have hj3 : j < 3 := hj
      have hb := entry_label_base (fsz := 64) (rest := [(5, 24)]) (labs := labs) (lw := labW) (ret := 12) (ro := roL)
        (bd := alignB) (m0 := m0) (k := k) (j := j) (by have : labs.length = 12 := by decide
                                                        omega)
      simp only [List.length_singleton] at hb
      rw [hb, Nat.zero_add]
      have hl : ∀ j (h : j < 3), (labs[j]'(by have : labs.length = 12 := by decide
                                              omega)).1 = gotLabel syms[j] := by decide
      rw [hl j hj3]
      exact (pre_got hpre).1.byte (List.getElem_mem hj) hi
    · obtain ⟨hv, h5, h13, hby⟩ := labW_bytes w hw
      have hlen : labs.length = 12 := by decide
      have hb := entry_label_base (fsz := 64) (rest := [(5, 24)]) (labs := labs) (lw := labW) (ret := 12) (ro := roL)
        (bd := alignB) (m0 := m0) (k := k) (j := w.r - 2) (by omega)
      simp only [List.length_singleton] at hb
      rw [show 1 + 1 + (w.r - 2) = w.r by omega] at hb
      rw [hb, hv]
      have hby := hby i hi
      cases ht : evalSkTables[w.r - 5]? with
      | none => rw [ht] at hby; cases hby
      | some t =>
        rw [ht, Option.bind_some] at hby
        obtain ⟨hlt, hbe⟩ := List.getElem?_eq_some_iff.mp hby
        have hk : ∀ j < 9, labs[3 + j]? = (evalSkTables[j]?).map (fun t => (t.1, t.2.length)) := by decide +kernel
        have hl := hk (w.r - 5) (by omega)
        rw [ht, show 3 + (w.r - 5) = w.r - 2 by omega, Option.map_some] at hl
        obtain ⟨-, hl⟩ := List.getElem?_eq_some_iff.mp hl
        rw [hl, (hpre.2.2.2.2.2.1 t (List.mem_of_getElem? ht)).1.1 (w.off + i) hlt, hbe]
        rfl
  · have h14 : r < 14 := by
      rcases Nat.lt_or_ge r 14 with h' | h'
      · exact h'
      · rw [show (entry.regions (g0 m0))[r]? = none from entry_nil h' _] at hr; cases hr
    obtain ⟨-, -, h⟩ := std_reg hpre hS gb_entry entry_std h14 hr
    rcases h with ⟨rfl, rfl⟩ | h
    · have := frame_nw hpre hS
      have hS0 := hrt.1.1
      have hlo := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
      unfold NoWrap at this
      refine (ProverAsm.Commit.X64.Finish.frame_ok hrt hS (fun _ h => h.elim) ?_ ?_).2.2 <;>
      · rw [toNat_add_ofNat _ _ (by omega)]
        omega
    · exact (h i hi).not_out hrt

end

end

end ProverAsm.Whir.X64.EvalSk
