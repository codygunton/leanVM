module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Args.Group
public import ProverX64V3Clmul.Execute.SegRun.Args.Model
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksProbe

/-!
# `merge`'s links in `segments::run` (x86-64): the insert's slot

A key that memory's links do not hold, a slot free (`2914`): hashbrown's `find_insert_slot` (`2914` to `2928`).

- `LX.Ins`: the insert's registers at a cut; `LX.InsG`: at a group of the probe (`2916`, `2990`); `LX.InsS`: at a slot
  (`2924`, `3009`); `LX.InsW`: the slot found, its old control byte read (`2928`);
- `LX.slot_walk`: from `2914` to `2928`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Runtime.HashTable (foldHash32)

open ProverAsm.Runtime.HashTable.RawTable (firstSpecial_some firstSpecial_none probeAt_le)

open ProverX64V3Clmul.Execute.SegmentsRun

open ProverX64V3Clmul.Execute.Links hiding grpL zeroOf eval_zeroOf toNat_ofNat_toNat

open ProverX64V3Clmul.Execute.SegRun.Args (bit_top top_lt first_ctz eval_cz cz probe_ends slotFrom_first)

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL zeroOf eval_zeroOf)

open ProverX64V3Clmul.Pool.Fixups (toNat_ofNat_toNat and_mask_mod eval_zext8)

@[expose] public section

namespace LX

variable [Host] (X : LX)

/-- **The insert's registers** at directive `i`: the table, the key; no such key, a slot free. -/
structure Ins (i : Nat) (s : LG) (st : MachineState) : Prop where
  at' : X.c.At i st
  inn : X.In s st.data
  rax : st.data.regs.get64 .rax = s.ctrl
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 s.g.mask
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 X.key.toNat
  none : s.mp X.key = Option.none
  room : 0 < s.g.growth

/-- **At group `n` of the insert's probe**, no special byte in the groups before. -/
structure InsG (i : Nat) (s : LG) (n : Nat) (st : MachineState) : Prop where
  ins : X.Ins i s st
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (s.g.probeAt (foldHash32 X.key) n)
  before : ∀ n' < n, s.g.firstSpecial (s.g.probeAt (foldHash32 X.key) n') = Option.none
  rsi : i = 2990 → st.data.regs.get64 .rsi = BitVec.ofNat 64 (16 * n)

/-- **At the slot `v`** (RDX) that the probe finds; at `3009` the one `find_insert_slot` gives. -/
structure InsS (i : Nat) (s : LG) (v : Nat) (st : MachineState) : Prop where
  ins : X.Ins i s st
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 v
  le : v ≤ s.g.mask
  slot : s.g.findInsertSlot (foldHash32 X.key) = some (s.g.fixup v)
  fix : i = 3009 → ¬ s.g.Full v

/-- **At `2928`**: the slot `I` that `find_insert_slot` gives, its old control byte in RSI. -/
structure InsW (s : LG) (I : Nat) (st : MachineState) : Prop where
  ins : X.Ins 2928 s st
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 I
  slot : s.g.findInsertSlot (foldHash32 X.key) = some I
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (s.g.ctrl I).toNat

end LX

end

public section

section

variable [Host] {E : Env}

/-- `jns`: the control byte's top bit. -/
theorem eval_jnsL {b : UInt8} (h : byteL.eval E = BitVec.ofNat 64 b.toNat) :
    (SBool.not (.msb .W8 (.bin .and .W8 byteL byteL))).eval E = decide (b.toNat < 0x80) := by
  have hb := UInt8.toNat_lt b
  have h1 : low .W8 ((Sym.bin .and .W8 byteL byteL).eval E) = BitVec.ofNat 8 b.toNat := by
    show low .W8 (BinOp.apply .and .W8 (byteL.eval E) (byteL.eval E)) = _
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, BitVec.and_self, toNat_low, toNat_ext, BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [SBool.eval, h1]
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, ← decide_not]
  apply decide_eq_decide.mpr
  show ¬ (2 ^ (8 - 1) ≤ b.toNat) ↔ _
  omega

/-- The byte of region `16`. -/
theorem eval_byteL {a : BitVec 64} {b : UInt8} (h16 : E.base 16 = a) (hb : E.mem0.get? a = some b) :
    byteL.eval E = BitVec.ofNat 64 b.toNat := by
  refine eval_zext8 (r := 16) (o := 0) ?_ (UInt8.toNat_lt _)
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h16, wordOf, List.range_one, List.map_singleton, List.sum_singleton,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero, hb]
  simp

end

variable [Host] {X : LX} {s : LG} {n v : Nat} {st : MachineState} {R : MachineState → Prop} {i : Nat}

/-- With room for an entry the table is an allocated one. -/
theorem LX.Ins.mask_ne (h : X.Ins i s st) : s.g.mask ≠ 0 := fun h0 ↦ by
  have h1 := (h.inn.lh.tab.rep.empty h0).2.1
  have h2 := h.room
  omega

/-- The probe's group is before the first with an `EMPTY` byte. -/
theorem LX.InsG.lt (h : X.InsG i s n st) : n < s.g.mask + 1 := by
  obtain ⟨n0, hn0, j, hj, he⟩ := probe_ends h.ins.inn.lh.tab.rep (foldHash32 X.key)
  refine Nat.lt_of_le_of_lt (Nat.le_of_not_lt fun hlt ↦ ?_) hn0
  have h1 := firstSpecial_none (h.before n0 hlt) j hj
  rw [he] at h1
  exact absurd h1 (by decide)

/-- **A group's special bytes**: their mask zero where there are none, else the slot its lowest bit gives. -/
theorem LX.InsG.spec (h : X.InsG i s n st) {E : Env} (h0 : E.mem0 = st.data.dmem)
    (hb : E.base 16 = s.ctrl + BitVec.ofNat 64 (s.g.probeAt (foldHash32 X.key) n))
    (h78 : E.vars 78 = BitVec.ofNat 64 (s.g.probeAt (foldHash32 X.key) n))
    (h91 : E.vars 91 = BitVec.ofNat 64 s.g.mask) :
    (zeroOf specL).eval E = decide ((specL.eval E).toNat = 0) ∧
    ((specL.eval E).toNat = 0 → s.g.firstSpecial (s.g.probeAt (foldHash32 X.key) n) = none) ∧
    ((specL.eval E).toNat ≠ 0 → ∃ v, (idxS (.var 78) specL (.var 91)).eval E = BitVec.ofNat 64 v ∧
      v ≤ s.g.mask ∧ s.g.findInsertSlot (foldHash32 X.key) = some (s.g.fixup v)) := by
  have hgB := h.ins.inn.group h0 hb (probeAt_le s.g _ n)
  have hlt : (specL.eval E).toNat < 2 ^ 16 := top_lt _
  obtain ⟨f0, f1⟩ := first_ctz (t := s.g) (bit_top hgB) hlt
  refine ⟨eval_zeroOf hlt, f0, fun hne ↦ ?_⟩
  obtain ⟨hf, -⟩ := f1 hne
  refine ⟨_, eval_idxS h78 (toNat_ofNat_toNat _).symm h91 h.ins.inn.mask_lt, Nat.and_le_right, ?_⟩
  rw [HashTable.RawTable.findInsertSlot]
  have hs := slotFrom_first s.g (foldHash32 X.key) (s.g.mask + 1) 0 n _ (Nat.zero_le _)
    (by rw [Nat.zero_add]; exact h.lt) hf fun n' _ h2 ↦ h.before n' h2
  rw [Nat.mul_zero, show s.g.probeAt (foldHash32 X.key) 0 = foldHash32 X.key &&& s.g.mask from rfl] at hs
  rw [hs]
  rfl

/-- **From `2914`** to the probe's first group. -/
theorem LX.Miss.step (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (h : X.Miss s st)
    (k : ∀ st', X.InsG 2916 s 0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hax := h.rg.rax
  have hcx := h.rg.rcx
  obtain ⟨hA, K⟩ := at_lk0 hL h.inn.mask_lt (h.inn.facts hL hX h.at')
    [(76, st.data.regs.get64 .rbp)] (C := cInsProbe0) rfl (by lkregs)
  set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data [(76, st.data.regs.get64 .rbp)])
  have g76 : g 76 = BitVec.ofNat 64 (foldHash32 X.key) := (lkG_e (by decide)).trans h.rg.rbp
  have g80 : g 80 = BitVec.ofNat 64 X.key.toNat := (lkG_e (by decide)).trans h.rg.r14
  refine At2.walkB hp hA wInsProbe0 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.inn K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
    wInsProbe0_leaf hpc
  refine k st' ⟨⟨hat, hI, (hr .rax rfl).trans (show g 90 = _ from lkG_90), (hr .rcx rfl).trans
      (show g 91 = _ from lkG_91),
    (hr .r14 rfl).trans g80, h.none, h.room⟩, (hr .rbp rfl).trans ?_,
    fun _ h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (by decide)⟩
  refine and_pos (show g 91 = _ from lkG_91) h.inn.mask_lt ?_
  show (g 76).toNat &&& s.g.mask = _
  rw [g76, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (foldHash32_lt _)]
  rfl

/-- **A group of the insert's probe** (`2916`, `2990`): the slot (`kS`), or the next group (`kN`). -/
theorem LX.InsG.step (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (hi : i = 2916 ∧ n = 0 ∨ i = 2990)
    (h : X.InsG i s n st) (kS : ∀ v st', X.InsS 2924 s v st' → Eventually (step1 Host.exe) R st')
    (kN : ∀ st', X.InsG 2990 s (n + 1) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hax := h.ins.rax
  have hcx := h.ins.rcx
  have hw := h.ins.inn.grp hL hX (probeAt_le s.g (foldHash32 X.key) n)
  have hm64 := h.ins.inn.mask_lt
  have hs : ∀ (l : List (Nat × BitVec 64)), l.lookup 78 = some (st.data.regs.get64 .rbp) → ∀ E : Env,
      E.vars = lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data l) →
      (Sym.bin .add .W64 mlCtrl (.var 78)).eval E =
        s.ctrl + BitVec.ofNat 64 (s.g.probeAt (foldHash32 X.key) n) + BitVec.ofInt 64 0 := fun l hl E hE ↦ by
    show BinOp.apply .add .W64 (E.vars 90) (E.vars 78) = _
    rw [hE, show lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data l) 90 = s.ctrl from lkG_90,
      show lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data l) 78 = _ from lkG_e (by decide),
      show gh st.data l 78 = st.data.regs.get64 .rbp by unfold gh; rw [hl], h.rbp,
      ProverX64V3Clmul.Trace.add_apply]
    exact (BitVec.add_zero _).symm
  -- the next group's position
  have next : ∀ x : BitVec 64, x = BitVec.ofNat 64 (16 * (n + 1)) → ∀ y : BitVec 64,
      y = BitVec.ofNat 64 (s.g.probeAt (foldHash32 X.key) n) → ∀ z : BitVec 64, z = BitVec.ofNat 64 s.g.mask →
      BinOp.apply .and .W64 (BinOp.apply .add .W64 x y) z =
        BitVec.ofNat 64 (s.g.probeAt (foldHash32 X.key) (n + 1)) := fun x hx y hy z hz ↦ by
    refine and_pos hz hm64 ?_
    rw [hx, hy, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, BitVec.toNat_ofNat, and_mask_mod hm64]
    show _ = (s.g.probeAt (foldHash32 X.key) n + 16 * n + 16) &&& s.g.mask
    congr 1
    omega
  rcases hi with ⟨rfl, rfl⟩ | rfl
  · -- the first group
    obtain ⟨hA, K⟩ := at_lk1 hL hm64 (h.ins.inn.facts hL hX h.ins.at')
      [(46, s.ctrl + BitVec.ofNat 64 (s.g.probeAt (foldHash32 X.key) 0)), (78, st.data.regs.get64 .rbp)]
      (C := cInsProbe) rfl (by lkregs) (fun p hp ↦ absurd hp List.not_mem_nil) (hs _ rfl) hw
      (fun h' ↦ absurd (List.mem_singleton_self 16) h') fun q hq ↦ absurd hq List.not_mem_nil
    set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data
      [(46, s.ctrl + BitVec.ofNat 64 (s.g.probeAt (foldHash32 X.key) 0)), (78, st.data.regs.get64 .rbp)])
    have g78 : g 78 = _ := (lkG_e (by decide)).trans h.rbp
    have g80 : g 80 = BitVec.ofNat 64 X.key.toNat := (lkG_e (by decide)).trans h.ins.r14
    have g91 : g 91 = _ := lkG_91
    set E := cInsProbe.envAt X.c.k g st.data with hE
    obtain ⟨hz, h0, h1⟩ := h.spec (E := E) rfl ((K.base (r := 16) (n := 16) rfl).trans (lkG_e (by decide))) g78 g91
    refine At2.walkB hp hA wInsProbe ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.ins.inn K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
        wInsProbe_leaf.1 hpc
      have hc1 := hz.symm.trans hc.1
      rw [decide_eq_true_eq] at hc1
      refine kN st' ⟨⟨hat, hI, (hr .rax rfl).trans (show g 90 = _ from lkG_90), (hr .rcx rfl).trans
          (show g 91 = _ from lkG_91),
        (hr .r14 rfl).trans g80, h.ins.none, h.ins.room⟩, (hr .rbp rfl).trans
        (next _ rfl _ g78 _ g91), fun n' hn' ↦ ?_, fun _ ↦ hr .rsi rfl⟩
      obtain rfl : n' = 0 := by omega
      exact h0 hc1
    · obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.ins.inn K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
        wInsProbe_leaf.2 hpc
      have hc1 := hz.symm.trans hc.1
      rw [decide_eq_false_iff_not] at hc1
      obtain ⟨v, hv, hle, hsl⟩ := h1 hc1
      exact kS v st' ⟨⟨hat, hI, (hr .rax rfl).trans (show g 90 = _ from lkG_90), (hr .rcx rfl).trans
          (show g 91 = _ from lkG_91),
        (hr .r14 rfl).trans g80, h.ins.none, h.ins.room⟩, (hr .rdx rfl).trans hv, hle, hsl,
        fun h ↦ absurd h (by decide)⟩
  · -- a later one
    obtain ⟨hA, K⟩ := at_lk1 hL hm64 (h.ins.inn.facts hL hX h.ins.at')
      [(46, s.ctrl + BitVec.ofNat 64 (s.g.probeAt (foldHash32 X.key) n)), (78, st.data.regs.get64 .rbp),
        (85, st.data.regs.get64 .rsi)]
      (C := cInsProbeN) rfl (by lkregs) (fun p hp ↦ absurd hp List.not_mem_nil) (hs _ rfl) hw
      (fun h' ↦ absurd (List.mem_singleton_self 16) h') fun q hq ↦ absurd hq List.not_mem_nil
    set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data
      [(46, s.ctrl + BitVec.ofNat 64 (s.g.probeAt (foldHash32 X.key) n)), (78, st.data.regs.get64 .rbp),
        (85, st.data.regs.get64 .rsi)])
    have g78 : g 78 = _ := (lkG_e (by decide)).trans h.rbp
    have g80 : g 80 = BitVec.ofNat 64 X.key.toNat := (lkG_e (by decide)).trans h.ins.r14
    have g85 : g 85 = _ := (lkG_e (by decide)).trans (h.rsi rfl)
    have g91 : g 91 = _ := lkG_91
    set E := cInsProbeN.envAt X.c.k g st.data with hE
    obtain ⟨hz, h0, h1⟩ := h.spec (E := E) rfl ((K.base (r := 16) (n := 16) rfl).trans (lkG_e (by decide))) g78 g91
    refine At2.walkB hp hA wInsProbeN ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.ins.inn K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
        wInsProbeN_leaf.1 hpc
      have hc1 : (!(zeroOf specL).eval E) = true := hc.1
      rw [hz, Bool.not_eq_true', decide_eq_false_iff_not] at hc1
      obtain ⟨v, hv, hle, hsl⟩ := h1 hc1
      exact kS v st' ⟨⟨hat, hI, (hr .rax rfl).trans (show g 90 = _ from lkG_90), (hr .rcx rfl).trans
          (show g 91 = _ from lkG_91),
        (hr .r14 rfl).trans g80, h.ins.none, h.ins.room⟩, (hr .rdx rfl).trans hv, hle, hsl,
        fun h ↦ absurd h (by decide)⟩
    · obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.ins.inn K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
        wInsProbeN_leaf.2 hpc
      have hc1 : (!(zeroOf specL).eval E) = false := hc.1
      rw [hz, Bool.not_eq_false', decide_eq_true_eq] at hc1
      have hst : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 85) = BitVec.ofNat 64 (16 * (n + 1)) := by
        rw [g85, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
        congr 1
        omega
      refine kN st' ⟨⟨hat, hI, (hr .rax rfl).trans (show g 90 = _ from lkG_90), (hr .rcx rfl).trans
          (show g 91 = _ from lkG_91),
        (hr .r14 rfl).trans g80, h.ins.none, h.ins.room⟩, (hr .rbp rfl).trans
        (next _ hst _ g78 _ g91), fun n' hn' ↦ ?_, fun _ ↦ (hr .rsi rfl).trans hst⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn' with h' | rfl
      · exact h.before n' h'
      · exact h0 hc1

/-- **The probe for the slot**, from a group. -/
theorem LX.slot_probe (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S)
    (kS : ∀ v st', X.InsS 2924 s v st' → Eventually (step1 Host.exe) R st') : ∀ N n i st, s.g.mask + 1 - n < N →
    i = 2916 ∧ n = 0 ∨ i = 2990 → X.InsG i s n st → Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero => exact fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro n i st hN hi h
    exact h.step hp hL hX hi kS fun st' h' ↦ ih (n + 1) 2990 st' (by have := h.lt; omega) (.inr rfl) h'

/-- The template at a slot. -/
theorem LX.InsS.cut (hL : Layout X.c) (hX : X.S) (h : X.InsS i s v st) :
    let g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data [(46, s.ctrl + BitVec.ofNat 64 v),
      (78, st.data.regs.get64 .rbp), (79, st.data.regs.get64 .rdx)])
    At2 X.c.k X.c.m0 Serial.frameSize (Out X.c) NoH (insSlotT i) (fun _ _ ↦ True) g st X.c.rel ∧
      Cur X.c (insSlotT i) [(46, 1)] X.o g st.data := by
  have hax := h.ins.rax
  have hcx := h.ins.rcx
  refine at_lk1 hL h.ins.inn.mask_lt (h.ins.inn.facts hL hX h.ins.at') _ (C := insSlotT i) rfl (by lkregs)
    (fun p hp ↦ absurd hp List.not_mem_nil) (fun E hE ↦ ?_)
    (h.ins.inn.byte hL hX h.ins.mask_ne (by have := h.le; omega)).win.ok
    (fun h' ↦ absurd (List.mem_singleton_self 16) h') fun q hq ↦ absurd hq List.not_mem_nil
  have e : E.vars 79 = BitVec.ofNat 64 v := by rw [hE]; exact (lkG_e (by decide)).trans h.rdx
  show BinOp.apply .add .W64 (E.vars 90) (E.vars 79) = _
  rw [e, show E.vars 90 = s.ctrl by rw [hE]; exact lkG_90, ProverX64V3Clmul.Trace.add_apply]
  exact (BitVec.add_zero _).symm

/-- **The slot's control byte** (`2924`): the slot (`kW`), or a full bucket, from the trailing bytes of a small table:
the first group's first special byte (`kF`, `3006`). -/
theorem LX.InsS.step (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (h : X.InsS 2924 s v st)
    (kW : ∀ I st', X.InsW s I st' → R st')
    (kF : ∀ st', X.Ins 3006 s st' → s.g.Full v → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hA, K⟩ := h.cut hL hX
  set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data [(46, s.ctrl + BitVec.ofNat 64 v),
      (78, st.data.regs.get64 .rbp), (79, st.data.regs.get64 .rdx)])
  have g79 : g 79 = _ := (lkG_e (by decide)).trans h.rdx
  have g80 : g 80 = BitVec.ofNat 64 X.key.toNat := (lkG_e (by decide)).trans h.ins.r14
  have hby := eval_byteL (E := (insSlotT 2924).envAt X.c.k g st.data)
    ((K.base (r := 16) (n := 1) rfl).trans (lkG_e (by decide)))
    (h.ins.inn.lh.tab.tab.ctrlBytes v (by have := h.le; unfold HashTable.ctrlLen; omega))
  have hj := eval_jnsL hby
  refine At2.walkB hp hA wInsSlot ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩ <;>
  obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.ins.inn K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
    wInsSlot_leaf.1 hpc
  · exact kF st' ⟨hat, hI, (hr .rax rfl).trans (show g 90 = _ from lkG_90), (hr .rcx rfl).trans
      (show g 91 = _ from lkG_91),
      (hr .r14 rfl).trans g80, h.ins.none, h.ins.room⟩ (of_decide_eq_true (hj.symm.trans hc.1))
  · have hnf : ¬ s.g.Full v := of_decide_eq_false (hj.symm.trans hc.1)
    have hsl := h.slot
    rw [show s.g.fixup v = v by simp [HashTable.RawTable.fixup, hnf]] at hsl
    exact .done _ (kW v st' ⟨⟨hat, hI, (hr .rax rfl).trans (show g 90 = _ from lkG_90), (hr .rcx rfl).trans
        (show g 91 = _ from lkG_91),
      (hr .r14 rfl).trans g80, h.ins.none, h.ins.room⟩, (hr .rdx rfl).trans g79, hsl,
      (hr .rsi rfl).trans hby⟩)

/-- **The first group's first special byte's control byte** (`3009`). -/
theorem LX.InsS.step2 (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (h : X.InsS 3009 s v st)
    (kW : ∀ I st', X.InsW s I st' → R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hA, K⟩ := h.cut hL hX
  set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data [(46, s.ctrl + BitVec.ofNat 64 v),
      (78, st.data.regs.get64 .rbp), (79, st.data.regs.get64 .rdx)])
  have g79 : g 79 = _ := (lkG_e (by decide)).trans h.rdx
  have g80 : g 80 = BitVec.ofNat 64 X.key.toNat := (lkG_e (by decide)).trans h.ins.r14
  have hby := eval_byteL (E := (insSlotT 3009).envAt X.c.k g st.data)
    ((K.base (r := 16) (n := 1) rfl).trans (lkG_e (by decide)))
    (h.ins.inn.lh.tab.tab.ctrlBytes v (by have := h.le; unfold HashTable.ctrlLen; omega))
  refine At2.walkB hp hA wInsSlot2 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.ins.inn K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
    wInsSlot_leaf.2 hpc
  have hsl := h.slot
  rw [show s.g.fixup v = v by simp [HashTable.RawTable.fixup, h.fix rfl]] at hsl
  exact .done _ (kW v st' ⟨⟨hat, hI, (hr .rax rfl).trans (show g 90 = _ from lkG_90), (hr .rcx rfl).trans
      (show g 91 = _ from lkG_91),
    (hr .r14 rfl).trans g80, h.ins.none, h.ins.room⟩, (hr .rdx rfl).trans g79, hsl,
    (hr .rsi rfl).trans hby⟩)

/-- **The first group** (`3006`), the probe's slot `v` full: its first special byte is the slot. -/
theorem LX.Ins.first (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (h : X.Ins 3006 s st)
    (hsl : s.g.findInsertSlot (foldHash32 X.key) = some (s.g.fixup v)) (hf : s.g.Full v)
    (k : ∀ I st', X.InsS 3009 s I st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hax := h.rax
  have hcx := h.rcx
  have hw := h.inn.grp hL hX (Nat.zero_le s.g.mask)
  rw [show s.ctrl + BitVec.ofNat 64 0 = s.ctrl from BitVec.add_zero _] at hw
  obtain ⟨hA, K⟩ := at_lk1 hL h.inn.mask_lt (h.inn.facts hL hX h.at')
    [(46, s.ctrl), (78, st.data.regs.get64 .rbp)] (C := cInsFirst) rfl (by lkregs)
    (fun p hp ↦ absurd hp List.not_mem_nil) (fun E hE ↦ by
      show E.vars 90 = _
      rw [hE]
      exact lkG_90.trans (BitVec.add_zero _).symm) hw
    (fun h' ↦ absurd (List.mem_singleton_self 16) h') fun q hq ↦ ⟨List.mem_singleton.mp hq, h.inn.lh.tab.tab.align⟩
  set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data
    [(46, s.ctrl), (78, st.data.regs.get64 .rbp)])
  have g80 : g 80 = BitVec.ofNat 64 X.key.toNat := (lkG_e (by decide)).trans h.r14
  set E := cInsFirst.envAt X.c.k g st.data with hE
  have hgB := h.inn.group (E := E) (pos := 0) rfl (((K.base (r := 16) (n := 16) rfl).trans (lkG_e (by decide))).trans
    (BitVec.add_zero _).symm) (Nat.zero_le _)
  obtain ⟨f0, f1⟩ := first_ctz (t := s.g) (bit_top hgB) (top_lt _)
  obtain ⟨hle, hnf, -⟩ := h.inn.lh.tab.rep.findInsertSlot_spec hsl
  have hR0 : (specL.eval E).toNat ≠ 0 := fun h0 ↦ by
    have h1 := f0 h0
    have h2 : s.g.fixup v = 0 := by simp [HashTable.RawTable.fixup, hf, h1]
    rw [h2] at hnf
    exact hnf (firstSpecial_none h1 0 (by decide))
  have hfx : s.g.fixup v = cz (specL.eval E).toNat := by
    have := (f1 hR0).1
    simp only [HashTable.RawTable.fixup, hf, ↓reduceIte, specL, grpL]
    rw [show s.g.firstSpecial 0 = _ from this, Option.getD_some]
    rfl
  refine At2.walkB hp hA wInsFirst ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.inn K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
    wInsFirst_leaf hpc
  refine k (s.g.fixup v) st' ⟨⟨hat, hI, (hr .rax rfl).trans (show g 90 = _ from lkG_90), (hr .rcx rfl).trans
      (show g 91 = _ from lkG_91),
    (hr .r14 rfl).trans g80, h.none, h.room⟩, ?_, hle, ?_, fun _ ↦ hnf⟩
  · rw [hfx]
    exact (hr .rdx rfl).trans (eval_cz _)
  · have hfix : ∀ I, ¬ s.g.Full I → s.g.fixup I = I := fun I h ↦ by
      unfold HashTable.RawTable.fixup
      exact ite_eq_right h
    exact hsl.trans (congrArg some (hfix _ hnf).symm)

/-- **`find_insert_slot`** (`2914` to `2928`). -/
theorem LX.slot_walk (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (h : X.Miss s st)
    (kW : ∀ I st', X.InsW s I st' → R st') : Eventually (step1 Host.exe) R st :=
  h.step hp hL hX fun st1 h1 ↦ LX.slot_probe hp hL hX (fun v st2 h2 ↦ h2.step hp hL hX kW fun st3 h3 hf ↦
    h3.first hp hL hX h2.slot hf fun _ st4 h4 ↦ h4.step2 hp hL hX kW) (s.g.mask + 2) 0 2916 st1 (by omega)
    (.inl ⟨rfl, rfl⟩) h1

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
