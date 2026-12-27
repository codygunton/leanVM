module

public import ProverAsm.Commit.X64.RunLayers.LiveSpec
public import ProverAsm.Commit.X64.RunLayers.WideRows
public import ProverAsm.Commit.X64.RunLayers.WideWalks
public import ProverAsm.Commit.X64.Keep.Hold
public import ProverX64V3Clmul.Ntt.GatheredRun.SweepCalls
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import all ProverAsm.Commit.X64.RunLayers.WideWalks
import ProverAsm.Heavy

/-!
# `run_layers`: its frame, and what memory keeps

`fw m0 o` is the address `o` of the frame, from the return address of a callee: 224 is the entry's RSP, and 232 to 280
are the stack arguments.

- `Room`: the frame, the return address and the arguments are in one piece on the stack.
- `Cells`: words of the frame, by offset. `Cells.slots`: they survive a leaf that writes other slots. `Cells.callee`:
  they survive a callee that writes the buffer and its own stack.
- `WCx`: what is fixed in a call. `WCx.Ok`: what the call has.
- `InW`: at a point of the code, the frame's words and the bytes that changed.
-/

namespace ProverAsm.Commit.X64.RunLayers.Wide

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun (LayersRd apart_of regsOk wrote_word keep_byte)

set_option Elab.async false

@[expose] public section

/-- The address `o` of the frame. -/
def fw (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 224 + BitVec.ofNat 64 o

/-- **The stack of the call**: `S` bytes below RSP with the frame, and the arguments above. -/
structure Room (S : Nat) (m0 : MachineData) : Prop where
  frame : 224 ≤ S
  low : S ≤ (rspOf m0).toNat
  high : (rspOf m0).toNat + 56 ≤ 2 ^ 64

/-- **Words of the frame**, by offset. -/
def Cells (m0 : MachineData) (ws : List (Nat × BitVec 64)) (d : DataMem) : Prop :=
  ∀ w ∈ ws, WordAt d (fw m0 w.1) 8 w.2.toNat

/-- The bytes that a leaf of a walk changes: the slots `os`, and a callee's return address. -/
def Slots (m0 : MachineData) (os : List Nat) (q : BitVec 64) : Prop :=
  InRange (fw m0 0) 8 q ∨ ∃ o ∈ os, InRange (fw m0 o) 8 q

/-- The slots `os` are in the frame, above a callee's return address. -/
def inFrame (os : List Nat) : Bool := os.all fun o => decide (8 ≤ o) && decide (o + 8 ≤ 224)

/-- The word at `w` is a word of the frame or an argument, off the slots `os`. -/
def offSlots (os : List Nat) (w : Nat) : Bool :=
  decide (8 ≤ w) && decide (w + 8 ≤ 280) && os.all fun o => decide (o + 8 ≤ w) || decide (w + 8 ≤ o)

/-- The environments of the walks: the frame, the bytes above it, and `memcpy`'s GOT slot. -/
def envW (m0 d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(fw m0 0, 224), (fw m0 224, 56)] (ret := ret) with roRegions := [1] }
def envG [Kraken.Labels] (m0 d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(fw m0 0, 224), (fw m0 224, 56), (gotAddr "memcpy", 8)] (ret := ret) with roRegions := [1, 2] }

/-- **What is fixed in a call**: the stack's size, the table's dimension and buffers, the arguments, the entry, and the
bytes that the caller gives. -/
structure WCx where
  S : Nat
  D : Nat
  ev : BitVec 64
  tb : BitVec 64
  a : RunLayersArgs
  m0 : MachineData
  rt : Runtime
  Rd : BitVec 64 → Prop
  Wr : BitVec 64 → Prop

namespace WCx

/-- The buffer's bytes. -/
def buf (X : WCx) (q : BitVec 64) : Prop := InRange X.a.bufPtr (8 * X.a.buf.length) q

/-- The bytes that the call changes. -/
def Own (X : WCx) (q : BitVec 64) : Prop := X.buf q ∨ scratch X.m0 X.S q

/-- The source, its address and its words. -/
def src (X : WCx) : Option (BitVec 64 × Nat) := X.a.src.map fun s => (s.1, s.2.length)

/-- Where a sweep reads its input: the source `o`, or the buffer. -/
def ip (X : WCx) (o : Option (BitVec 64 × Nat)) : BitVec 64 := (o.map (·.1)).getD X.a.bufPtr

/-- **What the call has**, with `N` bytes of stack above the runtime's budget. -/
structure Ok [Host] (X : WCx) (N : Nat) : Prop where
  pre : RunLayersLivePre X.S X.D X.ev X.tb X.a X.m0
  rd : ∀ q, LayersRd X.S X.D X.ev X.tb X.a X.m0 q → X.Rd q
  rdLive : ∀ s ∈ X.a.live, ∀ q, InRange s.1 (8 * s.2.length) q → X.Rd q
  wr : ∀ q, X.Own q → X.Wr q
  room : X.rt.budget + N ≤ X.S
  frame : 224 ≤ N

/-- A run within the caller's bytes. -/
abbrev Run [Host] (X : WCx) (P : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (RunStepIn Host.exe X.rt X.Rd X.Wr) P st

/-- **At a point of the code**: the direction flag, the frame's words `ws`, the bytes changed so far. -/
structure InW (X : WCx) (ws : List (Nat × BitVec 64)) (m : MachineData) : Prop where
  df : m.df = false
  kept : Kept X.m0.dmem m.dmem
  same : SameOutside X.m0.dmem m.dmem X.Own
  words : Cells X.m0 ws m.dmem

/-- The words that hold to the return: the arguments, the buffer, the table, and the caller's registers. -/
def baseW (X : WCx) : List (Nat × BitVec 64) :=
  [(232, BitVec.ofNat 64 X.a.numNtts), (240, BitVec.ofNat 64 X.a.first), (248, BitVec.ofNat 64 X.a.outer),
    (256, BitVec.ofNat 64 X.a.sub), (264, BitVec.ofNat 64 (stackArg X.m0 5)), (32, X.a.bufPtr), (40, reg X.m0 .rdi),
    (216, reg X.m0 .rbp), (208, reg X.m0 .r15), (200, reg X.m0 .r14), (192, reg X.m0 .r13), (184, reg X.m0 .r12),
    (176, reg X.m0 .rbx), (224, BitVec.ofNat 64 (wordOf X.m0.dmem (rspOf X.m0) 8)),
    (272, BitVec.ofNat 64 (stackArg X.m0 6))]

/-- The source `o` in the frame. Its length has a value only if there is a source. -/
def srcW (o : Option (BitVec 64 × Nat)) : List (Nat × BitVec 64) :=
  (o.map fun s => (136, BitVec.ofNat 64 s.2)).toList

/-- The words between the sweeps, before layer `L`, with the source `o`. -/
def runW (X : WCx) (L : Nat) (o : Option (BitVec 64 × Nat)) : List (Nat × BitVec 64) :=
  (16, BitVec.ofNat 64 L) :: (160, BitVec.ofNat 64 X.a.buf.length) :: (128, (o.map (·.1)).getD 0) ::
    (X.baseW ++ srcW o)

end WCx

end

public section

/-! ## Addresses -/

section
variable {m0 : MachineData} {S : Nat}

theorem fw_add (m0 : MachineData) (o i : Nat) : fw m0 o + BitVec.ofNat 64 i = fw m0 (o + i) := by
  unfold fw
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem fw_base (m0 : MachineData) (o : Nat) : fw m0 0 + BitVec.ofNat 64 o = fw m0 o := by
  rw [fw_add, Nat.zero_add]

/-- The entry's RSP. -/
theorem fw_top (m0 : MachineData) : fw m0 224 = rspOf m0 := by
  unfold fw
  exact BitVec.sub_add_cancel _ _

theorem fw_toNat (h : Room S m0) {o : Nat} (ho : o < 280) : (fw m0 o).toNat = (rspOf m0).toNat - 224 + o := by
  have h1 := h.frame
  have h2 := h.low
  have h3 := h.high
  have e := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 224) (by omega)
  unfold fw
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), e]

/-- The frame's byte `o` in the `n` bytes from `o'`. -/
theorem fw_in (h : Room S m0) {o o' n : Nat} (ho : o < 280) (hn : o' + n ≤ 280)
    (hq : InRange (fw m0 o') n (fw m0 o)) : o' ≤ o ∧ o < o' + n := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact absurd hq (Nat.not_lt_zero _)
  · have h1 := h.frame
    have h2 := h.low
    have h3 := h.high
    have e := fw_toNat h ho
    have e' := fw_toNat h (o := o') (by omega)
    have h' := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
    omega

/-- The bottom of the call's stack, and of a callee's. -/
theorem stk_toNat (h : Room S m0) : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S :=
  ProverAsm.Commit.X64.toNat_sub_ofNat h.low

/-- The frame below the entry's RSP is on the call's stack. -/
theorem fw_scratch (h : Room S m0) {o : Nat} (ho : o < 224) : scratch m0 S (fw m0 o) := by
  have h1 := h.frame
  have h2 := h.low
  have h3 := h.high
  have e := fw_toNat h (o := o) (by omega)
  have e' := stk_toNat h
  exact (NativeRustcX64.Sym.inRange_iff (by omega)).2 (by omega)

/-- The frame's address, as an `n`-byte region off a region `p` that is off the stack and off the arguments. -/
theorem fw_apart (h : Room S m0) {p : BitVec 64} {M : Nat} (hM : 0 < M)
    (h1 : Apart p M (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (h2 : Apart (off (rspOf m0) 8) 48 p M) :
    p.toNat + M ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 56 ≤ p.toNat := by
  have h3 := h.low
  have h4 := h.high
  have e := stk_toNat h
  have e' : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  unfold Apart at h1 h2
  omega

section
variable {m : MachineData} {S' : Nat}

/-- **A callee's stack is on the call's**: its RSP is the frame's start. -/
theorem callee_low (h : Room S m0) (hS : S' + 224 ≤ S) (hsp : rspOf m = fw m0 0) :
    (rspOf m).toNat = (rspOf m0).toNat - 224 ∧ S' ≤ (rspOf m).toNat ∧
      (rspOf m - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - 224 - S' := by
  have h2 := h.low
  have e := fw_toNat h (o := 0) (by decide)
  rw [Nat.add_zero] at e
  rw [hsp]
  refine ⟨e, by omega, ?_⟩
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e]

theorem callee_ret (h : Room S m0) (hS : S' + 224 ≤ S) (hsp : rspOf m = fw m0 0) {q : BitVec 64}
    (hq : scratchRet m S' q) : scratch m0 S q := by
  obtain ⟨e1, e2, e3⟩ := callee_low h hS hsp
  have h2 := h.low
  have h3 := h.high
  have e := stk_toNat h
  have h' := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
  exact (NativeRustcX64.Sym.inRange_iff (by omega)).2 (by omega)

/-- The frame is above a callee's stack. -/
theorem callee_off (h : Room S m0) (hS : S' + 224 ≤ S) (hsp : rspOf m = fw m0 0) {o : Nat} (ho : o < 280) :
    ¬ scratch m S' (fw m0 o) := fun hq => by
  obtain ⟨e1, e2, e3⟩ := callee_low h hS hsp
  have h2 := h.low
  have h3 := h.high
  have e := fw_toNat h ho
  have h' := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
  omega

/-- A region off the call's stack is off a callee's. -/
theorem callee_apart (h : Room S m0) (hS : S' + 224 ≤ S) (hsp : rspOf m = fw m0 0) {p : BitVec 64} {n : Nat}
    (hp : Apart p n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) : Apart p n (rspOf m - BitVec.ofNat 64 S') (S' + 8) := by
  obtain ⟨e1, e2, e3⟩ := callee_low h hS hsp
  have h2 := h.low
  have e := stk_toNat h
  unfold Apart at hp ⊢
  omega

end

/-! ## Words of the frame -/

variable {ws ws' : List (Nat × BitVec 64)} {d d' : DataMem} {os : List Nat}

/-- **The words off the slots** survive a leaf. -/
theorem Cells.slots (h : Cells m0 ws d) (hr : Room S m0) (hs : SameOutside d d' (Slots m0 os))
    (hos : inFrame os = true) (ho : (ws.map Prod.fst).all (offSlots os) = true) : Cells m0 ws d' := fun w hw => by
  have hw' := List.all_eq_true.mp ho w.1 (List.mem_map_of_mem (f := Prod.fst) hw)
  simp only [offSlots, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hw'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw'
  refine (h w hw).of_agree fun i hi => ?_
  rw [fw_add]
  refine hs _ fun hq => ?_
  rcases hq with hq | ⟨o, ho', hq⟩
  · have := fw_in hr (by omega) (by decide) hq
    omega
  · have hb := List.all_eq_true.mp hos o ho'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have := fw_in hr (by omega) (by omega) hq
    have := h3 o ho'
    omega

/-- **The words** survive a callee that writes a region off the frame and its own stack. -/
theorem Cells.callee (h : Cells m0 ws d) (hr : Room S m0) {m : MachineData} {S' M : Nat} {p : BitVec 64}
    (hS : S' + 224 ≤ S) (hsp : rspOf m = fw m0 0) (hw : NoWrap p M)
    (hp : p.toNat + M ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 56 ≤ p.toNat)
    (hs : SameOutside d d' fun q => InRange p M q ∨ scratch m S' q)
    (ho : (ws.map Prod.fst).all (offSlots []) = true) : Cells m0 ws d' := fun w hw' => by
  have ho' := List.all_eq_true.mp ho w.1 (List.mem_map_of_mem (f := Prod.fst) hw')
  simp only [offSlots, Bool.and_eq_true, decide_eq_true_eq] at ho'
  obtain ⟨⟨h1, h2⟩, -⟩ := ho'
  refine (h w hw').of_agree fun i hi => ?_
  rw [fw_add]
  refine hs _ fun hq => ?_
  rcases hq with hq | hq
  · have e := fw_toNat hr (o := w.1 + i) (by omega)
    have e1 := hr.low
    have e2 := hr.frame
    have h' := (NativeRustcX64.Sym.inRange_iff hw).1 hq
    omega
  · exact callee_off hr hS hsp (by omega) hq

theorem Cells.append (h : Cells m0 ws d) (h' : Cells m0 ws' d) : Cells m0 (ws ++ ws') d := fun w hw =>
  (List.mem_append.mp hw).elim (h w) (h' w)

theorem Cells.sub (h : Cells m0 ws d) (hs : ∀ w ∈ ws', w ∈ ws) : Cells m0 ws' d := fun w hw => h w (hs w hw)

/-- A word, as a leaf's contract reads it. -/
theorem cell_at (W : Cells m0 ws d) (n : Nat) {o : Nat} {v : BitVec 64} (hi : ws[n]? = some (o, v)) :
    wordOf d (fw m0 o) 8 = v.toNat := (W (o, v) (List.mem_of_getElem? hi)).2

theorem cell_add (W : Cells m0 ws d) (n : Nat) {o j : Nat} {v : BitVec 64} (hi : ws[n]? = some (o + j, v)) :
    wordOf d (fw m0 o + BitVec.ofNat 64 j) 8 = v.toNat := by
  rw [fw_add]
  exact cell_at W n hi

/-- Words, from the values that a leaf wrote. -/
theorem cells_of [Kraken.Labels] {env : Env} {vs : List (Nat × Sym)}
    (h : List.Forall₂ (fun v w => v.1 = w.1 ∧ v.2.eval env = w.2) vs ws) :
    (∀ v ∈ vs, WordAt d (fw m0 v.1) 8 (v.2.eval env).toNat) → Cells m0 ws d := by
  induction h with
  | nil => exact fun _ w hw => absurd hw List.not_mem_nil
  | cons hab _ ih =>
    intro hv w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · have h' := hv _ List.mem_cons_self
      rwa [hab.1, hab.2] at h'
    · exact ih (fun v h' => hv v (List.mem_cons_of_mem _ h')) w hw

end

/-! ## A leaf of a walk -/

section
variable [Kraken.Labels] {env : Env} {S : SState} {m m0 : MachineData} {vs : List (Nat × Sym)}

/-- **What a leaf changes**: its slots, and the return address of a call. -/
theorem leaf_same (hwf : env.WFRo) (hb0 : env.regions[0]? = some (fw m0 0, 224)) (hm : Match env S m)
    (ok : frameOk vs S = true) : Kept env.mem0 m.dmem ∧ SameOutside env.mem0 m.dmem (Slots m0 (vs.map Prod.fst)) := by
  simp only [frameOk, Bool.and_eq_true] at ok
  obtain ⟨⟨-, gw⟩, gm⟩ := ok
  refine ⟨hm.kept_ro hwf, fun q hq => ?_⟩
  by_cases hin : InRange (fw m0 0) 224 q
  · rw [← BarFix.at_off (fw m0 0) q] at hq ⊢
    refine keep_byte hm hb0 gm hin fun ab hab h' => hq ?_
    rcases List.mem_cons.mp hab with rfl | hab
    · exact .inl (inRange_ofLt h'.2)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hab
      refine .inr ⟨w.1, List.mem_map_of_mem (f := Prod.fst) hw, ?_⟩
      have h1 : w.1 ≤ (q - fw m0 0).toNat := h'.1
      have h2 : (q - fw m0 0).toNat < w.1 + 8 := h'.2
      have e : fw m0 0 + BitVec.ofNat 64 (q - fw m0 0).toNat =
          fw m0 w.1 + BitVec.ofNat 64 ((q - fw m0 0).toNat - w.1) := by
        rw [fw_base, fw_add, Nat.add_sub_cancel' h1]
      rw [e]
      exact inRange_ofLt (by omega)
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr x n hb hin' => ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb0] at hb
    cases hb
    exact hin hin'

/-- **The words that a leaf wrote.** -/
theorem leaf_cells (hb0 : env.regions[0]? = some (fw m0 0, 224)) (hm : Match env S m) (ok : frameOk vs S = true)
    (hos : inFrame (vs.map Prod.fst) = true) {vw : List (Nat × BitVec 64)}
    (hv : List.Forall₂ (fun v w => v.1 = w.1 ∧ v.2.eval env = w.2) vs vw) : Cells m0 vw m.dmem :=
  cells_of hv fun v hv' => by
    simp only [frameOk, Bool.and_eq_true] at ok
    have hb := List.all_eq_true.mp hos v.1 (List.mem_map_of_mem (f := Prod.fst) hv')
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rw [← fw_base]
    exact wrote_word hm hb0 hb.2 (List.all_eq_true.mp ok.1.1 v hv') rfl

/-- RSP at a leaf. -/
theorem leaf_sp (hb0 : env.base 0 = fw m0 0) (hm : Match env S m) {o : Nat}
    (h : S.reg .rsp = some (.ptr 0 (o : Int))) : rspOf m = fw m0 o := by
  have e : reg m .rsp = env.base 0 + BitVec.ofInt 64 (o : Int) := hm.regs .rsp _ h
  rw [show rspOf m = reg m .rsp from rfl, e, BitVec.ofInt_natCast, hb0, fw_base]

end

/-- A word of a region, as a walk loads it. -/
theorem load_at [Kraken.Labels] {env : Env} {r o : Nat} {v : BitVec 64} {x : BitVec 64} (hb : env.base r = x)
    (h : WordAt env.mem0 (x + BitVec.ofNat 64 o) 8 v.toNat) : env.load r o 8 = v := by
  have e : env.load r o 8 = BitVec.ofNat 64 v.toNat := ProverX64V3Clmul.Trace.eval_load (by rw [hb]; exact h)
  rw [e]
  exact ProverX64V3Clmul.Trace.ofNat_toNat' _

/-! ## The call -/

namespace WCx

section
variable [Host] {X : WCx} {N : Nat}

/-- The stack of the call. -/
theorem Ok.room' (C : X.Ok N) : Room X.S X.m0 := by
  have h1 := C.room
  have h2 := C.frame
  exact ⟨by omega, C.pre.stack.1, C.pre.argsOff.1⟩

theorem Ok.pos (C : X.Ok N) : 0 < X.a.buf.length := by
  rw [C.pre.len]
  exact Nat.mul_pos (Nat.two_pow_pos _) C.pre.pos

/-- The buffer is off the stack, the frame and the arguments. -/
theorem Ok.bufOff (C : X.Ok N) : X.a.bufPtr.toNat + 8 * X.a.buf.length ≤ (rspOf X.m0).toNat - X.S ∨
    (rspOf X.m0).toNat + 56 ≤ X.a.bufPtr.toNat := by
  have h := C.pos
  exact fw_apart C.room' (by omega) C.pre.bufOff.2 C.pre.argsOff.2

theorem Ok.bufNw (C : X.Ok N) : X.a.bufPtr.toNat + 8 * X.a.buf.length ≤ 2 ^ 64 := C.pre.bufOff.1

/-- A buffer that is off the stack is no whole address space. -/
theorem Ok.bufLt (C : X.Ok N) : 8 * X.a.buf.length < 2 ^ 64 := by
  have h1 := C.bufOff
  have h2 := C.bufNw
  have h3 := C.room'.high
  omega

/-- **A region off the stack and off the buffer** holds no byte that the call changes. -/
theorem Ok.off_own (C : X.Ok N) {p : BitVec 64} {n : Nat} (h1 : OffStack X.m0 X.S p n)
    (h2 : Apart p n X.a.bufPtr (8 * X.a.buf.length)) {q : BitVec 64} (hq : InRange p n q) : ¬ X.Own q := fun h => by
  have hr := C.room'
  have h3 := hr.low
  have h4 := hr.high
  have e := stk_toNat hr
  have hq' := (NativeRustcX64.Sym.inRange_iff h1.1).1 hq
  rcases h with h | h
  · have h' := (NativeRustcX64.Sym.inRange_iff C.bufNw).1 h
    unfold Apart at h2
    omega
  · have h5 := h1.2
    have h' := (NativeRustcX64.Sym.inRange_iff (by omega)).1 h
    unfold Apart at h5
    omega

/-- A byte of the frame, of the return address and of the arguments is a byte that the call may read. -/
theorem Ok.frame_rd (C : X.Ok N) {o : Nat} (ho : o < 280) : X.Rd (fw X.m0 o) := by
  have hr := C.room'
  by_cases h : o < 224
  · exact C.rd _ (.inr (.inr (.inr (.inr (.inl (BarFix.toRet (fw_scratch hr h)))))))
  · by_cases h8 : o < 232
    · refine C.rd _ (.inr (.inr (.inr (.inr (.inl ?_)))))
      have h1 := hr.low
      have h2 := hr.high
      have h3 := hr.frame
      have e := fw_toNat hr ho
      have e' := stk_toNat hr
      exact (NativeRustcX64.Sym.inRange_iff (by omega)).2 (by omega)
    · refine C.rd _ (.inr (.inr (.inr (.inr (.inr ?_)))))
      have e : fw X.m0 o = off (rspOf X.m0) 8 + BitVec.ofNat 64 (o - 232) := by
        show _ = rspOf X.m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (o - 232)
        rw [← fw_top, fw_add, fw_add]
        exact congrArg (fw X.m0) (by omega)
      rw [e]
      exact inRange_ofLt (by omega)

/-- The frame's bytes are data memory. -/
theorem Ok.frame_map (C : X.Ok N) {d : DataMem} (hk : Kept X.m0.dmem d) {o : Nat} (ho : o < 280) :
    (d.get? (fw X.m0 o)).isSome := by
  have hr := C.room'
  have h1 := hr.low
  have h3 := hr.frame
  refine hk _ ?_
  by_cases h8 : o < 232
  · have h := C.pre.stack.2.2 (X.S - 224 + o) (by omega)
    have e : rspOf X.m0 - BitVec.ofNat 64 X.S + BitVec.ofNat 64 (X.S - 224 + o) = fw X.m0 o := by
      have h2 := hr.high
      have e1 := fw_toNat hr ho
      have e2 := stk_toNat hr
      apply BitVec.eq_of_toNat_eq
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), e1, e2]
      omega
    rwa [e] at h
  · have h := C.pre.argsMap (o - 232) (by omega)
    have e : off (rspOf X.m0) 8 + BitVec.ofNat 64 (o - 232) = fw X.m0 o := by
      show rspOf X.m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (o - 232) = _
      rw [← fw_top, fw_add, fw_add]
      exact congrArg (fw X.m0) (by omega)
    rwa [e] at h

/-! ### The environments -/

/-- The environment of a walk is well formed. -/
theorem Ok.wf (C : X.Ok N) {d : MachineData} {ret : BitVec 64} (hk : Kept X.m0.dmem d.dmem) :
    (envW X.m0 d ret).WFRo := by
  have hr := C.room'
  have h1 := hr.low
  have h2 := hr.high
  have h3 := hr.frame
  have e0 := fw_toNat hr (o := 0) (by decide)
  have e1 := fw_toNat hr (o := 224) (by decide)
  refine Env.wf_of_ro ⟨⟨fun i hi => ?_, ?_⟩, ⟨fun i hi => ?_, ?_⟩, trivial⟩ fun r r' x x' n n' hro hne g1 g2 => ?_
  · show (d.dmem.get? (fw X.m0 0 + BitVec.ofNat 64 i)).isSome
    rw [fw_base]
    exact C.frame_map hk (Nat.lt_trans (show i < 224 from hi) (by decide))
  · show (fw X.m0 0).toNat + 224 ≤ 2 ^ 64
    omega
  · show (d.dmem.get? (fw X.m0 224 + BitVec.ofNat 64 i)).isSome
    rw [fw_add]
    exact C.frame_map hk (Nat.add_lt_add_left (show i < 56 from hi) 224)
  · show (fw X.m0 224).toNat + 56 ≤ 2 ^ 64
    omega
  · have h4 : r < 2 := (List.getElem?_eq_some_iff.mp g1).1
    have h5 : r' < 2 := (List.getElem?_eq_some_iff.mp g2).1
    rcases (show r = 1 ∨ (r = 0 ∧ r' = 1) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd List.mem_cons_self hro
    · cases g1
      cases g2
      unfold Apart
      omega

/-- A walk's reads and writes are the caller's. -/
theorem Ok.rdW (C : X.Ok N) {d : MachineData} {ret : BitVec 64} : ∀ (r : Nat) (x : BitVec 64) (n : Nat),
    (envW X.m0 d ret).regions[r]? = some (x, n) → ∀ i < n, X.Rd (x + BitVec.ofNat 64 i) := fun r x n hb i hi => by
  rcases r with _ | _ | r
  · cases hb
    rw [fw_base]
    exact C.frame_rd (Nat.lt_trans hi (by decide))
  · cases hb
    rw [fw_add]
    exact C.frame_rd (Nat.add_lt_add_left hi 224)
  · simp [envW, Env.ofMachine] at hb

theorem Ok.wrW (C : X.Ok N) {d : MachineData} {ret : BitVec 64} : ∀ (r : Nat) (x : BitVec 64) (n : Nat),
    (envW X.m0 d ret).regions[r]? = some (x, n) → r ∉ (envW X.m0 d ret).roRegions → ∀ i < n,
      X.Wr (x + BitVec.ofNat 64 i) := fun r x n hb hr i hi => by
  rcases r with _ | _ | r
  · cases hb
    rw [fw_base]
    exact C.wr _ (.inr (fw_scratch C.room' hi))
  · exact absurd List.mem_cons_self hr
  · simp [envW, Env.ofMachine] at hb

/-- The addresses above the frame are those of its second region. -/
theorem up_ok (m0 : MachineData) {env : Env} (h0 : env.base 0 = fw m0 0) (h1 : env.base 1 = fw m0 224) :
    AllOf (fun p : Sym × Nat × Int => p.1.eval env = env.base p.2.1 + BitVec.ofInt 64 p.2.2) upA := by
  have e : ∀ o : Nat, env.base 0 + BitVec.ofInt 64 ((224 + o : Nat) : Int) =
      env.base 1 + BitVec.ofInt 64 (o : Int) := fun o => by
    rw [h0, h1, BitVec.ofInt_natCast, BitVec.ofInt_natCast, fw_base, fw_add]
  exact ⟨e 0, e 8, e 16, e 24, e 32, e 40, trivial⟩

/-- The state of a walk from 27, and from the return. -/
theorem matB {d : MachineData} {ret : BitVec 64} (hsp : rspOf d = fw X.m0 8) : Match (envW X.m0 d ret) sB d :=
  match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (fw_base X.m0 8).symm, trivial⟩ trivial trivial (up_ok X.m0 rfl rfl)

/-- With no list of live rows, the pointer to it is 0. -/
theorem Ok.noLive (C : X.Ok N) (h : X.a.live = none) : (264, 0#64) ∈ X.baseW := by
  have h5 := C.pre.live
  rw [h] at h5
  have h5' : stackArg X.m0 5 = 0 := h5
  have hm : (264, BitVec.ofNat 64 (stackArg X.m0 5)) ∈ X.baseW := by simp [baseW]
  rwa [h5'] at hm

/-- The state of a walk of the loops, with no list of live rows. -/
theorem matW {ws : List (Nat × BitVec 64)} {d : MachineData} {ret : BitVec 64} (Q : X.InW ws d)
    (hsp : rspOf d = fw X.m0 8) (h13 : reg d .r13 = fw X.m0 56) (hl : (264, 0#64) ∈ ws) :
    Match (envW X.m0 d ret) sW d := by
  have hm : Match (envW X.m0 d ret) (initRo [1] [224, 56] [(.rsp, .ptr 0 8), (.r13, .ptr 0 56)] [] [] upA) d :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (fw_base X.m0 8).symm, h13.trans (fw_base X.m0 56).symm,
      trivial⟩ trivial trivial (up_ok X.m0 rfl rfl)
  refine hm.withKnownBytes fun i hi => ?_
  have hw := Q.words (264, 0#64) hl
  have h := hw.byte hi
  show d.dmem.get? (fw X.m0 224 + BitVec.ofNat 64 (40 + i)) = some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 0) i)
  rw [fw_add, show 224 + (40 + i) = 264 + i by omega, ← fw_add]
  refine h.trans (congrArg some ?_)
  show UInt8.ofNat (0 / 256 ^ i) = UInt8.ofNat ((BitVec.ofNat 64 0).toNat / 2 ^ (8 * i))
  rw [Nat.zero_div, show (BitVec.ofNat 64 0).toNat = 0 from rfl, Nat.zero_div]

/-! ### The state -/

omit [Host] in
/-- Fewer words. -/
theorem InW.sub {ws ws' : List (Nat × BitVec 64)} {m : MachineData} (Q : X.InW ws m) (h : ∀ w ∈ ws', w ∈ ws) :
    X.InW ws' m := ⟨Q.df, Q.kept, Q.same, Q.words.sub h⟩

/-- The slots that a leaf writes are on the call's stack. -/
theorem Ok.slots_stk (C : X.Ok N) {os : List Nat} (hos : inFrame os = true) {q : BitVec 64}
    (hq : Slots X.m0 os q) : scratch X.m0 X.S q := by
  have hr := C.room'
  rcases hq with hq | ⟨o, ho, hq⟩
  · have hlt : (q - fw X.m0 0).toNat < 8 := hq
    rw [← BarFix.at_off (fw X.m0 0) q, fw_add]
    exact fw_scratch hr (by omega)
  · have hb := List.all_eq_true.mp hos o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hlt : (q - fw X.m0 o).toNat < 8 := hq
    rw [← BarFix.at_off (fw X.m0 o) q, fw_add]
    exact fw_scratch hr (by omega)

/-- **A leaf of a walk**: the state, with the words that the leaf wrote. No byte off the stack changes. -/
theorem InW.leaf (C : X.Ok N) {ws ws' vw : List (Nat × BitVec 64)} {d : MachineData} (Q : X.InW ws d) {env : Env}
    (hwf : env.WFRo) (hb0 : env.regions[0]? = some (fw X.m0 0, 224)) (h0 : env.mem0 = d.dmem) (hdf : env.df = d.df)
    {S : SState} {m : MachineData} {vs : List (Nat × Sym)} (hm : Match env S m) (ok : frameOk vs S = true)
    (hos : inFrame (vs.map Prod.fst) = true)
    (hv : List.Forall₂ (fun v w => v.1 = w.1 ∧ v.2.eval env = w.2) vs vw) (hw : ∀ w ∈ ws', w ∈ ws)
    (ho : (ws'.map Prod.fst).all (offSlots (vs.map Prod.fst)) = true) :
    X.InW (vw ++ ws') m ∧ SameOutside d.dmem m.dmem (scratch X.m0 X.S) := by
  obtain ⟨hk, hs⟩ := leaf_same hwf hb0 hm ok
  rw [h0] at hk hs
  have hs' : SameOutside d.dmem m.dmem (scratch X.m0 X.S) := hs.mono fun q hq => C.slots_stk hos hq
  exact ⟨⟨hm.df.trans (hdf.trans Q.df), fun q hq => hk q (Q.kept q hq),
    fun q hq => (hs' q fun h => hq (.inr h)).trans (Q.same q hq),
    (leaf_cells hb0 hm ok hos hv).append ((Q.words.sub hw).slots C.room' hs hos ho)⟩, hs'⟩

/-- The buffer is off the stack. -/
theorem Ok.buf_stk (C : X.Ok N) {q : BitVec 64} (hq : X.buf q) : ¬ scratch X.m0 X.S q := fun h => by
  have hr := C.room'
  have h1 := hr.low
  have h2 := hr.high
  have e := stk_toNat hr
  have h3 := C.bufOff
  have h4 := (NativeRustcX64.Sym.inRange_iff C.bufNw).1 hq
  have h5 := (NativeRustcX64.Sym.inRange_iff (by omega)).1 h
  omega

/-- **The source `o` of a sweep**, if there is one: it is the call's. -/
theorem Ok.srcOk (C : X.Ok N) {o : Option (BitVec 64 × Nat)} (ho : o = none ∨ o = X.src) {p : BitVec 64} {n : Nat}
    (h : o = some (p, n)) : ∃ xs, X.a.src = some (p, xs) ∧ xs.length = n ∧ p ≠ 0 ∧ n = X.a.buf.length ∧
      KsAt X.m0.dmem p xs ∧ OffStack X.m0 X.S p (8 * n) ∧ Apart p (8 * n) X.a.bufPtr (8 * X.a.buf.length) := by
  subst h
  rcases ho with ho | ho
  · exact absurd ho (Option.some_ne_none _)
  · have hp := C.pre.src
    unfold src at ho
    cases ha : X.a.src with
    | none =>
      rw [ha] at ho
      exact absurd ho (Option.some_ne_none _)
    | some s =>
      obtain ⟨p', xs⟩ := s
      rw [ha] at ho hp
      have ho' : some (p, n) = some (p', xs.length) := ho
      cases ho'
      obtain ⟨-, h1, -, h2, h3, h4, h5⟩ := hp
      exact ⟨xs, rfl, rfl, h1, h2, h3, h4, h5⟩

/-- **Where a sweep's input is**: in the buffer, or off all that the call changes. -/
theorem Ok.ip_off (C : X.Ok N) {o : Option (BitVec 64 × Nat)} (ho : o = none ∨ o = X.src) :
    X.ip o = X.a.bufPtr ∨ ∀ q, InRange (X.ip o) (8 * X.a.buf.length) q → ¬ X.Own q := by
  cases h : o with
  | none => exact .inl rfl
  | some s =>
    obtain ⟨p, n⟩ := s
    obtain ⟨xs, -, -, -, h1, -, h2, h3⟩ := C.srcOk ho h
    subst h1
    exact .inr fun q hq => C.off_own h2 h3 hq

/-- The rows survive a change of the stack. -/
theorem Ok.rows (C : X.Ok N) {o : Option (BitVec 64 × Nat)} (ho : o = none ∨ o = X.src) {L b : Nat} {d d' : DataMem}
    (R : RowsAt X.D X.a (X.ip o) L b d) (hs : SameOutside d d' (scratch X.m0 X.S)) :
    RowsAt X.D X.a (X.ip o) L b d' := by
  refine R.agree fun q hq => hs q ?_
  rw [← C.pre.len] at hq
  rcases hq with hq | hq
  · exact C.buf_stk hq
  · rcases C.ip_off ho with e | h
    · rw [e] at hq
      exact C.buf_stk hq
    · exact fun h' => h q hq (.inr h')

omit [Host] in
/-- The words of `runW` are words of the frame. -/
theorem runW_off (X : WCx) (L : Nat) (o : Option (BitVec 64 × Nat)) :
    ((X.runW L o).map Prod.fst).all (offSlots []) = true := by
  cases o <;> rfl

end

end WCx

end

#guard_axioms WCx.InW.leaf
#guard_axioms WCx.Ok.rows
#guard_axioms WCx.matW

end ProverAsm.Commit.X64.RunLayers.Wide
