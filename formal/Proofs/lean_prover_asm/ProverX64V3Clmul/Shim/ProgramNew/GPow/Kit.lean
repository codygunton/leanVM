module

public import ProverX64V3Clmul.Shim.ProgramNew.GPow.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Tab
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Bus.X64.LayoutTables.Contract

/-!
# `g_pow`: the facts at its cuts

The outer memory `Out` (the runtime's at the entry and the stack below the frame) and the heap part
`Hp` (`Program::new`'s: the runtime's memory at the entry and what was not data memory then, where
`TABLES`' initializer hands out its buffers). Past the initializer, every cut carries `Rt`: the
runtime along the function (`RtIn`, the function holding no block), `TABLES` built, and as at the
entry if it was built then.

The facts of each cut (`PIni`, `PLo`, `PCl`, `PL3`) name `e`, the call's argument (`EDI`), and the
ghosts the cut keeps. From `GPowPre`: the stack (`stack_facts`, `stack_ok`), the frame's bytes
(`FrameB`, `frame_ok`), a live block off the stack (`live_off_stack`); `Rt` across writes to the
frame (`Rt.frame`); the walks' conditions (`once_eval1`, `jbe_false`, `jbe_lt`); the tables'
words (`built_table`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.GPow

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Enc (Built wordOf4_lt env_load ks_usize)
open NativeRustcVm.Field (clmul)

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section
variable [Kraken.Labels]

/-- The function's outer memory: the runtime's at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a

/-- `TABLES`' 56 bytes in `d` as in `m0`. -/
def TabSame (m0 d : MachineData) : Prop :=
  ∀ i < 56, d.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
    m0.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i)

/-- **Past the initializer**: the runtime along the function, the function holding no block;
`TABLES` built, and as at the entry if built then. -/
def Rt (rt : Runtime) (σ0 : RtState) (m0 d : MachineData) : Prop :=
  RtIn rt σ0 m0 [] d ∧ Built d ∧ (Built m0 → TabSame m0 d)

/-- `g^j`'s word. -/
def gW (j : Nat) : BitVec 64 := (LeanVM.Parameters.g ^ j).lane.toBitVec

variable (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (e : Nat)

/-- **At `ini`**: `TABLES` built by the initializer (not built at the entry); ghost `20` `e`. -/
def PIni (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtIn rt σ0 m0 [] d ∧ Built d ∧ ¬Built m0 ∧ e < 2 ^ 32 ∧ g 20 = BitVec.ofNat 64 e

/-- **At `lo b`**: `Rt`, `b` whether `TABLES` was built at the entry; ghosts `21` `e`'s low half,
`22` its high half. -/
def PLo (b : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Rt rt σ0 m0 d ∧ (b = true ↔ Built m0) ∧ e < 2 ^ 32 ∧ g 21 = BitVec.ofNat 64 (e % 2 ^ 16) ∧
    g 22 = BitVec.ofNat 64 (e / 2 ^ 16)

/-- The words `clmul` returns: the carry-less product of the two tables' words. -/
def prod (e : Nat) : BitVec 64 × BitVec 64 := clmul (gW (e % 2 ^ 16)) (gW (2 ^ 16 * (e / 2 ^ 16)))

/-- **At `cl`**: `Rt`; ghosts `25`, `26` `prod e`. -/
def PCl (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Rt rt σ0 m0 d ∧ e < 2 ^ 32 ∧ g 25 = (prod e).1 ∧ g 26 = (prod e).2

/-- **At `l3 b`**: `Rt`, `b` whether `TABLES` was built at the entry; `e < 2^16`, ghost `21`. -/
def PL3 (b : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Rt rt σ0 m0 d ∧ (b = true ↔ Built m0) ∧ e < 2 ^ 16 ∧ g 21 = BitVec.ofNat 64 e

end

/-- At cut `c` of `g_pow` placed at `k`, entered from `m0` with the runtime at `σ0` and `S` bytes
of stack. -/
abbrev AtG [Host] (k : Nat) (σ0 : RtState) (S : Nat) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)

/-! ## The walks' conditions -/

section
variable [Kraken.Labels] {env : Env}

/-- `TABLES`' `Once` word not `0`, as the entry tests it (`testl %eax, %eax; jne`). -/
def onceC1 : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 1 48 4) (.load 1 48 4)) (.lit 0))

/-- **The `Once` test**, `TABLES` region `1`. -/
theorem once_eval1 (h1 : env.base 1 = addrOf gPowTablesLabel) :
    onceC1.eval env = !(wordOf env.mem0 (addrOf gPowTablesLabel + 48#64) 4 == 0) := by
  show (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 48 4) (env.load 1 48 4))
    (BitVec.ofNat 64 0))) = _
  rw [env_load, h1]
  have hlt : wordOf env.mem0 (addrOf gPowTablesLabel + 48#64) 4 < 2 ^ 32 := wordOf4_lt _ _
  generalize wordOf env.mem0 (addrOf gPowTablesLabel + 48#64) 4 = w at hlt ⊢
  simp only [CmpOp.apply, BinOp.apply, low, ext, BitVec.and_self]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp at this
    omega
  · intro h
    subst h
    rfl

/-- A bounds check `jbe` (`cmpq %x, %len`): the length below or at the index. -/
def jbeC (len x : Sym) : SBool := (SBool.cmp .ult .W64 len x).or (SBool.cmp .eq .W64 len x)

theorem jbe_eval (len x : Sym) :
    (jbeC len x).eval env = ((len.eval env).ult (x.eval env) || len.eval env == x.eval env) := by
  simp [jbeC, SBool.eval, CmpOp.apply, low]

omit [Kraken.Labels] in
theorem toNat_ofNat16 : (BitVec.ofNat 64 (2 ^ 16)).toNat = 2 ^ 16 := by simp

/-- **A bounds check passes** on a length `2^16` and an index below it. -/
theorem jbe_false {len x : Sym} (hl : len.eval env = BitVec.ofNat 64 (2 ^ 16))
    (hx : (x.eval env).toNat < 2 ^ 16) : (jbeC len x).eval env = false := by
  rw [jbe_eval, hl]
  generalize x.eval env = v at hx ⊢
  have h1 : (BitVec.ofNat 64 (2 ^ 16)).ult v = false := decide_eq_false (by rw [toNat_ofNat16]; omega)
  have h2 : (BitVec.ofNat 64 (2 ^ 16) == v) = false := beq_eq_false_iff_ne.mpr fun hc => by
    have := congrArg BitVec.toNat hc
    rw [toNat_ofNat16] at this
    omega
  rw [h1, h2]
  rfl

/-- **A bounds check that passed**: the index below the length `2^16`. -/
theorem jbe_lt {len x : Sym} (hl : len.eval env = BitVec.ofNat 64 (2 ^ 16))
    (h : (jbeC len x).eval env = false) : (x.eval env).toNat < 2 ^ 16 := by
  rw [jbe_eval, hl] at h
  generalize x.eval env = v at h ⊢
  have h1 : ¬(BitVec.ofNat 64 (2 ^ 16)).toNat < v.toNat := fun hc => by
    have : (BitVec.ofNat 64 (2 ^ 16)).ult v = true := decide_eq_true hc
    rw [this, Bool.true_or] at h
    cases h
  have h2 : v.toNat ≠ 2 ^ 16 := fun hc => by
    have hv : BitVec.ofNat 64 (2 ^ 16) = v := BitVec.eq_of_toNat_eq (by rw [toNat_ofNat16, hc])
    rw [hv, beq_self_eq_true, Bool.or_true] at h
    cases h
  rw [toNat_ofNat16] at h1
  omega

/-- `movl`: a word's low 32 bits. -/
theorem trunc32_toNat (x : Sym) : ((Sym.un .trunc .W32 x).eval env).toNat = (x.eval env).toNat % 2 ^ 32 := by
  simp [Sym.eval, UnOp.apply, ext, low]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)

/-- `movzwl`: a word's low 16 bits. -/
theorem zext16_toNat (x : Sym) :
    ((Sym.un (.zext .W16) .W32 x).eval env).toNat = (x.eval env).toNat % 2 ^ 16 := by
  simp [Sym.eval, UnOp.apply, ext, low]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)

/-- `shrl $16`: a 32-bit word's high half. -/
theorem shr16_toNat (x : Sym) :
    ((Sym.bin .shr .W32 x (.lit 16)).eval env).toNat = (x.eval env).toNat % 2 ^ 32 / 2 ^ 16 := by
  simp [Sym.eval, BinOp.apply, ext, low, shiftCount, shiftMask]
  have h : (x.eval env).toNat % 4294967296 < 18446744073709551616 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]

/-- `shrl $16` of a 32-bit word is `0` exactly when the word is below `2^16`. -/
theorem shr16_eq_zero (x : Sym) :
    (SBool.cmp .eq .W32 (.bin .shr .W32 x (.lit 16)) (.lit 0)).eval env =
      decide ((x.eval env).toNat % 2 ^ 32 < 2 ^ 16) := by
  have h := shr16_toNat (env := env) x
  have hlt : ((Sym.bin .shr .W32 x (.lit 16)).eval env).toNat < 2 ^ 32 := by rw [h]; omega
  show CmpOp.apply .eq .W32 ((Sym.bin .shr .W32 x (.lit 16)).eval env) (BitVec.ofNat 64 0) = _
  generalize (Sym.bin .shr .W32 x (.lit 16)).eval env = v at h hlt
  simp only [CmpOp.apply, low]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro hv
    have := congrArg BitVec.toNat hv
    simp at this
    omega
  · intro hv
    apply BitVec.eq_of_toNat_eq
    simp
    omega

end

/-! ## The stack and the frame -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The stack's bounds at the call. -/
theorem stack_facts (hrt : RtPre rt S σ0 m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hrt.1.1, hrt.1.2.1⟩

/-- The stack's bytes are data memory and none of the runtime's. -/
theorem stack_ok (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨?_, hrt.2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact hrt.1.2.2 i hi

/-- A byte of the frame: from `fsz` below the entry's RSP to its return address. -/
def FrameB (m0 : MachineData) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - fsz ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8

/-- A frame byte is on the call's stack. -/
theorem frame_stack (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {a : BitVec 64} (h : FrameB m0 a) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  exact ⟨by have := h.1; omega, by have := h.2; omega⟩

/-- A frame byte: data memory at the entry, none of the runtime's, not outer memory. -/
theorem frame_ok (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {a : BitVec 64} (h : FrameB m0 a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hm, ho⟩ := stack_ok hrt (frame_stack hrt hS h)
  refine ⟨hm, ho, fun h' => h'.elim ho fun h' => ?_⟩
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h'
  have := h.1
  omega

/-- A byte off the call's stack is no frame byte. -/
theorem not_frame (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {a : BitVec 64} (h : ¬scratchRet m0 S a) :
    ¬FrameB m0 a := fun hf => h (frame_stack hrt hS hf)

/-- The outer memory is the runtime's at the entry or the call's stack. -/
theorem out_cases (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : Out σ0 S m0 a) :
    σ0.own a ∨ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  refine h.imp id fun h => ?_
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- A byte of the frame's `fsz` bytes below the return address is on the call's scratch stack. -/
theorem frame_scratch (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - fsz ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat) : scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- **A block live at `σ` is off the call's stack**: live at the entry (`StackOffLive`), or handed
out since (`NewFrom`: the runtime's or not data memory at the entry). -/
theorem live_off_stack (hrt : RtPre rt S σ0 m0)
    (hsl : StackOffLive σ0 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) {σ : RtState}
    (hnf : NewFrom σ0 m0 σ) {b : HeapBlock} (hb : b ∈ σ.live) {i : Nat} (hi : i < b.2) :
    ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  by_cases h0 : b ∈ σ0.live
  · have hnw := (hrt.2.2.1.2.2 b h0).2.1
    unfold scratchRet
    have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
    exact ProverX64V3Clmul.Shim.ProgramNew.not_inRange_of_apart hnw
      (by unfold NoWrap; rw [hlo]; omega) (hsl b h0) hi
  · intro hs
    obtain ⟨hm, hno⟩ := stack_ok hrt hs
    rcases hnf b hb h0 i hi with h | h
    · exact hno h
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm

end

/-! ## `TABLES`' tables -/

section
variable [Kraken.Labels]

/-- **Table `k` of `TABLES` built**: its buffer `buf` (at `TABLES + 24 k + 8`), one of `TABLES`'
buffers of at least `2^16` words, its length `2^16` (at `TABLES + 24 k + 16`), word `i` the lane of
`g^(2^(16 k) i)`. -/
theorem built_table {σ : RtState} {d : DataMem} (ht : GPowTablesAt σ d)
    (hb : WordAt d (addrOf gPowTablesLabel + 48#64) 4 0) {k : Nat} (hk : k < 2) :
    ∃ (buf : BitVec 64) (cap : Nat), UsizeAt d (off (addrOf gPowTablesLabel) (24 * k + 8)) buf.toNat ∧
      UsizeAt d (off (addrOf gPowTablesLabel) (24 * k + 16)) (2 ^ 16) ∧ 2 ^ 16 ≤ cap ∧
      (buf, 8 * cap) ∈ gPowBlocks d ∧
      ∀ i < 2 ^ 16, UsizeAt d (buf + BitVec.ofNat 64 (8 * i))
        (LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)).lane.toNat := by
  have h2 := ht.2
  unfold GPowTablesMem at h2
  obtain ⟨-, -, -, hst⟩ := h2
  rcases hst with h3 | ⟨-, hk2⟩
  · exact absurd (h3.2.symm.trans hb.2) (by decide)
  obtain ⟨buf, cap, hc, hp, hl, hcap, -, hks⟩ := hk2 k hk
  refine ⟨buf, cap, hp, hl, hcap, ?_, fun i hi => ?_⟩
  · have hwp : wordOf d (off (addrOf gPowTablesLabel) (24 * k + 8)) 8 = buf.toNat :=
      (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
    have hwc : wordOf d (off (addrOf gPowTablesLabel) (24 * k)) 8 = cap :=
      (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    have hw0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0 := hb.2
    simp only [gPowBlocks, TablesBuilt, hw0, ↓reduceIte, List.mem_map, List.mem_range]
    refine ⟨k, hk, ?_⟩
    rw [hwp, hwc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have := ks_usize hks (i := i) (by simpa using hi)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some] at this

end

end

end ProverX64V3Clmul.Shim.ProgramNew.GPow
