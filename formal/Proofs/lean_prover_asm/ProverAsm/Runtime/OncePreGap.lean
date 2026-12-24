module

public import Bridge.ProverAsm.Statement.Runtime.Once
public import ProverAsm.Runtime.TlsAccess
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym
public import Elf.X64.Sym.LoadBytes
public import ProverAsm.Runtime.GapRun
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public meta import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall

/-!
# Check: the old `OncePre` admits an entry the pinned `Once::call` never returns from

Untrusted. `OncePreOld` is `OncePre` (`Statement/Runtime/Once.lean`) as it was at f48870b882, before
its clause `SlotApart` (`oncePre_iff`: `OncePre` is `OncePreOld`, `SlotApart` and the later `__errno_location`
slot clause, `OnceErrno`), and
`OnceCallSpecOld` is `OnceCallSpec` with `OncePreOld` in its place.

`not_onceCallSpecOld`: on a host where the pinned `Once::call` is placed (`Placed`), some address
`a` starts no directive (`Host.exe.directivesAtAddress a = []`) and the GOT slot of `__errno_location`,
which the code loads in its prologue, is mapped off the stack (`ErrnoSlot`), from any state `m₀`
meeting the runtime's precondition with at least 120 bytes of stack and RSP `8` modulo `16`
(`EntryPre`'s alignment), `OnceCallSpecOld rt 0` is false. The countermodel (`gapState`): `m₀` with
the `Once` word `3` at `rsp − 120`, the vtable at `rsp − 40` so that its `call_mut` slot
`[rdx + 32, +8)` is the 8 bytes `pushq %rbp` writes, RBP and the return address `a`, the slot holding
the address of `Once::call`'s own `retq` (`f`, a closure that returns at once: `retq_spec`). It meets
`OncePreOld` (`gap_pre`). From it the code pushes `a` into the slot, sets the word to `1` and calls
through the slot (`gap_run`, one walk), so the machine reaches `a` and stays there; the return
`OnceCallSpecOld` promises never happens (`gap_not_returns`). The new clause excludes it
(`gap_blocked`, `gap_not_oncePre`).

This is one countermodel under the named hypotheses, not a claim about every host, nor about the
end statements or the linked label equations.
-/

namespace ProverAsm.Runtime.OncePreGap

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Isa
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt toNat_sub_of_le)
open ProverX64V3Clmul.Calib (frameEnv frame_noWrap leaf_done)
open ProverAsm.Runtime.Gap

/-! ## The old contract -/

@[expose] public section

/-- `OncePre` at f48870b882: the same conjuncts, without the `call_mut` slot's apartness. -/
def OncePreOld [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (f : Int64) (m : MachineData) :
    Prop :=
  RtPre rt (S + onceFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    (WordAt m.dmem (reg m .rdi) 4 3 ∨ WordAt m.dmem (reg m .rdi) 4 0) ∧
    NoWrap (reg m .rdi) 4 ∧
    (∀ p, InRange (reg m .rdi) 4 p → ¬ σ.own p ∧ ¬ scratchRet m (S + onceFrame) p) ∧
    GotApart (reg m .rdi) 4 ∧ WordAt m.dmem (reg m .rdx + 32#64) 8 f.toBitVec.toNat ∧
    NoWrap (reg m .rdx + 32#64) 8

/-- The clause the fix adds to `OncePre`: the `call_mut` slot is off `Once::call`'s stack and off the
`Once` word. -/
def SlotApart (S : Nat) (m : MachineData) : Prop :=
  ∀ p, InRange (reg m .rdx + 32#64) 8 p → ¬ scratchRet m (S + onceFrame) p ∧ ¬ InRange (reg m .rdi) 4 p

/-- `OnceCallSpec` with `OncePreOld`. -/
def OnceCallSpecOld [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (Stp : MachineState → Prop) (σ : RtState) (f : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → MachineData → Prop),
    (∀ m, P m → SpecOrStopIn Stp f (OnceCallback rt S σ m)
      (fun m1 m2 ↦ OnceReturn m m1 m2 ∧ Q m m1 m2)) →
    SpecOrStopIn Stp (Kraken.label! onceCallLabel)
      (fun m ↦ P m ∧ OncePreOld rt S σ f m) (OncePost rt S σ Q)

/-- The countermodel's memory before the return address: the `Once` word's 8 bytes at `rsp − 120`. -/
def mem1 (m₀ : MachineData) : DataMem := Mem.storeInt m₀.dmem (rspOf m₀ - 120#64) 8 (3#64).toInt

/-- Then the `call_mut` slot `f` at `rsp − 8`. -/
def mem2 (m₀ : MachineData) (f : Int64) : DataMem :=
  Mem.storeInt (mem1 m₀) (rspOf m₀ - 8#64) 8 f.toBitVec.toInt

/-- **The countermodel's entry**, from `m₀`: RDI the `Once` word at `rsp − 120` (holding `3`), RDX
`rsp − 40` (so the `call_mut` slot `rdx + 32` is `rsp − 8`, holding `f`), RBP `a`, the return address
`a`, the direction flag clear. -/
def gapState (m₀ : MachineData) (a f : Int64) : MachineData :=
  { m₀ with
    regs := ((m₀.regs.set64 .rdi (rspOf m₀ - 120#64)).set64 .rdx (rspOf m₀ - 40#64)).set64 .rbp
      a.toBitVec
    df := false
    dmem := Mem.storeInt (mem2 m₀ f) (rspOf m₀) 8 a.toBitVec.toInt }

/-- **A host property the walk needs**: the GOT slot of `__errno_location`, which the pinned
`Once::call` loads in its prologue (`movq __errno_location@GOTPCREL(%rip), %r15`), is 8 bytes of data
memory that do not wrap around, off `m₀`'s stack. It is not one of `runtimeSyms`, so `RtPre` (and
`OncePre`, old or new) does not state it. -/
def ErrnoSlot [Kraken.Labels] (S : Nat) (m₀ : MachineData) : Prop :=
  Mapped m₀.dmem (gotAddr "__errno_location") 8 ∧ NoWrap (gotAddr "__errno_location") 8 ∧
    ∀ i < 8, ¬ scratchRet m₀ S (gotAddr "__errno_location" + BitVec.ofNat 64 i)

/-- The walk's environment: region 0 the 112 bytes below RSP and the return address, 1 the `Once`
word, 2 and 3 the GOT slots of `syscall` and `__errno_location` (read only). -/
abbrev envG [Kraken.Labels] (m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m [(rspOf m - 112#64, 120), (reg m .rdi, 4), (gotAddr "syscall", 8),
      (gotAddr "__errno_location", 8)] (fun _ ↦ 0) ret with roRegions := [2, 3] }

/-- The walk's entry state: RSP at 112 in region 0, RDI region 1, RDX at 72 in region 0, the GOT
labels at regions 2 and 3, the word `3` known. -/
def sEntry : SState :=
  ({ init [120, 4, 8, 8] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0), (.rdx, .ptr 0 72)]
      [("syscall@GOTPCREL", 2), ("__errno_location@GOTPCREL", 3)] with roRegions := [2, 3] }).withKnownBytes
    1 0 4 (.lit 3)

/-- The closure's entry: RSP at the return address, region 0. -/
def sRet : SState := init [8] [(.rsp, .ptr 0 0)]

end

set_option Elab.async false

sym_walk gapW := run OnceCall.code OnceCall.jumpTargets [] 0 sEntry
sym_walk retW := run OnceCall.code OnceCall.jumpTargets [] 95 sRet

public section

/-- `OncePre` is the old precondition, the slot's apartness and the clause of `__errno_location`'s slot. -/
theorem oncePre_iff [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m : MachineData} :
    OncePre rt S σ f m ↔ OncePreOld rt S σ f m ∧ SlotApart S m ∧
      (OnceErrnoSlot (S + onceFrame) σ m ∧ Apart (reg m .rdi) 4 (gotAddr "__errno_location") 8) := by
  simp only [OncePre, OncePreOld, SlotApart, and_assoc]

/-! ## The countermodel's state -/

section State

variable {m₀ : MachineData} {a f : Int64}

theorem gap_rsp : rspOf (gapState m₀ a f) = rspOf m₀ := by
  show (((m₀.regs.set64 .rdi _).set64 .rdx _).set64 .rbp _).get64 .rsp = _
  rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide)]
  rfl

theorem gap_rdi : reg (gapState m₀ a f) .rdi = rspOf m₀ - 120#64 := by
  show (((m₀.regs.set64 .rdi _).set64 .rdx _).set64 .rbp _).get64 .rdi = _
  rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide), get64_set64_self]

theorem gap_rdx : reg (gapState m₀ a f) .rdx = rspOf m₀ - 40#64 := by
  show (((m₀.regs.set64 .rdi _).set64 .rdx _).set64 .rbp _).get64 .rdx = _
  rw [get64_set64_ne _ _ (by decide), get64_set64_self]

theorem gap_rbp : reg (gapState m₀ a f) .rbp = a.toBitVec := by
  show (((m₀.regs.set64 .rdi _).set64 .rdx _).set64 .rbp _).get64 .rbp = _
  rw [get64_set64_self]

/-- The return address is `a`. -/
theorem gap_retOf : retOf (gapState m₀ a f) = a := by
  refine (retOf_of_loadInt ?_).trans (Int64.ofBitVec_toBitVec _)
  rw [gap_rsp]
  exact loadInt_storeInt_self _ _ _

theorem gap_kept : Kept m₀.dmem (gapState m₀ a f).dmem :=
  fun p h ↦ kept_storeInt _ _ _ p (kept_storeInt _ _ _ p (kept_storeInt _ _ _ p h))

/-- The `call_mut` slot is the 8 bytes below RSP. -/
theorem gap_slot : reg (gapState m₀ a f) .rdx + 32#64 = rspOf m₀ - 8#64 := by
  rw [gap_rdx]; bv_omega

variable {S : Nat} (hR : S ≤ (rspOf m₀).toNat) (htop : (rspOf m₀).toNat + 8 ≤ 2 ^ 64) (hS : 120 ≤ S)
include hR htop hS

/-- The three stores' addresses, as numbers. -/
theorem gap_nums :
    (rspOf m₀ - 120#64).toNat = (rspOf m₀).toNat - 120 ∧ (rspOf m₀ - 8#64).toNat = (rspOf m₀).toNat - 8 ∧
      (rspOf m₀ - 112#64).toNat = (rspOf m₀).toNat - 112 ∧ (rspOf m₀ - 40#64).toNat = (rspOf m₀).toNat - 40 :=
  ⟨toNat_sub_of_le (by omega), toNat_sub_of_le (by omega), toNat_sub_of_le (by omega),
    toNat_sub_of_le (by omega)⟩

/-- **The countermodel changes only bytes of `m₀`'s stack**: off `scratchRet m₀ S`, its memory is
`m₀`'s. -/
theorem gap_same : SameOutside m₀.dmem (gapState m₀ a f).dmem (scratchRet m₀ S) := by
  obtain ⟨h1, h2, -, -⟩ := gap_nums hR htop hS
  intro p hp
  rw [scratchRet_iff hR htop] at hp
  have o1 : ¬ InRange (rspOf m₀ - 120#64) 8 p := by rw [inRange_iff (by rw [h1]; omega), h1]; omega
  have o2 : ¬ InRange (rspOf m₀ - 8#64) 8 p := by rw [inRange_iff (by rw [h2]; omega), h2]; omega
  have o3 : ¬ InRange (rspOf m₀) 8 p := by rw [inRange_iff (by omega)]; omega
  show (Mem.storeInt (Mem.storeInt (Mem.storeInt m₀.dmem _ 8 _) _ 8 _) _ 8 _).get? p = _
  rw [get?_storeInt_out o3, get?_storeInt_out o2, get?_storeInt_out o1]

/-- The word's bytes: `3`'s. -/
theorem gap_word_byte {i : Nat} (hi : i < 8) :
    (gapState m₀ a f).dmem.get? (rspOf m₀ - 120#64 + BitVec.ofNat 64 i) =
      some (UInt8.ofNat ((3#64).toNat / 2 ^ (8 * i))) := by
  obtain ⟨h1, h2, -, -⟩ := gap_nums hR htop hS
  have hq : (rspOf m₀ - 120#64 + BitVec.ofNat 64 i).toNat = (rspOf m₀).toNat - 120 + i := by
    rw [toNat_add_of_lt (by omega), h1]
  show (Mem.storeInt (Mem.storeInt (mem1 m₀) _ 8 _) _ 8 _).get? _ = _
  rw [get?_storeInt_out (by rw [inRange_iff (by omega), hq]; omega),
    get?_storeInt_out (by rw [inRange_iff (by rw [h2]; omega), hq, h2]; omega)]
  exact get?_of_loadInt (loadInt_storeInt_self _ _ _) hi

/-- The slot's bytes: `f`'s. -/
theorem gap_slot_byte {i : Nat} (hi : i < 8) :
    (gapState m₀ a f).dmem.get? (rspOf m₀ - 8#64 + BitVec.ofNat 64 i) =
      some (UInt8.ofNat (f.toBitVec.toNat / 2 ^ (8 * i))) := by
  obtain ⟨-, h2, -, -⟩ := gap_nums hR htop hS
  have hq : (rspOf m₀ - 8#64 + BitVec.ofNat 64 i).toNat = (rspOf m₀).toNat - 8 + i := by
    rw [toNat_add_of_lt (by omega), h2]
  show (Mem.storeInt (mem2 m₀ f) _ 8 _).get? _ = _
  rw [get?_storeInt_out (by rw [inRange_iff (by omega), hq]; omega)]
  exact get?_of_loadInt (loadInt_storeInt_self _ _ _) hi

end State

/-! ## The countermodel meets the old precondition, not the new one -/

section Pre

variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {S : Nat} {m₀ : MachineData} {a f : Int64}

/-- The runtime's precondition at the countermodel, with `Once::call`'s 112 bytes of stack: its
changes are bytes of `m₀`'s stack, none the runtime's nor a GOT slot. -/
theorem gap_rtPre (h0 : RtPre rt S σ m₀) (hS : 120 ≤ S) : RtPre rt (0 + onceFrame) σ (gapState m₀ a f) := by
  obtain ⟨⟨hR, htop, hmap⟩, hinv, ⟨hlo, hld, hlm⟩, hown, ⟨hgw, hgl, hgp⟩, hgo⟩ := h0
  have hsame := gap_same (a := a) (f := f) hR htop hS
  have hkept := gap_kept (m₀ := m₀) (a := a) (f := f)
  have hof : 0 + onceFrame = 112 := rfl
  have hsub : ∀ p, scratchRet (gapState m₀ a f) (0 + onceFrame) p → scratchRet m₀ S p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [gap_rsp, hof]; omega) (by rw [gap_rsp]; omega), gap_rsp, hof] at hp
    rw [scratchRet_iff hR htop]; omega
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, (gapState m₀ a f).dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      m₀.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦ hsame _ (hgo l hl i hi)
  refine ⟨⟨by rw [gap_rsp, hof]; omega, by rw [gap_rsp]; exact htop, fun i hi ↦ ?_⟩,
    rt.inv_frame σ _ _ hinv fun p hp ↦ hsame p fun hs ↦ hown p hs hp,
    ⟨hlo, hld, fun b hb ↦ ⟨fun i hi ↦ hkept _ ((hlm b hb).1 i hi), (hlm b hb).2⟩⟩,
    fun p hp ↦ hown p (hsub p hp), ⟨fun l hl ↦ ⟨(hgw l hl).1.of_agree (hgot l hl), (hgw l hl).2⟩, hgl, hgp⟩,
    fun l hl i hi hs ↦ hgo l hl i hi (hsub _ hs)⟩
  -- The 112 bytes below RSP and the return address: `m₀`'s stack, kept mapped.
  have hi' : i < 120 := by rw [hof] at hi; exact hi
  have e1 : (rspOf m₀ - BitVec.ofNat 64 S).toNat = (rspOf m₀).toNat - S := toNat_sub_of_le hR
  have e2 : (rspOf m₀ - BitVec.ofNat 64 112).toNat = (rspOf m₀).toNat - 112 := toNat_sub_of_le (by omega)
  have heq : rspOf m₀ - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 112 + i) =
      rspOf m₀ - BitVec.ofNat 64 112 + BitVec.ofNat 64 i :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_of_lt (by rw [e1]; omega), toNat_add_of_lt (by rw [e2]; omega), e1, e2]; omega)
  show ((gapState m₀ a f).dmem.get? (rspOf (gapState m₀ a f) - BitVec.ofNat 64 112 + BitVec.ofNat 64 i)).isSome
  rw [gap_rsp, ← heq]
  exact hkept _ (hmap _ (by omega))

/-- The `Once` word, `3`. -/
theorem gap_word (h0 : RtPre rt S σ m₀) (hS : 120 ≤ S) :
    WordAt (gapState m₀ a f).dmem (reg (gapState m₀ a f) .rdi) 4 3 := by
  rw [gap_rdi]
  exact wordAt_of_digits (by decide) fun i hi ↦ by
    rw [gap_word_byte h0.1.1 h0.1.2.1 hS (by omega), Nat.pow_mul]; rfl

/-- The word's bytes are on `m₀`'s stack. -/
theorem gap_word_stack (h0 : RtPre rt S σ m₀) (hS : 120 ≤ S) {p : BitVec 64}
    (hp : InRange (reg (gapState m₀ a f) .rdi) 4 p) :
    scratchRet m₀ S p ∧ (rspOf m₀).toNat - 120 ≤ p.toNat ∧ p.toNat < (rspOf m₀).toNat - 116 := by
  have hR := h0.1.1
  have htop := h0.1.2.1
  obtain ⟨h1, -, -, -⟩ := gap_nums hR htop hS
  rw [gap_rdi, inRange_iff (by omega), h1] at hp
  rw [scratchRet_iff hR htop]
  omega

/-- The word is apart from the runtime's GOT slots. -/
theorem gap_gotApart (h0 : RtPre rt S σ m₀) (hS : 120 ≤ S) : GotApart (reg (gapState m₀ a f) .rdi) 4 :=
  fun l hl i hi hin ↦ h0.2.2.2.2.2 l hl i hi (gap_word_stack h0 hS hin).1

/-- **The countermodel meets the old precondition** at the closure's stack `0`, for any closure
`f`, from `m₀` meeting the runtime's precondition with `S ≥ 120` bytes of stack and RSP `8` modulo
`16` (`EntryPre`'s alignment). -/
theorem gap_pre (h0 : RtPre rt S σ m₀) (hS : 120 ≤ S) (h16 : (rspOf m₀).toNat % 16 = 8) :
    OncePreOld rt 0 σ f (gapState m₀ a f) := by
  have hR := h0.1.1
  have htop := h0.1.2.1
  obtain ⟨h1, h2, -, -⟩ := gap_nums hR htop hS
  refine ⟨gap_rtPre h0 hS, rfl, by rw [gap_rsp]; exact h16, .inl (gap_word h0 hS), ?_,
    fun p hp ↦ ⟨h0.2.2.2.1 p (gap_word_stack h0 hS hp).1, fun hs ↦ ?_⟩, gap_gotApart h0 hS, ?_, ?_⟩
  · show (reg (gapState m₀ a f) .rdi).toNat + 4 ≤ 2 ^ 64
    rw [gap_rdi, h1]; omega
  · have := gap_word_stack h0 hS hp
    rw [scratchRet_iff (by rw [gap_rsp]; show 112 ≤ _; omega) (by rw [gap_rsp]; omega), gap_rsp] at hs
    have h112 : 0 + onceFrame = 112 := rfl
    omega
  · rw [gap_slot]
    exact wordAt_of_digits f.toBitVec.isLt fun i hi ↦ by
      rw [gap_slot_byte hR htop hS hi, Nat.pow_mul]
  · show (reg (gapState m₀ a f) .rdx + 32#64).toNat + 8 ≤ 2 ^ 64
    rw [gap_slot, h2]; omega

/-- **The new clause excludes the countermodel**: its `call_mut` slot is the 8 bytes below RSP, on
`Once::call`'s stack. -/
theorem gap_blocked (h0 : RtPre rt S σ m₀) (hS : 120 ≤ S) : ¬ SlotApart 0 (gapState m₀ a f) := by
  have hR := h0.1.1
  have htop := h0.1.2.1
  obtain ⟨-, h2, -, -⟩ := gap_nums hR htop hS
  intro hsa
  refine (hsa (rspOf m₀ - 8#64) ?_).1 ?_
  · rw [gap_slot, inRange_iff (by rw [h2]; omega), h2]; omega
  · rw [scratchRet_iff (by rw [gap_rsp]; show 112 ≤ _; omega) (by rw [gap_rsp]; omega), gap_rsp, h2]
    have h112 : 0 + onceFrame = 112 := rfl
    omega

/-- So the countermodel does not meet the new `OncePre`. -/
theorem gap_not_oncePre (h0 : RtPre rt S σ m₀) (hS : 120 ≤ S) : ¬ OncePre rt 0 σ f (gapState m₀ a f) :=
  fun h ↦ gap_blocked h0 hS (oncePre_iff.mp h).2.1

end Pre

/-! ## The walks -/

theorem entry_zero : OnceCall.entryOffset = 0 := by decide +kernel

/-- The walk from the entry: one leaf, the call through the `call_mut` slot, which holds RBP. -/
theorem gapW_eq : run OnceCall.code OnceCall.jumpTargets [] 0 sEntry =
    some [⟨[], gapW.S0, .callAt (.reg .rbp) 77⟩] := gapW

theorem gapW_rsp : gapW.S0.reg .rsp = some (.ptr 0 0) := by decide

theorem retW_mem : retW.S0.mem = [] := by decide

/-- The walk from the `retq`: one leaf, the return. -/
theorem retW_eq : run OnceCall.code OnceCall.jumpTargets [] 95 sRet =
    some [⟨[], retW.S0, .ret (.load 0 0 8)⟩] := retW

/-! ## The run -/

section Run

variable [Host] {k : Nat} {rt : Runtime} {σ : RtState} {S : Nat} {m₀ : MachineData} {a f : Int64}

/-- **From the countermodel's entry the pinned `Once::call` reaches `a`**, with RSP 112 below the
entry's: it pushes RBP (`a`) into the `call_mut` slot, sets the word `3` to `1`, and calls through
the slot. -/
theorem gap_run (hp : Placed OnceCall.code k) (h0 : RtPre rt S σ m₀) (hS : 120 ≤ S)
    (hen : ErrnoSlot S m₀) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = a ∧ rspOf t.data = rspOf m₀ - 112#64)
      ⟨gapState m₀ a f, Kraken.label! onceCallLabel⟩ := by
  have hR := h0.1.1
  have htop := h0.1.2.1
  obtain ⟨h1, -, h112, -⟩ := gap_nums hR htop hS
  have hrt := gap_rtPre (f := f) (a := a) h0 hS
  have hrsp : rspOf (gapState m₀ a f) = rspOf m₀ := gap_rsp
  have hstk : Mapped (gapState m₀ a f).dmem (rspOf (gapState m₀ a f) - 112#64) 120 := hrt.1.2.2
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hrt.2.2.2.2.1.1 "syscall" hsys
  have hoff := hrt.2.2.2.2.2
  obtain ⟨hem, hew, heo⟩ := hen
  -- Region 0 (the stack) and region 1 (the word) are `m₀`'s stack.
  have hin0 : ∀ q, InRange (rspOf (gapState m₀ a f) - 112#64) 120 q → scratchRet m₀ S q := fun q hq ↦ by
    rw [hrsp, inRange_iff (by rw [h112]; omega), h112] at hq
    rw [scratchRet_iff hR htop]; omega
  have a0s : Apart (rspOf (gapState m₀ a f) - 112#64) 120 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) (by rw [hrsp, h112]; omega) fun i hi hin ↦ hoff _ hsys i hi hin
  have a0e : Apart (rspOf (gapState m₀ a f) - 112#64) 120 (gotAddr "__errno_location") 8 :=
    apart_of_no_byte (by decide) (by rw [hrsp, h112]; omega) fun i hi hin ↦ heo i hi (hin0 _ hin)
  have a1s : Apart (reg (gapState m₀ a f) .rdi) 4 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) (by rw [gap_rdi, h1]; omega) fun i hi hin ↦
      gap_gotApart h0 hS _ hsys i hi hin
  have a1e : Apart (reg (gapState m₀ a f) .rdi) 4 (gotAddr "__errno_location") 8 :=
    apart_of_no_byte (by decide) (by rw [gap_rdi, h1]; omega) fun i hi hin ↦
      heo i hi (gap_word_stack h0 hS hin).1
  have a01 : Apart (rspOf (gapState m₀ a f) - 112#64) 120 (reg (gapState m₀ a f) .rdi) 4 := by
    unfold Apart; rw [hrsp, h112, gap_rdi, h1]; omega
  let env := envG (gapState m₀ a f) (Host.addrOf (k + 77)).toBitVec
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hstk, by show _ + 120 ≤ 2 ^ 64; rw [hrsp, h112]; omega⟩,
      ⟨(gap_word h0 hS).1, by show _ + 4 ≤ 2 ^ 64; rw [gap_rdi, h1]; omega⟩,
      ⟨hgs.1.1, hgs.2.1⟩, ⟨fun i hi ↦ gap_kept _ (hem i hi), hew⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; exact a01
    | 0, 2, hb, hb' => cases hb; cases hb'; exact a0s
    | 0, 3, hb, hb' => cases hb; cases hb'; exact a0e
    | 1, 0, hb, hb' => cases hb; cases hb'; exact Or.symm a01
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb' => cases hb; cases hb'; exact a1s
    | 1, 3, hb, hb' => cases hb; cases hb'; exact a1e
    | 0, _ + 4, _, hb' => nomatch hb'
    | 1, _ + 4, _, hb' => nomatch hb'
    | 2, _, _, _ => exact (hro (show 2 ∈ [2, 3] by decide)).elim
    | 3, _, _, _ => exact (hro (show 3 ∈ [2, 3] by decide)).elim
    | _ + 4, _, hb, _ => nomatch hb
  have hm0 : Match env { init [120, 4, 8, 8] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0), (.rdx, .ptr 0 72)]
      [("syscall@GOTPCREL", 2), ("__errno_location@GOTPCREL", 3)] with roRegions := [2, 3] }
      (gapState m₀ a f) := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
      trivial
    · show rspOf (gapState m₀ a f) = (rspOf (gapState m₀ a f) - 112#64) + BitVec.ofInt 64 112
      rw [show BitVec.ofInt 64 112 = 112#64 by decide, BitVec.sub_add_cancel]
    · show reg (gapState m₀ a f) .rdi = reg (gapState m₀ a f) .rdi + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · show reg (gapState m₀ a f) .rdx = (rspOf (gapState m₀ a f) - 112#64) + BitVec.ofInt 64 72
      rw [show BitVec.ofInt 64 72 = 72#64 by decide, gap_rdx, hrsp]
      bv_omega
    · show gotAddr "syscall" = _
      rw [gotAddr, show gotLabel "syscall" = "syscall@GOTPCREL" by decide]
    · show gotAddr "__errno_location" = _
      rw [gotAddr, show gotLabel "__errno_location" = "__errno_location@GOTPCREL" by decide]
  have hm : Match env sEntry (gapState m₀ a f) := hm0.withKnownBytes fun i hi ↦ by
    show (gapState m₀ a f).dmem.get? (reg (gapState m₀ a f) .rdi + BitVec.ofNat 64 (0 + i)) =
      some (UInt8.ofNat ((3#64).toNat / 2 ^ (8 * i)))
    rw [Nat.zero_add, gap_rdi]
    exact gap_word_byte hR htop hS (by omega)
  rw [show onceCallLabel = OnceCall.entryLabel from rfl, hp.label OnceCall.entry_at, entry_zero]
  refine walk_cases (env := env) (st := ⟨gapState m₀ a f, Host.addrOf (k + 0)⟩) hp gapW_eq hwf
    (fun lf hlf ↦ ?_) rfl hm fun lf hlf st h ↦ ?_
  · rw [List.mem_singleton] at hlf; subst hlf; rfl
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm', -, hpc⟩ := h
    refine .done _ ⟨?_, ?_⟩
    · rw [hpc.1]
      show Int64.ofBitVec (reg (gapState m₀ a f) .rbp) = a
      rw [gap_rbp, Int64.ofBitVec_toBitVec]
    · show st.data.regs.get64 .rsp = _
      rw [hm'.regs .rsp _ gapW_rsp]
      show (rspOf (gapState m₀ a f) - 112#64) + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, hrsp]

/-- **The closure at `Once::call`'s own `retq`** (directive 95) returns at once, as `OnceCallSpec`'s
closure must, from every `OnceCallback`. -/
theorem retq_spec (hp : Placed OnceCall.code k) {m : MachineData} :
    SpecOrStopIn (fun _ ↦ False) (Host.addrOf (k + 95)) (OnceCallback rt 0 σ m)
      (fun m1 m2 ↦ OnceReturn m m1 m2 ∧ True) := by
  intro m1 hcb
  have hst : StackOk m1 0 := hcb.2.2.2.2.2.2.1
  have hdf : m1.df = false := hcb.2.2.2.1
  have hwf : (frameEnv m1 m1 0 []).WF :=
    Env.wf_of ⟨⟨hst.2.2, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (frameEnv m1 m1 0 []) sRet m1 := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m1 = (rspOf m1 - BitVec.ofNat 64 0) + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      BitVec.sub_zero]
  refine walk_cases (st := ⟨m1, Host.addrOf (k + 95)⟩) hp retW_eq hwf.toWFRo
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; trivial) rfl hm
    fun lf hlf st h ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm', -, hpc⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := leaf_done (next := 0) hst hwf hm hm' hpc (by decide) (by decide)
    (fun w hw ↦ by rw [retW_mem] at hw; cases hw)
  have hnot : ∀ p, ¬ InRange (stackBelow m1 0) 0 p := fun p h ↦ by unfold InRange at h; omega
  exact .done _ (.inl ⟨h1, h2, ⟨h4, hm'.df.trans hdf, fun p _ ↦ h3 p (hnot p),
    HoleKept.of_sameOutside h3 fun p h ↦ (hnot p h).elim⟩, trivial⟩)

/-- **From the countermodel's entry the call never returns**: the machine reaches `a`, where no
directive starts, and stays; a return would be at `retOf = a` too, with RSP 120 bytes higher. -/
theorem gap_not_returns (hp : Placed OnceCall.code k) (hna : Host.exe.directivesAtAddress a = [])
    (h0 : RtPre rt S σ m₀) (hS : 120 ≤ S) (hen : ErrnoSlot S m₀) {Q : MachineData → MachineData → Prop} :
    ¬ Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf (gapState m₀ a f) ∧
        rspOf st.data = rspOf (gapState m₀ a f) + 8#64 ∧ Q (gapState m₀ a f) st.data) ∨ False)
      ⟨gapState m₀ a f, Kraken.label! onceCallLabel⟩ := by
  intro hP
  have hQ := gap_run (f := f) (a := a) hp h0 hS hen
  have hne : rspOf m₀ + 8#64 ≠ rspOf m₀ - 112#64 := by bv_omega
  refine never (eventually_weaken _ _ (fun _ ↦ False) _ (fun t ht ↦ ?_) (meet hP hQ))
  rcases ht with ⟨hp', hq'⟩ | ⟨hq', hp'⟩
  · rcases hp' with ⟨h1, h2, -⟩ | h
    · have hq := eventually_stuck (by rw [h1, gap_retOf]; exact hna) hq'
      have := h2.symm.trans hq.2
      rw [gap_rsp] at this
      exact hne this
    · exact h
  · rcases eventually_stuck (by rw [hq'.1]; exact hna) hp' with ⟨h1, h2, -⟩ | h
    · have := h2.symm.trans hq'.2
      rw [gap_rsp] at this
      exact hne this
    · exact h

/-- **The old contract fails for the pinned `Once::call`**: on a host where it is placed and an
address `a` starts no directive, from any `m₀` meeting the runtime's precondition with at least 120
bytes of stack and RSP `8` modulo `16`, `OnceCallSpecOld rt 0` is false. -/
theorem not_onceCallSpecOld (hp : Placed OnceCall.code k) (hna : Host.exe.directivesAtAddress a = [])
    (h0 : RtPre rt S σ m₀) (hS : 120 ≤ S) (h16 : (rspOf m₀).toNat % 16 = 8) (hen : ErrnoSlot S m₀) :
    ¬ OnceCallSpecOld rt 0 :=
  fun hspec ↦ gap_not_returns (f := Host.addrOf (k + 95)) hp hna h0 hS hen
    (hspec (fun _ ↦ False) σ (Host.addrOf (k + 95)) (· = gapState m₀ a (Host.addrOf (k + 95)))
      (fun _ _ _ ↦ True) (fun _ _ ↦ retq_spec hp) _ ⟨rfl, gap_pre h0 hS h16⟩)

end Run

end

end ProverAsm.Runtime.OncePreGap
