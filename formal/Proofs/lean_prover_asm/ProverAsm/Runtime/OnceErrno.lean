module

public import Bridge.ProverAsm.Statement.Runtime.Once
public import ProverAsm.Runtime.OncePreGap
public import ProverAsm.Runtime.GapRun
public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public meta import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# Check: `Once::call`'s `__errno_location` slot (untrusted)

The pinned `Once::call` loads the GOT slot of `__errno_location` in its prologue (directive 15,
`movq __errno_location@GOTPCREL(%rip), %r15`, `errnoLoad_at`) and calls through it (directive 65,
`callq *%r15`, `errnoCall_at`) only after a failed futex wait. `OncePre` takes the slot as
`OnceErrnoSlot` (mapped, not wrapping, off the stack and the runtime's memory) and apart from the
`Once` word. Two checks:

**The call is not reached from the admitted words** (`3` or `0`, the sequential view). Every walk lists
every exit of the paths it covers, and a call through a register is always an exit:
- from the entry with the word `0` the one exit is the return (`entry0_eq`, `entry0_reaches`);
- with the word `3` the one exit is the call of the closure through the vtable's `call_mut` word
  (`entry3_eq`, `entry3_reaches`);
- from the closure's return (directive 77) with the word `1`, as `Once::call` left it and as
  `OnceReturn` keeps it, the one exit is the return (`back_eq`).
No exit is the call at 65 (it would be `.callAt _ 66`). The entry walks run from every `OncePre` state
(`entry_match`, which needs the new clause: the walk's environment takes the slot as a read-only region,
apart from the writable stack and word). The return walk's state at 77 is derived (`back_reaches`) from the
entry walk's call leaf and the closure's `OnceReturn` (RBP and RBX kept, the word left at `1`).

**Without the mapping the call does not return** (`miss_not_returns`, `not_onceCallSpecNoErrno`): a
CONDITIONAL negative test. `OncePreNoErrno` is `OncePre` as it was on `b-pool-held` (c9de49076b), before
the clause. On a host where `Once::call` is placed and an address `a` starts no directive, from any `m₀`
meeting the runtime's precondition with at least 136 bytes of stack, RSP `8` modulo `16` and the slot
of `__errno_location` not all data memory, the state `missState m₀ a f` (the word `0` at `rsp − 120`,
the `call_mut` word at `rsp − 136`, the return address `a`) meets `OncePreNoErrno` (`miss_pre`), and
the run stops at the load (`errno_stuck`: a load from bytes that are not data memory has no
successor), so `OnceCallSpecNoErrno rt 0` is false. The new clause excludes the state
(`miss_not_oncePre`). The hypotheses (`Placed`, the address `a`, `RtPre` with the unmapped slot) are
not witnessed together here.
-/

namespace ProverAsm.Runtime.OnceErrno

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Isa
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt toNat_sub_of_le)
open ProverAsm.Runtime.Gap
open ProverAsm.Runtime.OncePreGap (OncePreOld SlotApart oncePre_iff entry_zero retq_spec)

@[expose] public section

/-- The `i`th byte from `a` is in the `n` bytes from `a`. -/
theorem inRange_add {a : BitVec 64} {i n : Nat} (hi : i < n) (h : i < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; exact hi

/-! ## The directives -/

/-- The slot's address operand: `__errno_location@GOTPCREL(%rip)`. -/
def errnoAddr : AddrExpr :=
  ⟨some .rip, none, .sub (.label "__errno_location@GOTPCREL") .after_current_instruction⟩

/-- The prologue's load of the slot: `movq __errno_location@GOTPCREL(%rip), %r15`. -/
def errnoLoad : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem errnoAddr))))

/-- The call through the slot's value: `callq *%r15`. -/
def errnoCall : Directive := .instr (.regular .W64 .W64 (.call (.reg (.low .r15 .W64))))

theorem errnoLoad_at : OnceCall.code[15]? = some errnoLoad := by decide +kernel

theorem errnoCall_at : OnceCall.code[65]? = some errnoCall := by decide +kernel

/-! ## `OncePre` before the clause -/

/-- `OncePre` at c9de49076b: the old precondition and the `call_mut` slot's apartness, without the
clause of `__errno_location`'s slot. -/
def OncePreNoErrno [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (f : Int64) (m : MachineData) :
    Prop :=
  OncePreOld rt S σ f m ∧ SlotApart S m

/-- `OnceCallSpec` with `OncePreNoErrno`. -/
def OnceCallSpecNoErrno [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (Stp : MachineState → Prop) (σ : RtState) (f : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → MachineData → Prop),
    (∀ m, P m → SpecOrStopIn Stp f (OnceCallback rt S σ m)
      (fun m1 m2 ↦ OnceReturn m m1 m2 ∧ Q m m1 m2)) →
    SpecOrStopIn Stp (Kraken.label! onceCallLabel)
      (fun m ↦ P m ∧ OncePreNoErrno rt S σ f m) (OncePost rt S σ Q)

theorem oncePre_iff_noErrno [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64}
    {m : MachineData} :
    OncePre rt S σ f m ↔ OncePreNoErrno rt S σ f m ∧
      (OnceErrnoSlot (S + onceFrame) σ m ∧ Apart (reg m .rdi) 4 (gotAddr "__errno_location") 8) := by
  rw [oncePre_iff, OncePreNoErrno, and_assoc]

/-! ## The clause from the loader's slot -/

/-- **`OnceErrnoSlot` from the loaded image's slot.** The first three hypotheses are what the F2 loader
row (`b-f2-loader-held6` and later: `LinkedRuntimeInstance`, `LoaderBounds`, `LoaderImage`) gives for
`__errno_location`, one of `proverGotSyms`: its GOT label at the link-time slot `s` (`x64LoaderSlot`),
`s + bias + 8 ≤ 2 ^ 64`, and the slot's word (the loaded address, any value here). The separation `hsep`
is not a loader fact: like `GotSlots`' non-ownership and `GotOffStack` for the runtime's slots, it is
owed from the runtime's invariant and the stack's placement apart from the image. -/
theorem onceErrnoSlot_of_loader [Kraken.Labels] {S : Nat} {σ : RtState} {m : MachineData} {s v : Nat}
    (hlab : Kraken.Labels.label? (gotLabel "__errno_location") = some (Int64.ofNat s))
    (hb : s + 8 ≤ 2 ^ 64) (hw : WordAt m.dmem (BitVec.ofNat 64 s) 8 v)
    (hsep : ∀ i < 8, ¬ σ.own (gotAddr "__errno_location" + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m S (gotAddr "__errno_location" + BitVec.ofNat 64 i)) :
    OnceErrnoSlot S σ m := by
  have hg : gotAddr "__errno_location" = BitVec.ofNat 64 s := by
    rw [gotAddr, Kraken.Labels.label!_of_label? hlab]
    rfl
  refine ⟨by rw [hg]; exact hw.1, ?_, hsep⟩
  unfold NoWrap
  rw [hg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hb

/-! ## The walks -/

/-- The entry's environment: region 0 the 112 bytes below RSP and the return address, 1 the `Once`
word, 2 and 3 the GOT slots of `syscall` and `__errno_location`, 4 the vtable's `call_mut` word (2 to 4
read only). -/
abbrev envE [Kraken.Labels] (m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m [(rspOf m - 112#64, 120), (reg m .rdi, 4), (gotAddr "syscall", 8),
      (gotAddr "__errno_location", 8), (reg m .rdx + 32#64, 8)] (fun _ ↦ 0) ret with
    roRegions := [2, 3, 4] }

/-- The entry's walk state, before the word: RSP at 112 in region 0, RDI region 1, RDX 32 below
region 4, the GOT labels at regions 2 and 3. -/
def sEntry0 : SState :=
  { init [120, 4, 8, 8, 8] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0), (.rdx, .ptr 4 (-32))]
      [("syscall@GOTPCREL", 2), ("__errno_location@GOTPCREL", 3)] with roRegions := [2, 3, 4] }

/-- The entry's walk state with the word `w` known. -/
def sEntry (w : Nat) : SState := sEntry0.withKnownBytes 1 0 4 (.lit w)

/-- The state at the closure's return (directive 77): RSP 8 into region 0, RBP at 104, RBX the word,
which holds `1`. -/
def sBack : SState :=
  (init [120, 4] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rbx, .ptr 1 0)]).withKnownBytes 1 0 4 (.lit 1)

/-- The entry's walk state for the missing slot, cut before the load: RSP at 112 in region 0, RDI
region 1, `syscall`'s GOT label at region 2. -/
def sCut : SState :=
  { init [120, 4, 8] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0)] [("syscall@GOTPCREL", 2)] with
    roRegions := [2] }

/-- The environment of the cut walk. -/
abbrev envC [Kraken.Labels] (m : MachineData) : Env :=
  { Env.ofMachine m [(rspOf m - 112#64, 120), (reg m .rdi, 4), (gotAddr "syscall", 8)] (fun _ ↦ 0) 0 with
    roRegions := [2] }

end

set_option Elab.async false

sym_walk e0W := run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 0)
sym_walk e3W := run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 3)
sym_walk backW := run OnceCall.code OnceCall.jumpTargets [] 77 sBack
sym_walk cutW := run OnceCall.code OnceCall.jumpTargets [15] 0 sCut

public section

/-- **From the word `0`**: the one exit is the return. -/
theorem entry0_eq : run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 0) =
    some [⟨[], e0W.S0, .ret (.load 0 112 8)⟩] := e0W

/-- **From the word `3`**: the one exit is the call of the closure through the vtable's `call_mut`
word, returning to directive 77. -/
theorem entry3_eq : run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 3) =
    some [⟨[], e3W.S0, .callAt (.load 4 0 8) 77⟩] := e3W

/-- **From the closure's return, the word `1`**: the one exit is the return. -/
theorem back_eq : run OnceCall.code OnceCall.jumpTargets [] 77 sBack =
    some [⟨[], backW.S0, .ret (.load 0 112 8)⟩] := backW

/-- The state at the closure's call, from the word `3`: RSP the return address's slot, RBP at 104,
RBX the word; the word holds `1` (the `lock cmpxchgl`'s write). -/
theorem e3_regs : e3W.S0.reg .rsp = some (.ptr 0 0) ∧ e3W.S0.reg .rbp = some (.ptr 0 104) ∧
    e3W.S0.reg .rbx = some (.ptr 1 0) := by decide

theorem e3_word : ∀ i < 4, findWrite 1 (0 + i) e3W.S0.mem = some (.lit 1, i) := by decide

/-- **The cut walk**: the prologue reaches the load of directive 15. -/
theorem cut_eq : run OnceCall.code OnceCall.jumpTargets [15] 0 sCut =
    some [⟨[], cutW.S0, .at 15⟩] := cutW

theorem cutW_rsp : cutW.S0.reg .rsp = some (.ptr 0 8) := by decide

/-! ## The entry walks run from every `OncePre` state -/

section Entry

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m : MachineData}

/-- The 120 bytes from `rsp − 112` are on the stack `OncePre` gives. -/
theorem stack_in (hrt : RtPre rt (S + onceFrame) σ m) {q : BitVec 64}
    (hq : InRange (rspOf m - 112#64) 120 q) : scratchRet m (S + onceFrame) q := by
  have hR := hrt.1.1
  have htop := hrt.1.2.1
  have hof : S + onceFrame = S + 112 := rfl
  have h112 : (rspOf m - 112#64).toNat = (rspOf m).toNat - 112 := toNat_sub_of_le (by omega)
  rw [inRange_iff (by rw [h112]; omega), h112] at hq
  rw [scratchRet_iff hR htop, hof]
  omega

/-- The stack region: data memory, not wrapping around. -/
theorem stack_region (hrt : RtPre rt (S + onceFrame) σ m) :
    Mapped m.dmem (rspOf m - 112#64) 120 ∧ NoWrap (rspOf m - 112#64) 120 := by
  have hR := hrt.1.1
  have htop := hrt.1.2.1
  have hof : S + onceFrame = S + 112 := rfl
  have h112 : (rspOf m - 112#64).toNat = (rspOf m).toNat - 112 := toNat_sub_of_le (by omega)
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [h112]; omega⟩
  have hs := stackOk_down hrt.1 (show 112 ≤ S + onceFrame by omega)
  exact hs.2.2 i (by omega)

/-- **The entry walks' environment is well formed and matches** every `OncePre` state with the word
`w`: the writable stack and word apart from each other and from the read-only GOT slots and `call_mut`
word, which the clauses of `OncePre` give (`GotOffStack`, `GotApart`, `OnceErrnoSlot`, `SlotApart`). -/
theorem entry_match (hpre : OncePre rt S σ f m) {w : Nat} (hw : WordAt m.dmem (reg m .rdi) 4 w)
    (hwv : (BitVec.ofNat 64 w).toNat = w) (ret : BitVec 64) :
    (envE m ret).WFRo ∧ Match (envE m ret) (sEntry w) m := by
  obtain ⟨⟨⟨hrt, -, -, -, hnwW, hwOff, hgotW, hf, hnwf⟩, hsa⟩, hE, hEa⟩ := oncePre_iff_noErrno.mp hpre
  obtain ⟨hsm, hsn⟩ := stack_region hrt
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hrt.2.2.2.2.1.1 "syscall" hsys
  have a01 : Apart (rspOf m - 112#64) 120 (reg m .rdi) 4 :=
    apart_of_no_byte (by decide) hsn fun i hi hin ↦
      (hwOff _ (inRange_add hi (by omega))).2 (stack_in hrt hin)
  have a02 : Apart (rspOf m - 112#64) 120 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) hsn fun i hi hin ↦ hrt.2.2.2.2.2 _ hsys i hi (stack_in hrt hin)
  have a03 : Apart (rspOf m - 112#64) 120 (gotAddr "__errno_location") 8 :=
    apart_of_no_byte (by decide) hsn fun i hi hin ↦ (hE.2.2 i hi).2 (stack_in hrt hin)
  have a04 : Apart (rspOf m - 112#64) 120 (reg m .rdx + 32#64) 8 :=
    apart_of_no_byte (by decide) hsn fun i hi hin ↦
      (hsa _ (inRange_add hi (by omega))).1 (stack_in hrt hin)
  have a12 : Apart (reg m .rdi) 4 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) hnwW fun i hi hin ↦ hgotW _ hsys i hi hin
  have a14 : Apart (reg m .rdi) 4 (reg m .rdx + 32#64) 8 :=
    apart_of_no_byte (by decide) hnwW fun i hi hin ↦ (hsa _ (inRange_add hi (by omega))).2 hin
  have hwf : (envE m ret).WFRo := by
    refine Env.wf_of_ro ⟨⟨hsm, hsn⟩, ⟨hw.1, hnwW⟩, ⟨hgs.1.1, hgs.2.1⟩, ⟨hE.1, hE.2.1⟩, ⟨hf.1, hnwf⟩,
      trivial⟩ ?_
    intro r r' b b' n n' hro hne hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; exact a01
    | 0, 2, hb, hb' => cases hb; cases hb'; exact a02
    | 0, 3, hb, hb' => cases hb; cases hb'; exact a03
    | 0, 4, hb, hb' => cases hb; cases hb'; exact a04
    | 1, 0, hb, hb' => cases hb; cases hb'; exact Or.symm a01
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb' => cases hb; cases hb'; exact a12
    | 1, 3, hb, hb' => cases hb; cases hb'; exact hEa
    | 1, 4, hb, hb' => cases hb; cases hb'; exact a14
    | 0, _ + 5, _, hb' => nomatch hb'
    | 1, _ + 5, _, hb' => nomatch hb'
    | 2, _, _, _ => exact (hro (show 2 ∈ [2, 3, 4] by decide)).elim
    | 3, _, _, _ => exact (hro (show 3 ∈ [2, 3, 4] by decide)).elim
    | 4, _, _, _ => exact (hro (show 4 ∈ [2, 3, 4] by decide)).elim
    | _ + 5, _, hb, _ => nomatch hb
  have hm0 : Match (envE m ret) sEntry0 m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨?_, ?_, trivial⟩
      trivial trivial
    · show rspOf m = (rspOf m - 112#64) + BitVec.ofInt 64 112
      rw [show BitVec.ofInt 64 112 = 112#64 by decide, BitVec.sub_add_cancel]
    · show reg m .rdi = reg m .rdi + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · show reg m .rdx = (reg m .rdx + 32#64) + BitVec.ofInt 64 (-32)
      rw [show BitVec.ofInt 64 (-32) = -BitVec.ofNat 64 32 by decide, ← BitVec.sub_eq_add_neg,
        BitVec.add_sub_cancel]
    · show gotAddr "syscall" = _
      rw [gotAddr, show gotLabel "syscall" = "syscall@GOTPCREL" by decide]
    · show gotAddr "__errno_location" = _
      rw [gotAddr, show gotLabel "__errno_location" = "__errno_location@GOTPCREL" by decide]
  refine ⟨hwf, hm0.withKnownBytes fun i hi ↦ ?_⟩
  show m.dmem.get? (reg m .rdi + BitVec.ofNat 64 (0 + i)) =
    some (UInt8.ofNat ((BitVec.ofNat 64 w).toNat / 2 ^ (8 * i)))
  rw [Nat.zero_add, hw.byte hi, hwv, Nat.pow_mul]

end Entry

section Reach

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m : MachineData} {k : Nat}

theorem entry_pc (hp : Placed OnceCall.code k) :
    Kraken.label! onceCallLabel = Host.addrOf (k + 0) := by
  rw [show onceCallLabel = OnceCall.entryLabel from rfl, hp.label OnceCall.entry_at, entry_zero]

/-- **From an entry with the word `0` the run reaches the return**, and nothing else: the one exit of
`entry0_eq`, at the return address the entry's stack holds. -/
theorem entry0_reaches (hp : Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h0 : WordAt m.dmem (reg m .rdi) 4 0) :
    Eventually (step1 Host.exe)
      (fun t ↦ ∃ lf ∈ [(⟨[], e0W.S0, .ret (.load 0 112 8)⟩ : Leaf)], lf.Holds (envE m 0) k t)
      ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨hwf, hm⟩ := entry_match hpre h0 rfl 0
  rw [entry_pc hp]
  exact walk_cases (st := ⟨m, Host.addrOf (k + 0)⟩) hp entry0_eq hwf
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; trivial) rfl hm
    fun lf hlf st h ↦ .done _ ⟨lf, hlf, h⟩

/-- **From an entry with the word `3` the run reaches the call of the closure** through the vtable's
`call_mut` word, and nothing else: the one exit of `entry3_eq`. -/
theorem entry3_reaches (hp : Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h3 : WordAt m.dmem (reg m .rdi) 4 3) :
    Eventually (step1 Host.exe)
      (fun t ↦ ∃ lf ∈ [(⟨[], e3W.S0, .callAt (.load 4 0 8) 77⟩ : Leaf)],
        lf.Holds (envE m (Host.addrOf (k + 77)).toBitVec) k t)
      ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨hwf, hm⟩ := entry_match hpre h3 rfl (Host.addrOf (k + 77)).toBitVec
  rw [entry_pc hp]
  exact walk_cases (st := ⟨m, Host.addrOf (k + 0)⟩) hp entry3_eq hwf
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; rfl) rfl hm
    fun lf hlf st h ↦ .done _ ⟨lf, hlf, h⟩

/-- **From the closure's return, the run reaches `Once::call`'s return**, the semantic state at
directive 77 derived from the walk's call leaf and the closure's `OnceReturn`, not assumed: RSP 8 above
the call's (the return), RBP and RBX kept (`Saved`), the word as the call left it (`1`: `OnceReturn` keeps
it), the frame kept. -/
theorem back_reaches (hp : Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h3 : WordAt m.dmem (reg m .rdi) 4 3) {t : MachineState}
    (ht : Leaf.Holds (envE m (Host.addrOf (k + 77)).toBitVec) k ⟨[], e3W.S0, .callAt (.load 4 0 8) 77⟩ t)
    {m2 : MachineData} (hret : OnceReturn m t.data m2) (hrsp2 : rspOf m2 = rspOf t.data + 8#64) :
    Eventually (step1 Host.exe)
      (fun u ↦ ∃ lf ∈ [(⟨[], backW.S0, .ret (.load 0 112 8)⟩ : Leaf)],
        lf.Holds (Env.ofMachine m2 [(rspOf m - 112#64, 120), (reg m .rdi, 4)] (fun _ ↦ 0) 0) k u)
      ⟨m2, Host.addrOf (k + 77)⟩ := by
  obtain ⟨hwf, -⟩ := entry_match hpre h3 rfl (Host.addrOf (k + 77)).toBitVec
  obtain ⟨⟨⟨hrt, -, -, -, hnwW, hwOff, -, -, -⟩, -⟩, -, -⟩ := oncePre_iff_noErrno.mp hpre
  obtain ⟨hmt, -, -⟩ := ht
  obtain ⟨hsv, -, hkeep, -⟩ := hret
  obtain ⟨hsm, hsn⟩ := stack_region hrt
  have hkt : Kept m.dmem t.data.dmem := hmt.kept_ro hwf
  have hk2 : Kept m.dmem m2.dmem := fun p h ↦ hsv.2 _ (hkt p h)
  have a01 : Apart (rspOf m - 112#64) 120 (reg m .rdi) 4 :=
    apart_of_no_byte (by decide) hsn fun i hi hin ↦
      (hwOff _ (inRange_add hi (by omega))).2 (stack_in hrt hin)
  let E := Env.ofMachine m2 [(rspOf m - 112#64, 120), (reg m .rdi, 4)] (fun _ ↦ 0) 0
  have hwf2 : E.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hk2 _ (hsm i hi), hsn⟩, ⟨fun i hi ↦ hk2 _ (h3.1 i hi), hnwW⟩, trivial⟩
      (List.pairwise_pair.mpr a01)
  obtain ⟨er, eb, ex⟩ := e3_regs
  have hrspt : rspOf t.data = rspOf m - 112#64 := by
    rw [show rspOf t.data = _ from hmt.regs .rsp _ er]
    show (rspOf m - 112#64) + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  -- The word's bytes at the call: the walk's write of `1`.
  have hwt := hmt.bytesAt_write (r := 1) (o := 0) (n := 4) (b := reg m .rdi) (sz := 4) rfl (by decide)
    (v := .lit 1) e3_word
  have hm0 : Match E (init [120, 4] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rbx, .ptr 1 0)]) m2 := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf m2 = (rspOf m - 112#64) + BitVec.ofInt 64 8
      rw [hrsp2, hrspt, show BitVec.ofInt 64 8 = 8#64 by decide]
    · show m2.regs.get64 .rbp = (rspOf m - 112#64) + BitVec.ofInt 64 104
      rw [hsv.1 .rbp rfl, hmt.regs .rbp _ eb]
      rfl
    · show m2.regs.get64 .rbx = reg m .rdi + BitVec.ofInt 64 0
      rw [hsv.1 .rbx rfl, hmt.regs .rbx _ ex]
      rfl
  have hm2 : Match E sBack m2 := hm0.withKnownBytes fun i hi ↦ by
    show m2.dmem.get? (reg m .rdi + BitVec.ofNat 64 (0 + i)) = some (byteOf ((Sym.lit 1).eval E) i)
    rw [hkeep _ (.inr (by rw [Nat.zero_add]; exact inRange_add hi (by omega)))]
    have := hwt i (by simp; omega)
    simp only [List.getElem_map, List.getElem_range, BitVec.add_zero] at this
    rw [Nat.zero_add, this]
    rfl
  exact walk_cases (st := ⟨m2, Host.addrOf (k + 77)⟩) hp back_eq hwf2.toWFRo
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; trivial) rfl hm2
    fun lf hlf st h ↦ .done _ ⟨lf, hlf, h⟩

end Reach

/-! ## Without the mapping -/

/-- **A load from bytes that are not data memory has no successor.** -/
theorem load_none {s : MachineData} {a : BitVec 64} {w : Width} {ret : w.type → MachineData → Effects}
    {post : MachineState → Prop} (h : Mem.loadInt s.dmem a w.bytes = none) :
    ¬ (s.load a w ret).All post := by
  unfold MachineData.load
  rw [Kraken.Effects.All_require_read_access, h]
  exact id

/-- `loadInt` of bytes not all data memory is `none`. -/
theorem loadInt_none {d : DataMem} {a : BitVec 64} {n : Nat} (h : ¬ Mapped d a n) :
    Mem.loadInt d a n = none := by
  cases hl : Mem.loadInt d a n with
  | none => rfl
  | some v => exact absurd (get?_isSome_of_loadInt (by rw [hl]; rfl)) h

/-- A byte that is not data memory at the walk's start is not after it: the walk writes only its
regions, which are data memory. -/
theorem unmapped_kept [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WFRo) {q : BitVec 64} (hq : env.mem0.get? q = none) : m.dmem.get? q = none := by
  rw [hm.outside q fun r b sz hb hc ↦ ?_]
  · exact hq
  have hnw := hwf.noWrap r b sz hb
  have hmap := hwf.mapped r b sz hb (q.toNat - b.toNat) (by omega)
  have hq' : b + BitVec.ofNat 64 (q.toNat - b.toNat) = q :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_of_lt (by omega)]; omega)
  rw [hq', hq] at hmap
  exact absurd hmap (by simp)

section Miss

variable [Host] {k : Nat}

/-- A step from an instruction's address is its semantics (the converse of `step1_of_interp`). -/
theorem interp_of_step1 {k : Nat} {i : Instr} (hd : Host.prog[k]? = some (.instr i))
    {post : MachineState → Prop} {s : MachineData} (h : step1 Host.exe ⟨s, Host.addrOf k⟩ post) :
    (Directive.interp (.instr i) s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post := by
  have hsucc := Host.addrOf_succ hd
  obtain ⟨n, hsize⟩ : ∃ n, Host.layout.size k = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by simp only [Kraken.Layout.size, hd]; exact Host.layout.instrSize_pos k)).symm⟩
  unfold step1 Executable.step at h
  dsimp only at h
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd (by omega))] at h
  rw [hsucc, hsize]
  simp only [Directives.interp, hsize] at h
  exact h

/-- **The load of `__errno_location`'s slot stops the machine** when the slot is not all data memory:
from directive 15 no step has a successor. -/
theorem errno_stuck (hp : Placed OnceCall.code k) {d : MachineData} {post : MachineState → Prop}
    (hun : ¬ Mapped d.dmem (gotAddr "__errno_location") 8) :
    ¬ step1 Host.exe ⟨d, Host.addrOf (k + 15)⟩ post := by
  intro h
  have hd : Host.prog[k + 15]? = some errnoLoad := hp.1.getElem?_of errnoLoad_at rfl
  have h' := interp_of_step1 hd h
  have hA := (match_nil d).addr (S := init []) (a := errnoAddr)
    (x := .label "__errno_location@GOTPCREL") rfl ⟨Host.addrOf (k + 15), Host.addrOf (k + 15 + 1)⟩
  simp only [errnoAddr, Directive.interp, Instr.interp, Kraken.X64.Operation.interp, Operand.interp,
    RegOrMem.interp, Kraken.Effects.All] at h'
  simp only [errnoAddr] at hA
  rw [hA] at h'
  refine load_none (loadInt_none ?_) h'
  show ¬ Mapped d.dmem (Kraken.Labels.label! "__errno_location@GOTPCREL").toBitVec 8
  rwa [gotAddr, show gotLabel "__errno_location" = "__errno_location@GOTPCREL" by decide] at hun

/-- At a state with no successor, what is inevitable holds already. -/
theorem eventually_dead {X : MachineState → Prop} {s : MachineState}
    (hd : ∀ post, ¬ step1 Host.exe s post) (h : Eventually (step1 Host.exe) X s) : X s := by
  cases h with
  | done _ h => exact h
  | step _ mid hs _ => exact (hd _ hs).elim

variable {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m : MachineData}

/-- **From a `OncePreNoErrno` state the prologue reaches the load** (directive 15) with RSP 104 below
the entry's, the slot still not all data memory. -/
theorem miss_reach (hp : Placed OnceCall.code k) (hpre : OncePreNoErrno rt S σ f m)
    (hun : ¬ Mapped m.dmem (gotAddr "__errno_location") 8) :
    Eventually (step1 Host.exe)
      (fun t ↦ t.pc = Host.addrOf (k + 15) ∧ rspOf t.data = rspOf m - 104#64 ∧
        ¬ Mapped t.data.dmem (gotAddr "__errno_location") 8)
      ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨⟨hrt, -, -, hw, hnwW, hwOff, hgotW, -, -⟩, -⟩ := hpre
  obtain ⟨hsm, hsn⟩ := stack_region hrt
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hrt.2.2.2.2.1.1 "syscall" hsys
  have hwm : Mapped m.dmem (reg m .rdi) 4 := by rcases hw with hw | hw <;> exact hw.1
  have a01 : Apart (rspOf m - 112#64) 120 (reg m .rdi) 4 :=
    apart_of_no_byte (by decide) hsn fun i hi hin ↦
      (hwOff _ (inRange_add hi (by omega))).2 (stack_in hrt hin)
  have a02 : Apart (rspOf m - 112#64) 120 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) hsn fun i hi hin ↦ hrt.2.2.2.2.2 _ hsys i hi (stack_in hrt hin)
  have a12 : Apart (reg m .rdi) 4 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) hnwW fun i hi hin ↦ hgotW _ hsys i hi hin
  have hwf : (envC m).WFRo := by
    refine Env.wf_of_ro ⟨⟨hsm, hsn⟩, ⟨hwm, hnwW⟩, ⟨hgs.1.1, hgs.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; exact a01
    | 0, 2, hb, hb' => cases hb; cases hb'; exact a02
    | 1, 0, hb, hb' => cases hb; cases hb'; exact Or.symm a01
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb' => cases hb; cases hb'; exact a12
    | 0, _ + 3, _, hb' => nomatch hb'
    | 1, _ + 3, _, hb' => nomatch hb'
    | 2, _, _, _ => exact (hro (show 2 ∈ [2] by decide)).elim
    | _ + 3, _, hb, _ => nomatch hb
  have hm : Match (envC m) sCut m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨?_, trivial⟩ trivial trivial
    · show rspOf m = (rspOf m - 112#64) + BitVec.ofInt 64 112
      rw [show BitVec.ofInt 64 112 = 112#64 by decide, BitVec.sub_add_cancel]
    · show reg m .rdi = reg m .rdi + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · show gotAddr "syscall" = _
      rw [gotAddr, show gotLabel "syscall" = "syscall@GOTPCREL" by decide]
  obtain ⟨i, hi, hni⟩ : ∃ i < 8, m.dmem.get? (gotAddr "__errno_location" + BitVec.ofNat 64 i) = none := by
    refine Classical.byContradiction fun hc ↦ hun fun i hi ↦ ?_
    cases hq : m.dmem.get? (gotAddr "__errno_location" + BitVec.ofNat 64 i) with
    | none => exact (hc ⟨i, hi, hq⟩).elim
    | some _ => rfl
  rw [entry_pc hp]
  refine walk_cases (st := ⟨m, Host.addrOf (k + 0)⟩) hp cut_eq hwf
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; trivial) rfl hm fun lf hlf st h ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm', -, hpc⟩ := h
  refine .done _ ⟨hpc, ?_, fun hmap ↦ ?_⟩
  · show st.data.regs.get64 .rsp = _
    rw [hm'.regs .rsp _ cutW_rsp]
    show (rspOf m - 112#64) + BitVec.ofInt 64 8 = _
    rw [show BitVec.ofInt 64 8 = 8#64 by decide]
    bv_omega
  · have h1 := hmap i hi
    rw [unmapped_kept hm' hwf (q := gotAddr "__errno_location" + BitVec.ofNat 64 i) hni] at h1
    exact absurd h1 (by simp)

/-- **Without the slot's mapping the call does not return**: from a `OncePreNoErrno` state whose
`__errno_location` slot is not all data memory and whose return address starts no directive, the
return that `OnceCallSpec` promises is not inevitable. -/
theorem miss_not_returns (hp : Placed OnceCall.code k) (hpre : OncePreNoErrno rt S σ f m)
    (hun : ¬ Mapped m.dmem (gotAddr "__errno_location") 8)
    (hna : Host.exe.directivesAtAddress (retOf m) = []) {Q : MachineData → MachineData → Prop} :
    ¬ Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ False)
      ⟨m, Kraken.label! onceCallLabel⟩ := by
  intro hP
  have hQ := miss_reach hp hpre hun
  have hne : rspOf m + 8#64 ≠ rspOf m - 104#64 := by bv_omega
  refine never (eventually_weaken _ _ (fun _ ↦ False) _ (fun t ht ↦ ?_) (meet hP hQ))
  rcases ht with ⟨hp', hq'⟩ | ⟨hq', hp'⟩
  · rcases hp' with ⟨h1, h2, -⟩ | h
    · have hq := eventually_stuck (by rw [h1]; exact hna) hq'
      exact hne (h2.symm.trans hq.2.1)
    · exact h
  · obtain ⟨d, pc⟩ := t
    obtain ⟨h1, h2, h3⟩ := hq'
    simp only at h1 h2 h3
    subst h1
    rcases eventually_dead (fun _ ↦ errno_stuck hp h3) hp' with ⟨-, h2', -⟩ | h
    · exact hne (h2'.symm.trans h2)
    · exact h

end Miss

/-! ## The state, from `m₀` -/

section State

variable {m₀ : MachineData} {a f : Int64}

/-- The `Once` word `0`'s 8 bytes at `rsp − 120`. -/
def missMem1 (m₀ : MachineData) : DataMem := Mem.storeInt m₀.dmem (rspOf m₀ - 120#64) 8 (0#64).toInt

/-- Then the `call_mut` word `f` at `rsp − 136`. -/
def missMem2 (m₀ : MachineData) (f : Int64) : DataMem :=
  Mem.storeInt (missMem1 m₀) (rspOf m₀ - 136#64) 8 f.toBitVec.toInt

/-- **The state**, from `m₀`: RDI the word at `rsp − 120` (holding `0`), RDX `rsp − 168` (so the
`call_mut` word `rdx + 32` is `rsp − 136`, holding `f`), the return address `a`, the direction flag
clear. -/
def missState (m₀ : MachineData) (a f : Int64) : MachineData :=
  { m₀ with
    regs := (m₀.regs.set64 .rdi (rspOf m₀ - 120#64)).set64 .rdx (rspOf m₀ - 168#64)
    df := false
    dmem := Mem.storeInt (missMem2 m₀ f) (rspOf m₀) 8 a.toBitVec.toInt }

theorem miss_rsp : rspOf (missState m₀ a f) = rspOf m₀ := by
  show ((m₀.regs.set64 .rdi _).set64 .rdx _).get64 .rsp = _
  rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide)]
  rfl

theorem miss_rdi : reg (missState m₀ a f) .rdi = rspOf m₀ - 120#64 := by
  show ((m₀.regs.set64 .rdi _).set64 .rdx _).get64 .rdi = _
  rw [get64_set64_ne _ _ (by decide), get64_set64_self]

theorem miss_rdx : reg (missState m₀ a f) .rdx = rspOf m₀ - 168#64 := by
  show ((m₀.regs.set64 .rdi _).set64 .rdx _).get64 .rdx = _
  rw [get64_set64_self]

theorem miss_retOf : retOf (missState m₀ a f) = a := by
  refine (retOf_of_loadInt ?_).trans (Int64.ofBitVec_toBitVec _)
  rw [miss_rsp]
  exact loadInt_storeInt_self _ _ _

theorem miss_kept : Kept m₀.dmem (missState m₀ a f).dmem :=
  fun p h ↦ kept_storeInt _ _ _ p (kept_storeInt _ _ _ p (kept_storeInt _ _ _ p h))

theorem miss_slot : reg (missState m₀ a f) .rdx + 32#64 = rspOf m₀ - 136#64 := by
  rw [miss_rdx]; bv_omega

variable {S : Nat} (hR : S ≤ (rspOf m₀).toNat) (htop : (rspOf m₀).toNat + 8 ≤ 2 ^ 64) (hS : 136 ≤ S)
include hR htop hS

theorem miss_nums :
    (rspOf m₀ - 120#64).toNat = (rspOf m₀).toNat - 120 ∧ (rspOf m₀ - 136#64).toNat = (rspOf m₀).toNat - 136 ∧
      (rspOf m₀ - 112#64).toNat = (rspOf m₀).toNat - 112 :=
  ⟨toNat_sub_of_le (by omega), toNat_sub_of_le (by omega), toNat_sub_of_le (by omega)⟩

/-- **The state changes only bytes of `m₀`'s stack.** -/
theorem miss_same : SameOutside m₀.dmem (missState m₀ a f).dmem (scratchRet m₀ S) := by
  obtain ⟨h1, h2, -⟩ := miss_nums hR htop hS
  intro p hp
  rw [scratchRet_iff hR htop] at hp
  have o1 : ¬ InRange (rspOf m₀ - 120#64) 8 p := by rw [inRange_iff (by rw [h1]; omega), h1]; omega
  have o2 : ¬ InRange (rspOf m₀ - 136#64) 8 p := by rw [inRange_iff (by rw [h2]; omega), h2]; omega
  have o3 : ¬ InRange (rspOf m₀) 8 p := by rw [inRange_iff (by omega)]; omega
  show (Mem.storeInt (Mem.storeInt (Mem.storeInt m₀.dmem _ 8 _) _ 8 _) _ 8 _).get? p = _
  rw [get?_storeInt_out o3, get?_storeInt_out o2, get?_storeInt_out o1]

/-- The word's bytes: `0`'s. -/
theorem miss_word_byte {i : Nat} (hi : i < 8) :
    (missState m₀ a f).dmem.get? (rspOf m₀ - 120#64 + BitVec.ofNat 64 i) =
      some (UInt8.ofNat ((0#64).toNat / 2 ^ (8 * i))) := by
  obtain ⟨h1, h2, -⟩ := miss_nums hR htop hS
  have hq : (rspOf m₀ - 120#64 + BitVec.ofNat 64 i).toNat = (rspOf m₀).toNat - 120 + i := by
    rw [toNat_add_of_lt (by omega), h1]
  show (Mem.storeInt (Mem.storeInt (missMem1 m₀) _ 8 _) _ 8 _).get? _ = _
  rw [get?_storeInt_out (by rw [inRange_iff (by omega), hq]; omega),
    get?_storeInt_out (by rw [inRange_iff (by rw [h2]; omega), hq, h2]; omega)]
  exact get?_of_loadInt (loadInt_storeInt_self _ _ _) hi

/-- The `call_mut` word's bytes: `f`'s. -/
theorem miss_slot_byte {i : Nat} (hi : i < 8) :
    (missState m₀ a f).dmem.get? (rspOf m₀ - 136#64 + BitVec.ofNat 64 i) =
      some (UInt8.ofNat (f.toBitVec.toNat / 2 ^ (8 * i))) := by
  obtain ⟨-, h2, -⟩ := miss_nums hR htop hS
  have hq : (rspOf m₀ - 136#64 + BitVec.ofNat 64 i).toNat = (rspOf m₀).toNat - 136 + i := by
    rw [toNat_add_of_lt (by omega), h2]
  show (Mem.storeInt (missMem2 m₀ f) _ 8 _).get? _ = _
  rw [get?_storeInt_out (by rw [inRange_iff (by omega), hq]; omega)]
  exact get?_of_loadInt (loadInt_storeInt_self _ _ _) hi

end State

section Pre

variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {S : Nat} {m₀ : MachineData} {a f : Int64}

/-- The runtime's precondition at the state, with `Once::call`'s 112 bytes of stack. -/
theorem miss_rtPre (h0 : RtPre rt S σ m₀) (hS : 136 ≤ S) :
    RtPre rt (0 + onceFrame) σ (missState m₀ a f) := by
  obtain ⟨⟨hR, htop, hmap⟩, hinv, ⟨hlo, hld, hlm⟩, hown, ⟨hgw, hgl, hgp⟩, hgo⟩ := h0
  have hsame := miss_same (a := a) (f := f) hR htop hS
  have hkept := miss_kept (m₀ := m₀) (a := a) (f := f)
  have hof : 0 + onceFrame = 112 := rfl
  have hsub : ∀ p, scratchRet (missState m₀ a f) (0 + onceFrame) p → scratchRet m₀ S p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [miss_rsp, hof]; omega) (by rw [miss_rsp]; omega), miss_rsp, hof] at hp
    rw [scratchRet_iff hR htop]; omega
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, (missState m₀ a f).dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      m₀.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦ hsame _ (hgo l hl i hi)
  refine ⟨⟨by rw [miss_rsp, hof]; omega, by rw [miss_rsp]; exact htop, fun i hi ↦ ?_⟩,
    rt.inv_frame σ _ _ hinv fun p hp ↦ hsame p fun hs ↦ hown p hs hp,
    ⟨hlo, hld, fun b hb ↦ ⟨fun i hi ↦ hkept _ ((hlm b hb).1 i hi), (hlm b hb).2⟩⟩,
    fun p hp ↦ hown p (hsub p hp), ⟨fun l hl ↦ ⟨(hgw l hl).1.of_agree (hgot l hl), (hgw l hl).2⟩, hgl, hgp⟩,
    fun l hl i hi hs ↦ hgo l hl i hi (hsub _ hs)⟩
  have hi' : i < 120 := by rw [hof] at hi; exact hi
  have e1 : (rspOf m₀ - BitVec.ofNat 64 S).toNat = (rspOf m₀).toNat - S := toNat_sub_of_le hR
  have e2 : (rspOf m₀ - BitVec.ofNat 64 112).toNat = (rspOf m₀).toNat - 112 := toNat_sub_of_le (by omega)
  have heq : rspOf m₀ - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 112 + i) =
      rspOf m₀ - BitVec.ofNat 64 112 + BitVec.ofNat 64 i :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_of_lt (by rw [e1]; omega), toNat_add_of_lt (by rw [e2]; omega), e1, e2]; omega)
  show ((missState m₀ a f).dmem.get? (rspOf (missState m₀ a f) - BitVec.ofNat 64 112 + BitVec.ofNat 64 i)).isSome
  rw [miss_rsp, ← heq]
  exact hkept _ (hmap _ (by omega))

/-- The word's bytes are on `m₀`'s stack, below `Once::call`'s. -/
theorem miss_word_stack (h0 : RtPre rt S σ m₀) (hS : 136 ≤ S) {p : BitVec 64}
    (hp : InRange (reg (missState m₀ a f) .rdi) 4 p) :
    scratchRet m₀ S p ∧ (rspOf m₀).toNat - 120 ≤ p.toNat ∧ p.toNat < (rspOf m₀).toNat - 116 := by
  have hR := h0.1.1
  have htop := h0.1.2.1
  obtain ⟨h1, -, -⟩ := miss_nums hR htop hS
  rw [miss_rdi, inRange_iff (by omega), h1] at hp
  rw [scratchRet_iff hR htop]
  omega

/-- **The state meets `OncePreNoErrno`** at the closure's stack `0`, for any closure `f`, from `m₀`
meeting the runtime's precondition with `S ≥ 136` bytes of stack and RSP `8` modulo `16`. -/
theorem miss_pre (h0 : RtPre rt S σ m₀) (hS : 136 ≤ S) (h16 : (rspOf m₀).toNat % 16 = 8) :
    OncePreNoErrno rt 0 σ f (missState m₀ a f) := by
  have hR := h0.1.1
  have htop := h0.1.2.1
  obtain ⟨h1, h2, -⟩ := miss_nums hR htop hS
  have h112 : 0 + onceFrame = 112 := rfl
  have hsr : ∀ p, scratchRet (missState m₀ a f) (0 + onceFrame) p →
      (rspOf m₀).toNat - 112 ≤ p.toNat ∧ p.toNat < (rspOf m₀).toNat + 8 := fun p hs ↦ by
    rw [scratchRet_iff (by rw [miss_rsp, h112]; omega) (by rw [miss_rsp]; omega), miss_rsp, h112] at hs
    exact hs
  refine ⟨⟨miss_rtPre h0 hS, rfl, by rw [miss_rsp]; exact h16, .inr ?_, ?_,
    fun p hp ↦ ⟨h0.2.2.2.1 p (miss_word_stack h0 hS hp).1, fun hs ↦ ?_⟩,
    fun l hl i hi hin ↦ h0.2.2.2.2.2 l hl i hi (miss_word_stack h0 hS hin).1, ?_, ?_⟩, fun p hp ↦ ?_⟩
  · rw [miss_rdi]
    exact wordAt_of_digits (by decide) fun i hi ↦ by
      rw [miss_word_byte hR htop hS (by omega), Nat.pow_mul]; rfl
  · show (reg (missState m₀ a f) .rdi).toNat + 4 ≤ 2 ^ 64
    rw [miss_rdi, h1]; omega
  · have := miss_word_stack h0 hS hp
    have := hsr p hs
    omega
  · rw [miss_slot]
    exact wordAt_of_digits f.toBitVec.isLt fun i hi ↦ by
      rw [miss_slot_byte hR htop hS hi, Nat.pow_mul]
  · show (reg (missState m₀ a f) .rdx + 32#64).toNat + 8 ≤ 2 ^ 64
    rw [miss_slot, h2]; omega
  · rw [miss_slot, inRange_iff (by rw [h2]; omega), h2] at hp
    refine ⟨fun hs ↦ ?_, fun hw ↦ ?_⟩
    · have := hsr p hs
      omega
    · rw [miss_rdi, inRange_iff (by rw [h1]; omega), h1] at hw
      omega

/-- The state's `__errno_location` slot is `m₀`'s, not all data memory: the state's stores are on
`m₀`'s stack, which is data memory. -/
theorem miss_unmapped (h0 : RtPre rt S σ m₀) (hS : 136 ≤ S)
    (hun : ¬ Mapped m₀.dmem (gotAddr "__errno_location") 8) :
    ¬ Mapped (missState m₀ a f).dmem (gotAddr "__errno_location") 8 := by
  have hR := h0.1.1
  have htop := h0.1.2.1
  intro hmap
  refine hun fun i hi ↦ ?_
  cases hq : m₀.dmem.get? (gotAddr "__errno_location" + BitVec.ofNat 64 i) with
  | some _ => rfl
  | none =>
    have hns : ¬ scratchRet m₀ S (gotAddr "__errno_location" + BitVec.ofNat 64 i) := fun hs ↦ by
      have e1 : (rspOf m₀ - BitVec.ofNat 64 S).toNat = (rspOf m₀).toNat - S := toNat_sub_of_le hR
      have hs' := hs
      rw [scratchRet_iff hR htop] at hs'
      set q := gotAddr "__errno_location" + BitVec.ofNat 64 i
      have heq : rspOf m₀ - BitVec.ofNat 64 S + BitVec.ofNat 64 (q.toNat - ((rspOf m₀).toNat - S)) = q :=
        BitVec.eq_of_toNat_eq (by rw [toNat_add_of_lt (by rw [e1]; omega), e1]; omega)
      have := h0.1.2.2 (q.toNat - ((rspOf m₀).toNat - S)) (by omega)
      rw [heq, hq] at this
      exact absurd this (by simp)
    have := hmap i hi
    rw [miss_same (a := a) (f := f) hR htop hS _ hns, hq] at this
    exact absurd this (by simp)

/-- **A witness of the new `OncePre`**, from `m₀` meeting the runtime's precondition with at least 136
bytes of stack, RSP `8` modulo `16` and `OnceErrnoSlot` at its stack: the same state, whose `Once` word
and `call_mut` word are on `m₀`'s stack, which the slot is off. Conditional on such an `m₀`. -/
theorem miss_oncePre (h0 : RtPre rt S σ m₀) (hS : 136 ≤ S) (h16 : (rspOf m₀).toNat % 16 = 8)
    (hE : OnceErrnoSlot S σ m₀) : OncePre rt 0 σ f (missState m₀ a f) := by
  have hR := h0.1.1
  have htop := h0.1.2.1
  obtain ⟨h1, -, -⟩ := miss_nums hR htop hS
  have hof : 0 + onceFrame = 112 := rfl
  have hsub : ∀ p, scratchRet (missState m₀ a f) (0 + onceFrame) p → scratchRet m₀ S p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [miss_rsp, hof]; omega) (by rw [miss_rsp]; omega), miss_rsp, hof] at hp
    rw [scratchRet_iff hR htop]; omega
  refine oncePre_iff_noErrno.mpr ⟨miss_pre h0 hS h16, ⟨fun i hi ↦ miss_kept _ (hE.1 i hi), hE.2.1,
    fun i hi ↦ ⟨(hE.2.2 i hi).1, fun hs ↦ (hE.2.2 i hi).2 (hsub _ hs)⟩⟩, ?_⟩
  exact apart_of_no_byte (by decide) (by rw [miss_rdi, h1]; omega) fun i hi hin ↦
    (hE.2.2 i hi).2 (miss_word_stack h0 hS hin).1

/-- **The new clause excludes the state**: its slot is not all data memory. -/
theorem miss_not_oncePre (h0 : RtPre rt S σ m₀) (hS : 136 ≤ S)
    (hun : ¬ Mapped m₀.dmem (gotAddr "__errno_location") 8) : ¬ OncePre rt 0 σ f (missState m₀ a f) :=
  fun h ↦ miss_unmapped h0 hS hun (oncePre_iff_noErrno.mp h).2.1.1

end Pre

section Spec

variable [Host] {rt : Runtime} {σ : RtState} {S : Nat} {m₀ : MachineData} {a : Int64} {k : Nat}

/-- **`OncePre` without the slot's clause does not give `Once::call`'s contract**, for the pinned
code: on a host where it is placed and an address `a` starts no directive, from any `m₀` meeting the
runtime's precondition with at least 136 bytes of stack, RSP `8` modulo `16` and the slot of
`__errno_location` not all data memory, `OnceCallSpecNoErrno rt 0` is false. -/
theorem not_onceCallSpecNoErrno (hp : Placed OnceCall.code k) (hna : Host.exe.directivesAtAddress a = [])
    (h0 : RtPre rt S σ m₀) (hS : 136 ≤ S) (h16 : (rspOf m₀).toNat % 16 = 8)
    (hun : ¬ Mapped m₀.dmem (gotAddr "__errno_location") 8) :
    ¬ OnceCallSpecNoErrno rt 0 :=
  fun hspec ↦ miss_not_returns (f := Host.addrOf (k + 95)) hp (miss_pre h0 hS h16)
    (miss_unmapped h0 hS hun) (by rw [miss_retOf]; exact hna)
    (hspec (fun _ ↦ False) σ (Host.addrOf (k + 95)) (· = missState m₀ a (Host.addrOf (k + 95)))
      (fun _ _ _ ↦ True) (fun _ _ ↦ retq_spec hp) _ ⟨rfl, miss_pre h0 hS h16⟩)

end Spec

end

#guard_axioms entry0_reaches
#guard_axioms entry3_reaches
#guard_axioms back_reaches
#guard_axioms not_onceCallSpecNoErrno
#guard_axioms miss_oncePre
#guard_axioms onceErrnoSlot_of_loader

end ProverAsm.Runtime.OnceErrno
