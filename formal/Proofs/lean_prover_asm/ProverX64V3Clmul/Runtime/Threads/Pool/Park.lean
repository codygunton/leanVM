module

public import ProverX64V3Clmul.Runtime.Threads.Pool.Segs
public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
public import ProverX64V3Clmul.Runtime.Threads.Pool.Loads
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public meta import ProverX64V3Clmul.Runtime.Threads.Pool.Walks
public meta import ProverX64V3Clmul.Runtime.Threads.Pool.Loads

/-!
# The walks of a worker's parking path (threads, step 2, the parking 69-188)

When its spin gives up (69), a worker parks: it sets its parked flag in the pool's array of workers (`xchgb` at 75),
reads the generation again (76), takes a reference to its current `Thread` (`lock incq` at 83), decrements its
parker's state (`lock decl` at 86) and, the state then `PARKED` (`-1`), waits on it by the futex (`syscall` through
RBX at 173, `__errno_location` through RBP at 176 on an error), until a `lock cmpxchgl` (154) takes the `NOTIFIED`
state back to `EMPTY`; then it drops the reference (`lock decq` at 89), restores R13 from `64(%rsp)` (90), clears the
flag (`xchgb` at 102), reads the generation (103) and goes back to the spin's count check (66, the generation as
remembered) or to the entry word's load (195, the generation moved). Directive = asm line − 233752.

The walks here run the code between those accesses on the worker's loop frame alone (`tW`, the 80 bytes at `sp − 8`,
as `Pool/Walks.lean`): `w70` .. `w178`, cut at `pCuts`. The accesses of other bytes are one directive each, their
bytes the only region: the parked flag (`s75`, `s102`, at RAX/RCX plus 8 times RDX/RSI plus 16), `CURRENT`'s word
(`s80`), the `Thread`'s strong count (`s83`, `s89`), the parker's state (`s86`, `s154`, `s160`), `errno` (`s177`);
the pool's words (69, 72, 76, 95, 98, 103) are `Pool/Loads.lean`'s `word_load` at offsets 584, 576 and 0.

The leaves (`sym_walk`'s report): `w70`, `w96` to the next load or to `panic_bounds_check` (a stop entry); `w77` to
80 or, the generation moved, to 95; `w81` to 83 or, `CURRENT` not set (at most 2), to 107 (`Thread::new`'s path);
`w84` to 86 or, the count overflowed, the `ud2` at 283; `w87` to 160 (parked) or 89; `w90` to 95 or `drop_slow` (the
count was 1); `w104` to 66 (R12 = R13) or 195 (R12 ≠ R13): `run104`; `w155` to 89 (the state taken) or 160; `w161` to
154 (the state not `PARKED`) or the futex call through RBX, back at 174; `w174` to 154 or `__errno_location` through
RBP, back at 177; `w178` to 160 (`EINTR`) or 154.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool

@[expose] public section

/-- The parking path's cuts: the accesses of bytes other than the loop frame, the way back (66, 195), and `Thread::new`'s
path (107). -/
def pCuts : List Nat := [66, 72, 75, 76, 80, 83, 86, 89, 95, 98, 102, 103, 107, 154, 160, 195]

/-- At `xchgb` of the parked flag, `16(%b, %i, 8)`: the flag alone, the address's base and index an alias of it. -/
def tFlag (b i : Reg64) : SState :=
  init [1] [] [] [] [(mkAdd64 (mkAdd64 (.reg b) (mkBin .mul .W64 (.reg i) (.lit 8))) (.lit 16), 0, 0)]

/-- At an access of the `n` bytes at `r + o`: those bytes alone. -/
def tAt (r : Reg64) (n : Nat) (o : Int) : SState := init [n] [(r, .ptr 0 (-o))]

end

set_option Elab.async false

sym_walk w70 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 70 tW
sym_walk w73 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 73 tW
sym_walk w77 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 77 tW
sym_walk w81 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 81 tW
sym_walk w84 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 84 tW
sym_walk w87 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 87 tW
sym_walk w90 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 90 tW
sym_walk w96 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 96 tW
sym_walk w99 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 99 tW
sym_walk w104 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 104 tW
sym_walk w155 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 155 tW
sym_walk w161 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 161 tW
sym_walk w174 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 174 tW
sym_walk w178 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 178 tW

/-! The accesses at the cuts, each one instruction. -/

sym_walk s75 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [76] 75 (tFlag .rax .rdx)
sym_walk s102 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [103] 102 (tFlag .rcx .rsi)
sym_walk s80 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [81] 80 (tAt .rax 8 0)
sym_walk s83 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [84] 83 (tAt .r12 8 (-16))
sym_walk s86 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [87] 86 (tAt .r12 4 40)
sym_walk s89 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [90] 89 (tAt .r12 8 0)
sym_walk s154 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [155] 154 (tAt .r13 4 0)
sym_walk s160 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [161] 160 (tAt .r13 4 0)
sym_walk s177 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [178] 177 (tAt .rax 4 0)
sym_walk gen69 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [70] 69 (tWord 584)
sym_walk gen72 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [73] 72 (tWord 576)
sym_walk gen76 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [77] 76 (tWord 0)
sym_walk gen95 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [96] 95 (tWord 584)
sym_walk gen98 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [99] 98 (tWord 576)
sym_walk gen103 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [104] 103 (tWord 0)

public section

/-! Each access is one step of the symbolic executor (`oneStep`), so `oneStep_sound` gives it from any memory in which
its bytes are data. -/

theorem ok75 : DrainWalk.oneStep Closure0Closure1Closure12.code 75 (tFlag .rax .rdx) s75.S0 = true := by
  decide +kernel
theorem ok102 : DrainWalk.oneStep Closure0Closure1Closure12.code 102 (tFlag .rcx .rsi) s102.S0 = true := by
  decide +kernel
theorem ok80 : DrainWalk.oneStep Closure0Closure1Closure12.code 80 (tAt .rax 8 0) s80.S0 = true := by decide +kernel
theorem ok83 : DrainWalk.oneStep Closure0Closure1Closure12.code 83 (tAt .r12 8 (-16)) s83.S0 = true := by
  decide +kernel
theorem ok86 : DrainWalk.oneStep Closure0Closure1Closure12.code 86 (tAt .r12 4 40) s86.S0 = true := by
  decide +kernel
theorem ok89 : DrainWalk.oneStep Closure0Closure1Closure12.code 89 (tAt .r12 8 0) s89.S0 = true := by decide +kernel
theorem ok160 : DrainWalk.oneStep Closure0Closure1Closure12.code 160 (tAt .r13 4 0) s160.S0 = true := by
  decide +kernel
theorem ok177 : DrainWalk.oneStep Closure0Closure1Closure12.code 177 (tAt .rax 4 0) s177.S0 = true := by
  decide +kernel

/-! The pool's loads on the path, for `word_load`: its length (584), the workers' array (576), the generation (0). -/

theorem ok69 : DrainWalk.oneStep Closure0Closure1Closure12.code 69 (tWord 584) gen69.S0 = true := by decide +kernel
theorem ok72 : DrainWalk.oneStep Closure0Closure1Closure12.code 72 (tWord 576) gen72.S0 = true := by decide +kernel
theorem ok76 : DrainWalk.oneStep Closure0Closure1Closure12.code 76 (tWord 0) gen76.S0 = true := by decide +kernel
theorem ok95 : DrainWalk.oneStep Closure0Closure1Closure12.code 95 (tWord 584) gen95.S0 = true := by decide +kernel
theorem ok98 : DrainWalk.oneStep Closure0Closure1Closure12.code 98 (tWord 576) gen98.S0 = true := by decide +kernel
theorem ok103 : DrainWalk.oneStep Closure0Closure1Closure12.code 103 (tWord 0) gen103.S0 = true := by
  decide +kernel

end

public section

variable [Host] {k : Nat} {sp p : BitVec 64} (hp : Placed Closure0Closure1Closure12.code k)
  (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

/-- **At a call from the parking path**: at `pc`, its return address the place `i`, RSP 8 below `sp`, the frame
mapped. -/
def PCall (k : Nat) (sp : BitVec 64) (pc : Int64) (i : Nat) (st : MachineState) : Prop :=
  st.pc = pc ∧ retOf st.data = Host.addrOf (k + i) ∧ rspOf st.data = sp - 8#64 ∧ Mapped st.data.dmem (wframe sp) 80

omit hp in
/-- A call leaf of a parking walk is a `PCall`. -/
theorem leaf_call {u : MachineState} {i : Nat} (hu : WAt k sp p i u) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hs : Match (envW sp u.data ret) S st.data) (hsp : S.reg .rsp = some (.ptr 0 0))
    {pc : Int64} {j : Nat} (hpc : st.pc = pc) (hr : retOf st.data = Host.addrOf (k + j)) :
    PCall k sp pc j st :=
  ⟨hpc, hr, (Start.leaf_ptr (o := 0) hs hsp).trans (BitVec.add_zero _),
    fun n hn ↦ hs.kept_ro (envW_wf hu.mapped hnw ret).toWFRo _ (hu.mapped n hn)⟩

/-- **After the pool's length** (70): to the array's load (72), or the bounds' panic. -/
theorem run70 {u : MachineState} (hu : WAt k sp p 70 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 72 st ∨
      PCall k sp (Kraken.label! "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check") 218 st) u :=
  wwalk (ret := (Host.addrOf (k + 218)).toBitVec) hp w70 hnw hu ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_call hnw hu hs rfl hq.1 hq.2)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the array's load** (73): to the flag's `xchgb` (75). -/
theorem run73 {u : MachineState} (hu : WAt k sp p 73 u) : Eventually (WAcc sp) (WAt k sp p 75) u :=
  wwalk (ret := 0) hp w73 hnw hu ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (leaf_wat hnw hu hs rfl rfl hq), trivial⟩

/-- **After the generation's load** (77): to `CURRENT`'s load (80) or, the generation moved, to 95. -/
theorem run77 {u : MachineState} (hu : WAt k sp p 77 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 95 st ∨ WAt k sp p 80 st) u :=
  wwalk (ret := 0) hp w77 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After `CURRENT`'s load** (81): to the count's `lock incq` (83) or, `CURRENT` at most 2, to 107. -/
theorem run81 {u : MachineState} (hu : WAt k sp p 81 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 107 st ∨ WAt k sp p 83 st) u :=
  wwalk (ret := 0) hp w81 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the count's `lock incq`** (84): to the parker's `lock decl` (86) or, the count overflowed, `ud2` (283). -/
theorem run84 {u : MachineState} (hu : WAt k sp p 84 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 283 st ∨ WAt k sp p 86 st) u :=
  wwalk (ret := 0) hp w84 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the parker's `lock decl`** (87): to its state's load (160, parked) or the count's `lock decq` (89). -/
theorem run87 {u : MachineState} (hu : WAt k sp p 87 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 160 st ∨ WAt k sp p 89 st) u :=
  wwalk (ret := 0) hp w87 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the count's `lock decq`** (90, R13 restored from `64(%rsp)`): to the length's load (95) or, the count
was 1, `drop_slow`. -/
theorem run90 {u : MachineState} (hu : WAt k sp p 90 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 95 st ∨ PCall k sp (Kraken.label!
      "_RNvMsn_NtCsgFX3jaOk65H_5alloc4syncINtB5_3ArcNtNtNtCs8ZKwes1zzDd_3std6thread6thread5InnerNtNtBM_5alloc6SystemE9drop_slowBM_")
      94 st) u :=
  wwalk (ret := (Host.addrOf (k + 94)).toBitVec) hp w90 hnw hu ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_call hnw hu hs rfl hq.1 hq.2)), trivial⟩

/-- **After the length's load** (96): to the array's load (98), or the bounds' panic. -/
theorem run96 {u : MachineState} (hu : WAt k sp p 96 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 98 st ∨
      PCall k sp (Kraken.label! "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check") 222 st) u :=
  wwalk (ret := (Host.addrOf (k + 222)).toBitVec) hp w96 hnw hu ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_call hnw hu hs rfl hq.1 hq.2)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the array's load** (99): to the flag's `xchgb` (102). -/
theorem run99 {u : MachineState} (hu : WAt k sp p 99 u) : Eventually (WAcc sp) (WAt k sp p 102) u :=
  wwalk (ret := 0) hp w99 hnw hu ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (leaf_wat hnw hu hs rfl rfl hq), trivial⟩

/-- **After the parker's `lock cmpxchgl`** (155): to the count's `lock decq` (89, the state taken) or its load
(160). -/
theorem run155 {u : MachineState} (hu : WAt k sp p 155 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 89 st ∨ WAt k sp p 160 st) u :=
  wwalk (ret := 0) hp w155 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the parker's load** (161): to the `lock cmpxchgl` (154, not parked) or the futex call through RBX. -/
theorem run161 {u : MachineState} (hu : WAt k sp p 161 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 154 st ∨
      PCall k sp (Int64.ofBitVec (reg u.data .rbx)) 174 st) u :=
  wwalk (ret := (Host.addrOf (k + 174)).toBitVec) hp w161 hnw hu ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_call hnw hu hs rfl hq.1 hq.2)), trivial⟩

/-- **After the futex returns** (174): to the `lock cmpxchgl` (154) or, RAX negative, `__errno_location` through
RBP. -/
theorem run174 {u : MachineState} (hu : WAt k sp p 174 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 154 st ∨
      PCall k sp (Int64.ofBitVec (reg u.data .rbp)) 177 st) u :=
  wwalk (ret := (Host.addrOf (k + 177)).toBitVec) hp w174 hnw hu ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_call hnw hu hs rfl hq.1 hq.2)), trivial⟩

/-- **After `errno`'s comparison** (178): to the parker's load (160, `EINTR`) or the `lock cmpxchgl` (154). -/
theorem run178 {u : MachineState} (hu : WAt k sp p 178 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 160 st ∨ WAt k sp p 154 st) u :=
  wwalk (ret := 0) hp w178 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **The way back from the parking** (104, after the generation's load into R12): to the spin's count check (66)
when R12 equals R13, else to the entry word's load (195); R12 and R13 as they were. -/
theorem run104 {u : MachineState} (hu : WAt k sp p 104 u) :
    Eventually (WAcc sp) (fun st ↦ reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
      ((WAt k sp p 66 st ∧ reg u.data .r12 = reg u.data .r13) ∨
        (WAt k sp p 195 st ∧ reg u.data .r12 ≠ reg u.data .r13))) u :=
  wwalk (ret := 0) hp w104 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ ⟨hs.regs .r12 _ rfl, hs.regs .r13 _ rfl, .inl ⟨leaf_wat hnw hu hs rfl rfl hq,
        by simpa [Start.eq64_eval] using hc.1⟩⟩,
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ ⟨hs.regs .r12 _ rfl, hs.regs .r13 _ rfl, .inr ⟨leaf_wat hnw hu hs rfl rfl hq,
        by simpa [Start.eq64_eval] using hc.1⟩⟩, trivial⟩

end

end ProverAsm.Threads.Pool
