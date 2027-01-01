module

public import ProverAsm.Runtime.X64.PoolInit.Array
public import ProverAsm.Runtime.X64.PoolInit.Made
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Runtime.X64.PoolInit.Walks
import ProverAsm.Runtime.X64.StopSite
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `POOL`'s closure with two threads or more (x86-64)

`closure_many`: with `T ≥ 2` threads the closure allocates and writes the workers' array and the `Pool`, starts the
threads `1` to `T - 1`, stores the `Pool`'s address in `POOL` and returns (`ClosurePostT`), or it stops. It uses the
contracts of `malloc`, `posix_memalign` and `__tls_get_addr`.

**Open**: `SpawnTurn`, one turn of the loop, from its head (directive `126`) to its test (`123`), starts one more thread. It
holds the turn's own instructions, the functions a turn calls, `pthread_create` and the worker's own start. Nothing else of
the closure is assumed.

`closure_many_or`: the same with the ends in any set `E` that has those of the closure's own code (`ClosureEnds`), the turn's too
(`SpawnTurnOr`).

`SpawnInv` is the loop's invariant: `PoolMade` with the threads started so far, what the run may have written (`VT`: with
threads, std's private statics too) and the frame's words the loop and the end read.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr (Frame Frame.congr Frame.get_eq Frame.mono Frame.of_post not_isNone_of_isSome
  scratch_iff toNat_add_of_lt)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- The number of threads, as the closure computes it: the counts' sum, or `1` for none. -/
def cntS : Sym :=
  .bin .add .W64 (.bin .add .W64 (.var 1) (.var 2))
    (.ite (.cmp .ult .W64 (.bin .add .W64 (.var 2) (.var 1)) (.lit 1)) (.lit 1) (.lit 0))

/-- The array's size: `24` bytes a worker. -/
def sizeS : Sym := .bin .add .W64 (.bin .mul .W64 cntS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 cntS (.lit 8)) (.lit 2))

/-- Before `posix_memalign`: region `1` (read-only) its GOT slot. -/
def alignS : SState :=
  (initRo [1] [744, 8] [(.rsp, .ptr 0 8)] [(gotLabel "posix_memalign", 1)]).withKnownBytes 1 0 8
    (.label "posix_memalign")

/-- After `posix_memalign`: region `1` the block, its address at `248` in the frame; `var 0` threads. -/
def poolManyS : SState :=
  ((init [744, 640] [(.rsp, .ptr 0 8), (.r14, .var 0), (.r15, .var 0), (.rbx, .var 1)]).withKnownBytes 0 40 8
    (.var 0)).withKnownBytes 0 248 8 (.ptr 1 0)

/-- The frame alone. -/
def frameS : SState := init [744] [(.rsp, .ptr 0 8)]

/-- The closure's end: region `1` `POOL`'s first word. -/
def endS : SState :=
  ((init [744, 8] [(.rsp, .ptr 0 8)]).withKnownBytes 0 136 8 (.var 0)).withKnownBytes 0 152 8 (.ptr 1 0)

sym_walk wN := run code jumpTargets [664, 46, 25] 0 (entryS (.var 1) (.var 2))
sym_walk s25 := run code jumpTargets [] 25 stopS
sym_walk wM := run code jumpTargets [] 88 alignS
sym_walk wP := run code jumpTargets [670, 114, 616] 94 poolManyS
sym_walk wG := run code jumpTargets [] 114 frameS
sym_walk wK := run code jumpTargets [126] 116 frameS
sym_walk wJ := run code jumpTargets [126, 616] 123 frameS
sym_walk wZ := run code jumpTargets [] 616 endS

/-- What the run may write with threads to start: `V`, and std's private statics. -/
def VT [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (q : BitVec 64) : Prop :=
  V Sc σ c P m q ∨ InStatics (spawnStatics tb) q

/-- **Bytes that the closure's run does not write**, at `r`, from its entry `m`: data memory that does not wrap around,
off the stack and the return address, and none of what the run may write (`VT`). -/
def ReadOnly [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (r : BitVec 64 × Nat) :
    Prop :=
  0 < r.2 ∧ NoWrap r.1 r.2 ∧ Mapped m.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ VT Sc σ c P tb m q ∧ ¬ scratchRet m (Sc + 736) q

/-- **What a turn and a worker's start read of the loaded image**, at the closure's entry `m`: the GOT slots of the thread
functions with their functions, the constants, the `tls_index`es and the vtables, all bytes that the run does not write
(`ReadOnly`), with the words and the alignments that the code needs (`PoolSlots`, `PoolImage`, `WorkerImage`). -/
structure SpawnImage [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) : Prop where
  slots : ∀ l ∈ "__errno_location" :: (poolLibcSyms ++ workerLibcSyms),
    ReadOnly Sc σ c P tb m (gotAddr l, 8) ∧ WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat
  consts : ∀ r ∈ poolConsts, ReadOnly Sc σ c P tb m (addrOf r.1, r.2)
  tables : ∀ r ∈ (addrOf spawnHooksTlsIndexLabel, 16) :: workerConsts, ReadOnly Sc σ c P tb m r
  template : BytesAt m.dmem (addrOf poolNameTemplateLabel) poolNameTemplate
  dlName : BytesAt m.dmem (addrOf minStackNameLabel) minStackName
  digits : BytesAt m.dmem (addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.194") topoDigits
  writeStr : WordAt m.dmem (addrOf topoStrWriteTable + 24#64) 8 (addrOf topoWriteStr).toNat
  current : WordAt m.dmem (addrOf currentTlsIndexLabel + 8#64) 8 0
  workerId : WordAt m.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  start : WordAt m.dmem (addrOf startVtableLabel + 24#64) 8 (addrOf startCallLabel).toNat
  handle : WordAt m.dmem (addrOf handleVtableLabel + 32#64) 8 (addrOf handleClosureLabel).toNat
  got : ∀ r ∈ workerConsts ++ (addrOf spawnHooksTlsIndexLabel, 16) :: workerLibcSyms.map (fun l ↦ (gotAddr l, 8)),
    GotApart r.1 r.2
  alConst : (addrOf ".LCPI1071_0").toNat % 16 = 0
  alError : (addrOf hrkPathError).toNat % 4 = 0
  alKey : (addrOf dtorsKeyLabel).toNat % 8 = 0

/-- **What a closure that starts threads finds at its entry `m`** besides `ClosurePre`: std's private statics usable, data
memory that does not wrap around, pairwise apart, no GOT slot's and none of the bytes `V` the run writes for itself; the
`tls_index` of `SPAWN_HOOKS` with the offset word `0`, off all the run writes; the image's slots and constants. -/
structure SpawnReady [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) : Prop where
  idle : StdUsable tb m.dmem
  std : ∀ r ∈ spawnStatics tb, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2
  apart : (spawnStatics tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  stdOff : ∀ q, InStatics (spawnStatics tb) q → ¬ V Sc σ c P m q ∧ ¬ scratchRet m (Sc + 736) q
  idxMap : Mapped m.dmem (addrOf spawnHooksTlsIndexLabel) 16
  idxNw : NoWrap (addrOf spawnHooksTlsIndexLabel) 16
  idxWord : WordAt m.dmem (addrOf spawnHooksTlsIndexLabel + 8#64) 8 0
  idxOff : ∀ q, InRange (addrOf spawnHooksTlsIndexLabel) 16 q → ¬ VT Sc σ c P tb m q
  image : SpawnImage Sc σ c P tb m

/-- **What the first turn leaves for good**: the default stack size kept in `MIN`, and the destructor of the calling thread's
`SPAWN_HOOKS` registered. So a later turn neither asks for the variable `RUST_MIN_STACK` nor registers the destructor. -/
structure Settled [Kraken.Labels] (tb : BitVec 64) (d : DataMem) : Prop where
  size : WordAt d (addrOf spawnMinLabel) 8 (spawnDefaultStack + 1)
  hook : WordAt d (spawnHooksCell tb + 8#64) 1 0

/-- **Between two turns of the loop**, with the threads `1` to `i - 1` started: from the entry `m`, `σ` to `d`, `σ1`.
`DLSYM` holds the image's `1`, or what `dlsym` gave for
`__pthread_get_minstack`: `0` or its address. -/
structure SpawnInv [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m : MachineData) (p wp : BitVec 64) (i : Nat) (σ1 : RtState) (tbs : Nat → BitVec 64)
    (d : MachineData) : Prop where
  df : d.df = false
  rsp : rspOf d = fb m + 8#64
  r13 : reg d .r13 = BitVec.ofNat 64 i
  r14 : reg d .r14 = fb m + BitVec.ofNat 64 248
  fr : Fr rt σ σ1 (VT Sc σ c P tb m) m d
  hole : HoleKept m d
  w40 : WordAt d.dmem (fb m + BitVec.ofNat 64 40) 8 T
  w136 : WordAt d.dmem (fb m + BitVec.ofNat 64 136) 8 p.toNat
  w152 : WordAt d.dmem (fb m + BitVec.ofNat 64 152) 8 P.toNat
  w160 : WordAt d.dmem (fb m + BitVec.ofNat 64 160) 8 (spawnHooksCell tb).toNat
  sv : ∀ x ∈ saves, WordAt d.dmem (fb m + BitVec.ofNat 64 x.2) 8 (m.regs.get64 x.1).toNat
  lock : WordAt d.dmem (addrOf envLockLabel) 4 0
  hooks : WordAt d.dmem (spawnHooksCell tb) 8 0 ∧ ∃ b ≤ 1, WordAt d.dmem (spawnHooksCell tb + 8#64) 1 b
  dlsym : ∃ f, WordAt d.dmem (addrOf minStackDlsymLabel) 8 f.toNat ∧ (f = 0 ∨ f = 1 ∨ f = addrOf minStackFnLabel)
  min : MinDefault d.dmem
  again : 2 ≤ i → Settled tb d.dmem
  made : PoolMade σ m σ1 d.dmem p wp T i tbs off
  tls : σ1.tls = tbs
  threads : ThreadsAt σ m σ1 d.dmem off i

/-- **One turn of the loop** (open): from its head with the threads `1` to `i - 1` started, the code starts thread `i` and
reaches the loop's test, or it stops. A proof needs the turn's own instructions, the pinned functions it calls, the worker's
start, and contracts for `pthread_create` and the other library calls of a turn, which have none.

It is a condition on the process too: `std`'s stack size for a new thread is the default one. The invariant has `MIN`, the size
that `std` keeps, unset or at the default (`MinDefault`). If the environment sets `RUST_MIN_STACK` to another size, a
first turn stores that size there, and `SpawnTurn` is false. The stop may be any stop of `AtStop`, an internal one too. -/
def SpawnTurn [Host] (rt : Runtime) (Sc : Nat) (off : Nat) (k : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m → ∀ i, 1 ≤ i → i < T → ∀ σ1 tbs st,
    st.pc = Host.addrOf (k + 126) → SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs st.data →
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 123) ∧
      ∃ σ2 tbs', SpawnInv rt Sc σ c P tb off T m p wp (i + 1) σ2 tbs' st'.data) ∨ AtStop st') st

/-- **One turn of the thread loop, its ends in `E`**: `SpawnTurn` with `E` for the stop entries. -/
def SpawnTurnOr [Host] (rt : Runtime) (Sc off k : Nat) (tb : BitVec 64) (E : MachineState → Prop) : Prop :=
  ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m → ∀ i, 1 ≤ i → i < T → ∀ σ1 tbs st,
    st.pc = Host.addrOf (k + 126) → SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs st.data →
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 123) ∧
      ∃ σ2 tbs', SpawnInv rt Sc σ c P tb off T m p wp (i + 1) σ2 tbs' st'.data) ∨ E st') st

/-- **`SpawnTurnOr` at one entry `m` of the closure**, and one pool. -/
def SpawnTurnAt [Host] (rt : Runtime) (Sc off k : Nat) (tb : BitVec 64) (E : MachineState → Prop) (σ : RtState) (c P : BitVec 64) (T : Nat)
    (m : MachineData) (p wp : BitVec 64) : Prop :=
  ∀ i, 1 ≤ i → i < T → ∀ σ1 tbs st, st.pc = Host.addrOf (k + 126) → SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs st.data →
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 123) ∧
      ∃ σ2 tbs', SpawnInv rt Sc σ c P tb off T m p wp (i + 1) σ2 tbs' st'.data) ∨ E st') st

/-- **`SpawnTurnThen` at one entry `m` of the closure**, and one pool. -/
def SpawnTurnThenAt [Host] (rt : Runtime) (Sc off k : Nat) (tb : BitVec 64) (E : MachineState → Prop) (σ : RtState) (c P : BitVec 64) (T : Nat)
    (m : MachineData) (p wp : BitVec 64) : Prop :=
  ∀ i, 1 ≤ i → i < T → ∀ σ1 tbs st, st.pc = Host.addrOf (k + 126) → SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs st.data →
    (∀ st', (st'.pc = Host.addrOf (k + 123) ∧ ∃ σ2 tbs', SpawnInv rt Sc σ c P tb off T m p wp (i + 1) σ2 tbs' st'.data) → Eventually (step1 Host.exe) E st') →
    Eventually (step1 Host.exe) E st

/-- **One turn of the thread loop with what follows it**: if each state after the turn leads to `E`, the turn does. -/
def SpawnTurnThen [Host] (rt : Runtime) (Sc off k : Nat) (tb : BitVec 64) (E : MachineState → Prop) : Prop :=
  ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m → ∀ i, 1 ≤ i → i < T → ∀ σ1 tbs st,
    st.pc = Host.addrOf (k + 126) → SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs st.data →
    (∀ st', (st'.pc = Host.addrOf (k + 123) ∧ ∃ σ2 tbs', SpawnInv rt Sc σ c P tb off T m p wp (i + 1) σ2 tbs' st'.data) → Eventually (step1 Host.exe) E st') →
    Eventually (step1 Host.exe) E st

end

public section

/-! ## The walks' facts -/

theorem wN_call : AtMallocS wN.S2 (.bin .add .W64 (.var 2) (.var 1)) sizeS cntS := by unfold AtMallocS; decide +kernel
theorem wN_mem3 : covers wN.S3.mem [(0, 0, 744), (1, 0, 8)] = true := by decide +kernel
theorem s25_mem : covers s25.S0.mem [(0, 0, 8)] = true := by decide +kernel
theorem wN_rsp3 : wN.S3.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem wN_rsp : wN.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem wM_mem : wM.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 248, 8, .lit 0⟩] := by decide +kernel
theorem wM_regs : wM.S0.reg .rsp = some (.ptr 0 0) ∧ wM.S0.reg .rdi = some (.ptr 0 248) ∧
    wM.S0.reg .rsi = some (.lit 128) ∧ wM.S0.reg .rdx = some (.lit 640) ∧ wM.S0.reg .rbx = some (.reg .rbx) ∧
    wM.S0.reg .r14 = some (.reg .r14) ∧ wM.S0.reg .r15 = some (.reg .r15) := by decide +kernel
theorem wP_mem : wP.S2.mem = [⟨1, 584, 8, .var 0⟩, ⟨0, 136, 8, .ptr 1 0⟩, ⟨1, 576, 8, .var 1⟩, ⟨1, 568, 8, .var 0⟩,
    ⟨1, 552, 8, .lit 0⟩, ⟨1, 544, 8, .lit 0⟩, ⟨1, 536, 8, .lit 0⟩, ⟨1, 512, 8, .lit 0⟩, ⟨1, 384, 8, .lit 0⟩,
    ⟨1, 256, 8, .lit 9223372036854775808⟩, ⟨1, 128, 8, .lit 0⟩, ⟨1, 0, 8, .lit 0⟩] := by decide +kernel
theorem wP_rsp : wP.S0.reg .rsp = some (.ptr 0 8) ∧ wP.S1.reg .rsp = some (.ptr 0 8) ∧
    wP.S2.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem wG_mem : wG.S0.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem wG_regs : wG.S0.reg .rsp = some (.ptr 0 0) ∧
    wG.S0.reg .rdi = some (.label spawnHooksTlsIndexLabel) := by decide +kernel
theorem wK_mem : wK.S0.mem = [⟨0, 128, 8, .reg .rbp⟩,
    ⟨0, 160, 8, .bin .add .W64 (.reg .rax) (.label spawnHooksDtpoffLabel)⟩] := by decide +kernel
theorem wK_regs : wK.S0.reg .rsp = some (.ptr 0 8) ∧ wK.S0.reg .r13 = some (.lit 1) ∧
    wK.S0.reg .r14 = some (.ptr 0 248) := by decide +kernel
theorem wJ_mem : wJ.S0.mem = [] := by decide +kernel
theorem wJ_regs : wJ.S0.reg .rsp = some (.ptr 0 8) ∧ wJ.S0.reg .r13 = some (.reg .r13) ∧
    wJ.S0.reg .r14 = some (.reg .r14) := by decide +kernel
theorem wZ_mem : wZ.S0.mem = [⟨1, 0, 8, .var 0⟩] := by decide +kernel
theorem wZ_rsp : wZ.S0.reg .rsp = some (.ptr 0 744) := by decide +kernel
theorem wZ_saves : ∀ x ∈ saves, wZ.S0.reg x.1 = some (.load 0 x.2 8) := by decide +kernel

/-! ## Values -/

theorem cnt_eval [Kraken.Labels] {env : Env} {p q : Nat} (h1 : env.vars 1 = BitVec.ofNat 64 p)
    (h2 : env.vars 2 = BitVec.ofNat 64 q) (hT : 1 ≤ p + q) (hlt : p + q < 2 ^ 64) :
    cntS.eval env = BitVec.ofNat 64 (p + q) := by
  have hd : decide ((BitVec.ofNat 64 q + BitVec.ofNat 64 p).toNat < (BitVec.ofNat 64 1).toNat) = false := by
    rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide)]
    exact decide_eq_false (by omega)
  simp only [cntS, Sym.eval, SBool.eval, add_apply, ult_apply, h1, h2]
  rw [hd, ← BitVec.ofNat_add]
  exact BitVec.add_zero _

theorem size_eval [Kraken.Labels] {env : Env} {T : Nat} (h : cntS.eval env = BitVec.ofNat 64 T) :
    sizeS.eval env = BitVec.ofNat 64 (24 * T) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (cntS.eval env) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64
    (BinOp.apply .mul .W64 (cntS.eval env) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [h, add_apply, mul_apply, mul_apply, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
    show T * 8 + T * 8 * 2 = 24 * T by omega]

/-! ## The invariant -/

section Nums

variable [Kraken.Labels] {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m d d' : MachineData}

/-- A byte of the run's own memory: none of the stack's, `c`'s, `P`'s or std's statics. -/
theorem new_off (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) {q : BitVec 64}
    (hn : σ.own q ∨ (m.dmem.get? q).isNone) :
    ¬ scratchRet m (Sc + 736) q ∧ ¬ InRange P 8 q ∧ ¬ InStatics (spawnStatics tb) q :=
  ⟨fun hq ↦ hn.elim (stack_mine h.rtp hq).2 (not_isNone_of_isSome (stack_mine h.rtp hq).1),
    fun hq ↦ hn.elim (h.pOff q hq).2 (not_isNone_of_isSome (mapped_inRange h.poolMap hq)),
    fun hq ↦ (hs.stdOff q hq).1 (.inr (.inr hn))⟩

/-- A step that changes no memory and keeps the registers the loop reads. -/
theorem SpawnInv.congr (h : SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs d) (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) (h1 : rspOf d' = fb m + 8#64) (h2 : reg d' .r13 = reg d .r13)
    (h3 : reg d' .r14 = reg d .r14) : SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs d' := by
  refine ⟨hdf.trans h.df, h1, h2.trans h.r13, h3.trans h.r14, h.fr.congr hd, fun q hq h0 ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, h.tls, ?_⟩
  · rw [hd]; exact h.hole q hq h0
  · rw [hd]; exact h.w40
  · rw [hd]; exact h.w136
  · rw [hd]; exact h.w152
  · rw [hd]; exact h.w160
  · rw [hd]; exact h.sv
  · rw [hd]; exact h.lock
  · rw [hd]; exact h.hooks
  · rw [hd]; exact h.dlsym
  · rw [hd]; exact h.min
  · rw [hd]; exact h.again
  · rw [hd]; exact h.made
  · rw [hd]; exact h.threads

theorem std_counter : (addrOf threadIdCounterLabel, 8) ∈ spawnStatics tb :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun l : Label × Nat ↦ (addrOf l.1, l.2)) (List.mem_cons_self))

theorem std_dtors : (addrOf dtorsKeyLabel, 16) ∈ spawnStatics tb :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun l : Label × Nat ↦ (addrOf l.1, l.2))
    (List.mem_cons_of_mem _ List.mem_cons_self))

/-- **The statics that a turn names are pairwise apart**: `MIN` from the others, then `DLSYM`, `ENV_LOCK` and `SPAWN_HOOKS`
from those after it, the last two being the thread ids' counter and the destructors' key. -/
theorem std_apart (h : (spawnStatics tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) :
    (Apart (addrOf spawnMinLabel) 8 (addrOf minStackDlsymLabel) 8 ∧ Apart (addrOf spawnMinLabel) 8 (addrOf envLockLabel) 12 ∧
      Apart (addrOf spawnMinLabel) 8 (spawnHooksCell tb) 16 ∧ Apart (addrOf spawnMinLabel) 8 (addrOf threadIdCounterLabel) 8 ∧
      Apart (addrOf spawnMinLabel) 8 (addrOf dtorsKeyLabel) 16) ∧
    (Apart (addrOf minStackDlsymLabel) 8 (addrOf envLockLabel) 12 ∧ Apart (addrOf minStackDlsymLabel) 8 (spawnHooksCell tb) 16 ∧
      Apart (addrOf minStackDlsymLabel) 8 (addrOf threadIdCounterLabel) 8 ∧
      Apart (addrOf minStackDlsymLabel) 8 (addrOf dtorsKeyLabel) 16) ∧
    (Apart (addrOf envLockLabel) 12 (spawnHooksCell tb) 16 ∧ Apart (addrOf envLockLabel) 12 (addrOf threadIdCounterLabel) 8 ∧
      Apart (addrOf envLockLabel) 12 (addrOf dtorsKeyLabel) 16) ∧
    Apart (spawnHooksCell tb) 16 (addrOf threadIdCounterLabel) 8 ∧ Apart (spawnHooksCell tb) 16 (addrOf dtorsKeyLabel) 16 := by
  have h' : List.Pairwise (fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2) ((addrOf spawnMinLabel, 8) ::
      (addrOf minStackDlsymLabel, 8) :: (addrOf envLockLabel, 12) :: (spawnHooksCell tb, 16) ::
      (addrOf threadIdCounterLabel, 8) :: (addrOf dtorsKeyLabel, 16) ::
      ((startStatics.drop 2).map fun l ↦ (addrOf l.1, l.2))) := h
  obtain ⟨h1, h'⟩ := List.pairwise_cons.1 h'
  obtain ⟨h2, h'⟩ := List.pairwise_cons.1 h'
  obtain ⟨h3, h'⟩ := List.pairwise_cons.1 h'
  obtain ⟨h4, -⟩ := List.pairwise_cons.1 h'
  exact ⟨⟨h1 _ (.head _), h1 _ (.tail _ (.head _)), h1 _ (.tail _ (.tail _ (.head _))),
      h1 _ (.tail _ (.tail _ (.tail _ (.head _)))), h1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩,
    ⟨h2 _ (.head _), h2 _ (.tail _ (.head _)), h2 _ (.tail _ (.tail _ (.head _))),
      h2 _ (.tail _ (.tail _ (.tail _ (.head _))))⟩,
    ⟨h3 _ (.head _), h3 _ (.tail _ (.head _)), h3 _ (.tail _ (.tail _ (.head _)))⟩, h4 _ (.head _), h4 _ (.tail _ (.head _))⟩

/-- std's statics are as at the entry while the run writes only for itself. -/
theorem std_kept (hs : SpawnReady Sc σ c P tb m) (hf : Fr rt σ σ1 (V Sc σ c P m) m d) {q : BitVec 64}
    (hq : InStatics (spawnStatics tb) q) : d.dmem.get? q = m.dmem.get? q := by
  have ho := (hs.stdOff q hq).1
  obtain ⟨r, hr, hin⟩ := hq
  exact hf.get_eq (fun h ↦ ho (.inr (.inr (.inl h)))) ho id (mapped_inRange (hs.std r hr).1 hin)

/-- A word in one of std's statics. -/
theorem std_word (hs : SpawnReady Sc σ c P tb m) (hf : Fr rt σ σ1 (V Sc σ c P m) m d)
    {r : BitVec 64 × Nat} (hr : r ∈ spawnStatics tb) {o n v : Nat} (ho : o + n ≤ r.2)
    (hw : WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt d.dmem (r.1 + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun _ ht ↦ std_kept hs hf ⟨r, hr, in_sub (hs.std r hr).2.1 ho (inRange_ofNat ht (by
    have := (hs.std r hr).2.1
    unfold NoWrap at this
    omega))⟩

end Nums

/-! ## The run -/

section Run

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ : RtState} {c P tb : BitVec 64} {off T : Nat}
  {m : MachineData} {E : MachineState → Prop}

/-- **`TOPOLOGY` still holds the count at the capacity overflow**: written were only the frame and the closure's data word. -/
theorem cap_at (hp : NativeRustcX64.Placed code k) (h : ClosurePre rt Sc σ c P T m) (hE : ClosureEnds T P E) (hT : threadCap ≤ T)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 25)) (hr : rspOf st.data = fb m + 8#64) (hk : Kept m.dmem st.data.dmem)
    (hs : SameOutside m.dmem st.data.dmem (fun q ↦ InRange (fb m) 744 q ∨ InRange c 8 q)) : Eventually (step1 Host.exe) E st := by
  have h8 := site8 h.rtp hr (kept_off hk)
  refine StopSite.stop_call_to (d' := 26) hp s25 hpc h8 fun lf hlf ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  refine ⟨_, rfl, fun st' h' hm ↦ hE.cap hT st' h' ?_⟩
  have hwf : (StopSite.siteEnv st.data (Host.addrOf (k + 26)).toBitVec).WFRo :=
    (Env.wf_of (env := StopSite.siteEnv st.data (Host.addrOf (k + 26)).toBitVec) ⟨⟨h8.2, by
      show (rspOf st.data - 8#64).toNat + 8 ≤ 2 ^ 64
      have := fb_noWrap h.rtp
      rw [hr, BitVec.add_sub_cancel]
      unfold NoWrap at this
      omega⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  have h2 := same_of_covers hm hwf (L := [(0, 0, 8)]) s25_mem
  have hag : ∀ q, InRange (addrOf topologyLabel) topoBytes q → st'.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
    have ho := h.tOff q hq
    refine (h2 q fun ⟨x, hx, hin⟩ ↦ ho.1 (fb_sr0 h.rtp ?_)).trans (hs q fun hw ↦ hw.elim (fun hw ↦ ho.1 (fb_sr0 h.rtp hw)) ho.2)
    rw [List.mem_singleton] at hx
    subst hx
    have e : InRange (rspOf st.data - 8#64 + BitVec.ofNat 64 0) 8 q := hin
    rw [BitVec.add_zero, hr, BitVec.add_sub_cancel] at e
    exact Nat.lt_of_lt_of_le e (by decide)
  have hw : ∀ {o n v : Nat}, o + n ≤ topoBytes → o < topoBytes → WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) n v →
      WordAt st'.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) n v := fun h1 h3 hw ↦ hw.of_agree fun i hi ↦
    hag _ (by rw [addr_add]; exact inRange_ofNat (by omega) (by unfold topoBytes at h1; omega))
  obtain ⟨p, q, hwp, hwq, hw0, h1⟩ := h.topo
  exact ⟨p, q, by simpa using hw (o := 0) (by decide) (by decide) (by simpa using hwp), hw (o := 8) (by decide) (by decide) hwq,
    hw (o := 16) (by decide) (by decide) hw0, h1⟩

/-- **From the entry to `malloc(24 T)`.** -/
theorem to_malloc_many (hp : NativeRustcX64.Placed code k) (hE : ClosureEnds T P E) (h : ClosurePre rt Sc σ c P T m) :
    Eventually (step1 Host.exe) (Reach E k "malloc" 35 fun d ↦ Inv rt Sc σ c P T m σ d ∧ rspOf d = fb m ∧
      reg d .rdi = BitVec.ofNat 64 (24 * T) ∧ reg d .r14 = BitVec.ofNat 64 (24 * T) ∧
      reg d .r15 = BitVec.ofNat 64 T ∧ T < 2 ^ 59) ⟨m, Host.addrOf (k + 0)⟩ := by
  obtain ⟨p, q, hwp, hwq, hw0, rfl, hT1⟩ := h.topo
  have hT2 : p + q < 2 ^ 64 := h.tLt
  let v : Nat → BitVec 64 := fun j ↦ if j = 1 then BitVec.ofNat 64 p else if j = 2 then BitVec.ofNat 64 q else P
  have hwf := entry_wf (k := k) h v
  have hc : cntS.eval (entryE k m c v) = BitVec.ofNat 64 (p + q) := cnt_eval rfl rfl hT1 hT2
  have hz := size_eval hc
  -- the code's own test of the capacity
  have hcap : (SBool.cmp .ult .W64 (.bin .add .W64 (.var 2) (.var 1)) (.lit 384307168202282326)).eval (entryE k m c v) =
      true → p + q < 384307168202282326 := fun h0 ↦ by
    have h1 : CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 p))
        (BitVec.ofNat 64 384307168202282326) = true := h0
    rw [add_apply, ← BitVec.ofNat_add, Nat.add_comm, ult_apply, toNat_ofNat_lt hT2, toNat_ofNat_lt (by decide),
      decide_eq_true_eq] at h1
    exact h1
  have hsum : (Sym.bin .add .W64 (.var 2) (.var 1)).eval (entryE k m c v) = BitVec.ofNat 64 (p + q) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 p) = _
    rw [add_apply, ← BitVec.ofNat_add, Nat.add_comm]
  refine Eventually.bind (walk_df hp wN hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl <;> trivial) rfl
    (entry_match h (v := v) rfl rfl rfl hwp hwq hw0)) fun st ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · exact (empty_at hp h.rtp hE (zero_of_test hh.2.1.1) hh.2.2
      ((hh.1.regs _ _ wN_rsp).trans (rsp8 rfl)) (kept_off (hh.1.kept_ro hwf))).mono fun _ h ↦ .inl h
  · -- the size is not `0`
    have h0 : (SBool.cmp .eq .W64 (.bin .and .W64 sizeS sizeS) (.lit 0)).eval (entryE k m c v) = true := hh.2.1.1
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (sizeS.eval (entryE k m c v)) (sizeS.eval (entryE k m c v)))
        (BitVec.ofNat 64 0) = true := h0
    have h2 := hcap hh.2.1.2.1
    rw [hz, and_apply, BitVec.and_self, eq_apply, beq_ofNat (by omega) (by decide), decide_eq_true_eq] at h1
    omega
  · have h2 := hcap hh.2.1.2.1
    obtain ⟨e1, e2, e3, e4, e5⟩ := malloc_leaf (by omega) h rfl wN_call hsum hz hc hh.1 hdf
    exact .done _ (.inr ⟨hh.2.2.1, hh.2.2.2, e1, e2, e3, e4, e5, by omega⟩)
  · -- the capacity overflows
    have h0 : (SBool.cmp .ult .W64 (.bin .add .W64 (.var 2) (.var 1)) (.lit 384307168202282326)).eval (entryE k m c v) = false :=
      hh.2.1.1
    have hT : threadCap ≤ p + q := by
      have h1 : CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 p))
          (BitVec.ofNat 64 384307168202282326) = false := h0
      rw [add_apply, ← BitVec.ofNat_add, Nat.add_comm, ult_apply, toNat_ofNat_lt hT2, toNat_ofNat_lt (by decide),
        decide_eq_false_iff_not] at h1
      exact Nat.le_of_not_lt h1
    refine (cap_at hp h hE hT hh.2.2 ((hh.1.regs _ _ wN_rsp3).trans (rsp8 rfl)) (hh.1.kept_ro hwf) fun q hq ↦
      same_of_covers hh.1 hwf wN_mem3 q fun ⟨x, hx, hin⟩ ↦ hq ?_).mono fun _ h ↦ .inl h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have e : InRange (fb m + BitVec.ofNat 64 0) 744 q := hin
      rw [BitVec.add_zero] at e
      exact .inl e
    · have e : InRange (c + BitVec.ofNat 64 0) 8 q := hin
      rw [BitVec.add_zero] at e
      exact .inr e

/-- **From `malloc`'s return with the array's block to `posix_memalign`'s call**, every worker written. -/
theorem to_posix_many (hp : NativeRustcX64.Placed code k) (hA : ∀ st, AllocStop st → E st) (h : RtPre rt (Sc + 736) σ m) (hT2 : 2 ≤ T)
    (hT : T < 2 ^ 59) {σ1 : RtState} {w : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 35))
    (hr : rspOf st.data = fb m + 8#64) (hi : Inv rt Sc σ c P T m σ1 st.data) (hb : Blk σ m σ1 st.data w (24 * T))
    (hax : reg st.data .rax = w) (h15 : reg st.data .r15 = BitVec.ofNat 64 T) :
    Eventually (step1 Host.exe) (Reach E k "posix_memalign" 94 fun d ↦ Inv rt Sc σ c P T m σ1 d ∧ rspOf d = fb m ∧
      reg d .rdi = fb m + BitVec.ofNat 64 248 ∧ reg d .rsi = 128#64 ∧ reg d .rdx = 640#64 ∧ reg d .rbx = w ∧
      reg d .r14 = BitVec.ofNat 64 T ∧ reg d .r15 = BitVec.ofNat 64 T ∧ Blk σ m σ1 d w (24 * T) ∧
      ∀ j < T, RowNew d.dmem w j) st := by
  have hsym : "posix_memalign" ∈ runtimeSyms := by decide
  have hstk : ∀ q, InRange (fb m) 744 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦
    stack_mine h (fb_sr0 h hq)
  have hw8 : NoWrap w 8 := by have := hb.2.1; unfold NoWrap at this ⊢; omega
  have hfa : Apart (fb m) 744 w 8 := apart_of_inRange (by decide) (by decide) (fb_noWrap h) hw8 fun q hq hq' ↦
    hb.off (hstk q hq).1 (hstk q hq).2 (Nat.lt_of_lt_of_le hq' (show 8 ≤ 24 * T by omega))
  refine Eventually.bind (array_run hp hT2 hT hb.1 hb.2.1 (fb_mapped h hi.fr.off) (fb_noWrap h) hfa hpc hr hi.df hi.w40
    hax h15) fun st1 hst1 ↦ ?_
  rcases hst1 with ⟨hpc1, hf⟩ | ⟨hpc1, hr1, hk1⟩
  rotate_left
  · exact (raw_at hp h hpc1 (hr1.trans hr) fun q ho hq ↦ hk1 q (hi.fr.off q ho hq)).mono fun _ h ↦ .inl (hA _ h)
  have hi1 : Inv rt Sc σ c P T m σ1 st1.data := hi.step h hf.kept hf.same (fun q hq ↦ .inr ⟨hb.new hq, by
    obtain ⟨i, hi', rfl⟩ := exists_of_inRange hq
    exact (hb.2.2 i hi').2⟩) hf.hole hf.df
  have hgs := hi1.fr.2.2.2.2.2.1.1 _ hsym
  let env : Env := { Env.ofMachine st1.data [(fb m, 744), (gotAddr "posix_memalign", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 94)).toBitVec with roRegions := [1] }
  have hwf : env.WFRo := by
    refine wfro_split (W := [(fb m, 744)]) (R := [(gotAddr "posix_memalign", 8)]) rfl (fun r hr hl ↦ ?_) ?_
      (List.pairwise_singleton _ _) ?_
    · have hr' : r ∉ ([1] : List Nat) := hr
      have hl' : r < 2 := hl
      simp only [List.mem_singleton] at hr'
      show r < 1
      omega
    · intro x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨fb_noWrap h, fb_mapped h hi1.fr.off⟩
      · exact ⟨hgs.2.1, hgs.1.1⟩
    · intro x hx y hy
      simp only [List.mem_singleton] at hx hy
      subst hx; subst hy
      show Apart (fb m) 744 (gotAddr "posix_memalign") 8
      exact apart_of_inRange (by decide) (by decide) (fb_noWrap h) hgs.2.1 fun q hq hq' ↦
        (got_mine h hsym hq').2.2 (fb_sr0 h hq)
  have hm : Match env alignS st1.data := by
    have hbm : Match env (initRo [1] [744, 8] [(.rsp, .ptr 0 8)] [(gotLabel "posix_memalign", 1)]) st1.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      exact (hf.rsp.trans hr).trans (rsp8 rfl).symm
    exact hbm.withKnownBytes (known_word (x := (Kraken.label! "posix_memalign").toBitVec.toNat) (wz hgs.1) (by decide)
      (ofNat_toNat64 _).symm)
  refine Eventually.bind (walk_df hp wM hwf (by
    intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf; rfl) hpc1 hm) fun st2 ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  have hm' : Match env wM.S0 st2.data := hh.1
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hrbx, hr14, hr15⟩ := wM_regs
  have hso := same_of_covers hm' hwf (L := [(0, 0, 8), (0, 248, 8)]) (by rw [wM_mem]; decide)
  have hso' : SameOutside st1.data.dmem st2.data.dmem
      (fun q ↦ ∃ o ∈ slots, InRange (fb m + BitVec.ofNat 64 o) 8 q) := fun q hq ↦ hso q fun ⟨x, hx, hin⟩ ↦ hq (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by decide, hin⟩
    · exact ⟨248, by decide, hin⟩)
  have hi2 : Inv rt Sc σ c P T m σ1 st2.data := hi1.step h (hm'.kept_ro hwf) hso' (fun q hq ↦ .inl hq)
    (hole_walk hm' hwf rfl) (hdf.trans hi1.df)
  have hag : ∀ q, InRange w (24 * T) q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦
    hso' q fun ⟨o, ho, hin⟩ ↦ by
      have hb1 := (slots_off o ho).1
      have hs := stack_mine h (fb_sr h (by omega) (by omega) hin)
      exact hb.off hs.1 hs.2 hq
  refine .done _ (.inr ⟨hh.2.2.1, hh.2.2.2, hi2, (hm'.regs _ _ hrsp).trans (ptr0_eval env 0), hm'.regs _ _ hrdi,
    hm'.regs _ _ hrsi, hm'.regs _ _ hrdx, (hm'.regs _ _ hrbx).trans hf.rbx, (hm'.regs _ _ hr14).trans hf.r14,
    (hm'.regs _ _ hr15).trans hf.r15, ⟨fun i hi' ↦ hm'.kept_ro hwf _ (hf.kept _ (hb.1 i hi')), hb.2⟩, fun j hj ↦
      (hf.rows j hj).agree fun t ht ↦ hag _ ?_⟩)
  exact inRange_ofNat (by omega) (by omega)

/-- **From `posix_memalign`'s return with a block to the `SPAWN_HOOKS` access** (directive `114`): the pool made, no
thread started. -/
theorem to_tls (hp : NativeRustcX64.Placed code k) (hA : ∀ st, AllocStop st → E st) (h : ClosurePre rt Sc σ c P T m) (hT2 : 2 ≤ T)
    (hT : T < 2 ^ 59) {σ2 : RtState} {w p : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 94))
    (hr : rspOf st.data = fb m + 8#64) (hi : Inv rt Sc σ c P T m σ2 st.data) (hbw : Blk σ m σ2 st.data w (24 * T))
    (hbp : Blk σ m σ2 st.data p 640) (hoff : ∀ q, InRange p 640 q → ¬ InRange w (24 * T) q)
    (hlive : σ2.live = (p, 640) :: (w, 24 * T) :: σ.live)
    (hout : WordAt st.data.dmem (fb m + BitVec.ofNat 64 248) 8 p.toNat) (hbx : reg st.data .rbx = w)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 T) (h15 : reg st.data .r15 = BitVec.ofNat 64 T)
    (hrow : ∀ j < T, RowNew st.data.dmem w j) (hal : p.toNat % 128 = 0) (tbs : Nat → BitVec 64) (off : Nat) :
    Eventually (step1 Host.exe) (fun st' ↦ E st' ∨ (st'.pc = Host.addrOf (k + 114) ∧
      rspOf st'.data = fb m + 8#64 ∧ Inv rt Sc σ c P T m σ2 st'.data ∧
      WordAt st'.data.dmem (fb m + BitVec.ofNat 64 136) 8 p.toNat ∧
      PoolMade σ m σ2 st'.data.dmem p w T 1 tbs off)) st := by
  have hstk : ∀ q, InRange (fb m) 744 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦
    stack_mine h.rtp (fb_sr0 h.rtp hq)
  let env : Env := Env.ofMachine st.data [(fb m, 744), (p, 640)] (fun j ↦ if j = 0 then BitVec.ofNat 64 T else w) 0
  have hwf : env.WFRo := by
    refine (Env.wf_of (env := env) ⟨⟨fb_mapped h.rtp hi.fr.off, fb_noWrap h.rtp⟩, ⟨hbp.1, hbp.2.1⟩, trivial⟩
      (List.pairwise_pair.mpr ?_)).toWFRo
    show Apart (fb m) 744 p 640
    exact apart_of_inRange (by decide) (by decide) (fb_noWrap h.rtp) hbp.2.1 fun q hq hq' ↦
      hbp.off (hstk q hq).1 (hstk q hq).2 hq'
  have hm : Match env poolManyS st.data := by
    have hb : Match env (init [744, 640] [(.rsp, .ptr 0 8), (.r14, .var 0), (.r15, .var 0), (.rbx, .var 1)])
        st.data := by
      refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, h14, h15, hbx, trivial⟩ trivial trivial trivial
      exact hr.trans (rsp8 rfl).symm
    refine (hb.withKnownBytes ?_).withKnownBytes ?_
    · exact known_word (x := T) hi.w40 (by decide) rfl
    · exact known_word (x := p.toNat) hout (by decide) ((ptr0_eval env 1).trans (ofNat_toNat64 p).symm)
  have hstop : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 670) → rspOf st'.data = fb m + 8#64 →
      Kept st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) E st' := fun st' e1 e2 e3 ↦
    (alloc_at (j' := 674) hp h.rtp s670 rfl e1 e2 fun q ho hq ↦ e3 q (hi.fr.off q ho hq)).mono fun _ ↦ hA _
  have htest : (SBool.cmp .ult .W64 (.var 0) (.lit 2)).eval env = false := by
    show CmpOp.apply .ult .W64 (BitVec.ofNat 64 T) (BitVec.ofNat 64 2) = false
    rw [ult_apply, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide)]
    exact decide_eq_false (by omega)
  refine Eventually.bind (walk_df hp wP hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl <;> trivial) hpc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · exact (hstop st' hh.2.2 ((hh.1.regs _ _ wP_rsp.1).trans (rsp8 rfl)) (hh.1.kept_ro hwf)).mono fun _ h ↦ .inl h
  · exact (hstop st' hh.2.2 ((hh.1.regs _ _ wP_rsp.2.1).trans (rsp8 rfl)) (hh.1.kept_ro hwf)).mono fun _ h ↦ .inl h
  · exact absurd (htest.symm.trans hh.2.1.1) (by decide)
  have hm' : Match env wP.S2 st'.data := hh.1
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hwf
  have hso := same_of_covers hm' hwf (L := [(0, 136, 8), (1, 0, 640)]) (by rw [wP_mem]; decide)
  have hso' : SameOutside st.data.dmem st'.data.dmem (fun q ↦ InRange (fb m + BitVec.ofNat 64 136) 8 q ∨
      InRange p 640 q) := by
    refine fun q hq ↦ hso q fun ⟨x, hx, hin⟩ ↦ hq ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl hin
    · have hin' : InRange (p + BitVec.ofNat 64 0) 640 q := hin
      rw [BitVec.add_zero] at hin'
      exact .inr hin'
  have hown : ∀ {b : BitVec 64} {n : Nat}, Blk σ m σ2 st.data b n → ∀ q, InRange b n q → NewAt σ m σ2 st'.data.dmem q :=
    fun {b n} hb q hq ↦ by
      obtain ⟨t, ht, rfl⟩ := exists_of_inRange hq
      exact ⟨(hb.2.2 t ht).1, (hb.2.2 t ht).2, hk' _ (hb.1 t ht)⟩
  have hi' : Inv rt Sc σ c P T m σ2 st'.data := hi.step h.rtp hk' hso' (fun q hq ↦ hq.elim
    (fun hq ↦ .inl ⟨136, by decide, hq⟩) fun hq ↦ .inr ⟨(hown hbp q hq).1, (hown hbp q hq).2.1⟩)
    (hole_walk hm' hwf rfl) (hdf.trans hi.df)
  have hb0 : env.regions[0]? = some (fb m, 744) := rfl
  have hb1 : env.regions[1]? = some (p, 640) := rfl
  have hrow' : ∀ j < T, RowNew st'.data.dmem w j := fun j hj ↦ (hrow j hj).agree fun t ht ↦ hso' _ fun hq ↦ by
    have hin : InRange w (24 * T) (w + BitVec.ofNat 64 (24 * j + t)) := inRange_ofNat (by omega) (by omega)
    rcases hq with hq | hq
    · have hs := stack_mine h.rtp (fb_sr h.rtp (by decide) (by decide) hq)
      exact hbw.off hs.1 hs.2 hin
    · exact hoff _ hq hin
  refine .done _ (.inr ⟨hh.2.2, (hm'.regs _ _ wP_rsp.2.2).trans (rsp8 rfl), hi', ?_, ⟨by omega, hown hbp, hown hbw, hbp.2.1,
    hbw.2.1, ?_, ?_, ?_, ?_, ?_, hal, ?_, fun j hj ↦ .inl (hrow' j hj).1, fun j hj _ ↦ (hrow' j hj).2, fun j h0 h1 ↦ by omega,
    ?_, ?_, fun b hb ↦ ?_, fun j h0 h1 ↦ by omega⟩⟩)
  · exact wordAt_leaf hm' (v := .ptr 1 0) hb0 (by decide) (by decide) p.isLt
      ((ptr0_eval env 1).trans (ofNat_toNat64 p).symm) (by rw [wP_mem]; decide)
  · exact wordAt_leaf hm' (v := .lit 0) hb1 (by decide) (by decide) (by decide) rfl (by rw [wP_mem]; decide)
  · exact wordAt_leaf hm' (v := .lit 0) hb1 (by decide) (by decide) (by decide) rfl (by rw [wP_mem]; decide)
  · exact wordAt_leaf hm' (v := .lit 0) hb1 (by decide) (by decide) (by decide) rfl (by rw [wP_mem]; decide)
  · exact wordAt_leaf hm' (v := .var 1) hb1 (by decide) (by decide) w.isLt (ofNat_toNat64 w).symm
      (by rw [wP_mem]; decide)
  · exact wordAt_leaf hm' (v := .var 0) hb1 (by decide) (by decide) (show T < 256 ^ 8 by omega) rfl
      (by rw [wP_mem]; decide)
  · exact wordAt_leaf hm' (v := .lit 9223372036854775808) hb1 (by decide) (by decide) (by decide) rfl
      (by rw [wP_mem]; decide)
  · rw [hlive]; exact List.mem_cons_self
  · rw [hlive]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [hlive]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)

/-- **The `SPAWN_HOOKS` access**: from directive `114` to the loop's head (`126`), no thread started. -/
theorem to_loop (hp : NativeRustcX64.Placed code k) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") {σ2 : RtState} {w p : BitVec 64}
    {tbs : Nat → BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 114))
    (hr : rspOf st.data = fb m + 8#64) (hi : Inv rt Sc σ c P T m σ2 st.data)
    (h136 : WordAt st.data.dmem (fb m + BitVec.ofNat 64 136) 8 p.toNat)
    (hmade : PoolMade σ m σ2 st.data.dmem p w T 1 tbs off) (hnb : NewFromRt σ σ2 m) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 126) ∧
      ∃ σ3, SpawnInv rt Sc σ c P tb off T m p w 1 σ3 σ3.tls st'.data) st := by
  have h1 := h.rtp.1.1
  let env : Env := Env.ofMachine st.data [(fb m, 744)] (fun _ ↦ 0) (Host.addrOf (k + 116)).toBitVec
  have hwf : env.WFRo := frame_wf h.rtp hi.fr.off _
  have hm : Match env frameS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    exact hr.trans (rsp8 rfl).symm
  -- a byte the run got is off the frame's slots
  have hnew : ∀ {q : BitVec 64}, (σ.own q ∨ (m.dmem.get? q).isNone) →
      ¬ ∃ o ∈ slots, InRange (fb m + BitVec.ofNat 64 o) 8 q := fun hn ⟨o, ho, hin⟩ ↦
    (new_off h hs hn).1 (fb_sr h.rtp (by have := (slots_off o ho).1; omega) (by have := (slots_off o ho).1; omega) hin)
  refine Eventually.bind (walk_df hp wG hwf (by
    intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf; rfl) hpc hm) fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  have hm1 : Match env wG.S0 st1.data := hh.1
  have hso1 : SameOutside st.data.dmem st1.data.dmem
      (fun q ↦ InRange (fb m + BitVec.ofNat 64 0) 8 q) := fun q hq ↦
    same_of_covers hm1 hwf (L := [(0, 0, 8)]) (by rw [wG_mem]; decide) q fun ⟨x, hx, hin⟩ ↦ hq (by
      rw [List.mem_singleton] at hx; subst hx; exact hin)
  have hi1 : Inv rt Sc σ c P T m σ2 st1.data := hi.step h.rtp (hm1.kept_ro hwf) hso1
    (fun q hq ↦ .inl ⟨0, by decide, hq⟩) (hole_walk hm1 hwf rfl) (hdf1.trans hi.df)
  have hr1 : rspOf st1.data = fb m := (hm1.regs _ _ wG_regs.1).trans (ptr0_eval env 0)
  have hdi1 : reg st1.data .rdi = addrOf spawnHooksTlsIndexLabel := hm1.regs _ _ wG_regs.2
  -- the `tls_index` is as at the entry
  have hidx : ∀ q, InRange (addrOf spawnHooksTlsIndexLabel) 16 q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
    have ho := hs.idxOff q hq
    exact hi1.fr.get_eq (fun h ↦ ho (.inl (.inr (.inr (.inl h))))) (fun h ↦ ho (.inl h)) id
      (mapped_inRange hs.idxMap hq)
  have hw8 : wordOf st1.data.dmem (addrOf spawnHooksTlsIndexLabel + 8#64) 8 = 0 :=
    (hs.idxWord.of_agree fun t ht ↦ hidx _ (in_sub (o := 8) (n := 8) hs.idxNw (by decide)
      (inRange_ofNat ht (by omega)))).2
  refine Eventually.bind (Spec.apply (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ2) hh.2.2.1
    ⟨rtPre_below h.rtp hi1.fr hr1 (Nat.le_refl _), by
      rw [hdi1]
      exact fun t ht ↦ hi1.fr.off _ (fun h ↦ hs.idxOff _ (inRange_ofNat ht (by omega)) (.inl (.inr (.inr (.inl h)))))
        (hs.idxMap t ht),
      by rw [hdi1]; exact hs.idxNw, (by call_rule hi1.df)⟩) fun st2 ⟨hpc2, hr2, ⟨σ3, hpost, hlive, hax, hh2⟩, hdf2⟩ ↦ ?_
  have hret : retOf st1.data = Host.addrOf (k + 116) := hh.2.2.2
  rw [hret] at hpc2
  rw [hr1] at hr2
  rw [hdi1, hw8, BitVec.add_zero] at hax
  have hng : NoGift σ2 σ3 st1.data := fun q hq ↦ (hpost.2.2.2.2.1 q hq).imp_right fun h ↦ h.elim id False.elim
  have hi2 : Inv rt Sc σ c P T m σ3 st2.data := hi1.call h.rtp hr1 hpost hng (fun _ h ↦ h.elim) hh2 hdf2
  let env2 : Env := Env.ofMachine st2.data [(fb m, 744)] (fun _ ↦ 0) 0
  have hwf2 : env2.WFRo := frame_wf h.rtp hi2.fr.off _
  have hm2 : Match env2 frameS st2.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    exact hr2.trans (rsp8 rfl).symm
  refine Eventually.bind (walk_df hp wK hwf2 (by
    intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf; trivial) hpc2 hm2) fun st3 ⟨lf, hlf, hh3, hdf3⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  have hm3 : Match env2 wK.S0 st3.data := hh3.1
  have hso3 : SameOutside st2.data.dmem st3.data.dmem (fun q ↦ InRange (fb m + BitVec.ofNat 64 128) 8 q ∨
      InRange (fb m + BitVec.ofNat 64 160) 8 q) := fun q hq ↦
    same_of_covers hm3 hwf2 (L := [(0, 128, 8), (0, 160, 8)]) (by rw [wK_mem]; decide) q fun ⟨x, hx, hin⟩ ↦ hq (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .inl hin
      · exact .inr hin)
  have hi3 : Inv rt Sc σ c P T m σ3 st3.data := hi2.step h.rtp (hm3.kept_ro hwf2) hso3 (fun q hq ↦ .inl (hq.elim
    (fun hq ↦ ⟨128, by decide, hq⟩) fun hq ↦ ⟨160, by decide, hq⟩)) (hole_walk hm3 hwf2 rfl) (hdf3.trans hi2.df)
  -- the `Pool`'s address in the frame
  have hoffs : ∀ {o : Nat}, (o + 8 ≤ 136 ∨ 144 ≤ o) → o + 8 ≤ 744 → ∀ t < 8,
      ¬ InRange (fb m + BitVec.ofNat 64 o) 8 (fb m + BitVec.ofNat 64 136 + BitVec.ofNat 64 t) :=
    fun {o} ho ho' t ht hq ↦ by
      have e1 := (fb_in h.rtp (o := 136) (n := 8) (by decide) (by decide)).1 (inRange_ofNat ht (by omega))
      have e2 := (fb_in h.rtp ho' (by omega)).1 hq
      omega
  have w1 : WordAt st1.data.dmem (fb m + BitVec.ofNat 64 136) 8 p.toNat := h136.of_agree fun t ht ↦
    hso1 _ (hoffs (o := 0) (by decide) (by decide) t ht)
  have w2 : WordAt st2.data.dmem (fb m + BitVec.ofNat 64 136) 8 p.toNat :=
    word_call h.rtp hi1.fr hr1 hpost (by decide) (fun _ _ h ↦ h) w1
  have w3 : WordAt st3.data.dmem (fb m + BitVec.ofNat 64 136) 8 p.toNat := w2.of_agree fun t ht ↦ hso3 _ fun hq ↦
    hq.elim (hoffs (o := 128) (by decide) (by decide) t ht) (hoffs (o := 160) (by decide) (by decide) t ht)
  -- the pool across the three steps
  have hmade3 : PoolMade σ m σ3 st3.data.dmem p w T 1 σ3.tls off := (hmade.first σ3.tls).move (fun q hq ↦ by
    have e1 : st1.data.dmem.get? q = st.data.dmem.get? q := hso1 q fun hin ↦ hnew hq.1 ⟨0, by decide, hin⟩
    have e2 := new_call h.rtp hr1 hpost hng (fun _ h ↦ h.elim) hq.1 hq.2.1 (by rw [e1]; exact hq.2.2)
    have e3 : st3.data.dmem.get? q = st2.data.dmem.get? q := hso3 q fun hin ↦ hnew hq.1 (hin.elim
      (fun h ↦ ⟨128, by decide, h⟩) fun h ↦ ⟨160, by decide, h⟩)
    exact ⟨e3.trans (e2.1.trans e1), e2.2⟩) (fun b hb ↦ by rw [hlive]; exact hb) hpost.threads.2
    fun _ h0 h1 ↦ absurd h1 (by omega)
  have hcell : (Sym.bin .add .W64 (.reg .rax) (.label spawnHooksDtpoffLabel)).eval env2 = spawnHooksCell tb := by
    show BinOp.apply .add .W64 (reg st2.data .rax) (Kraken.label! spawnHooksDtpoffLabel).toBitVec = _
    rw [add_apply, hax]; rfl
  obtain ⟨f, hf, hdl⟩ := dlsym_word hs.idle
  obtain ⟨hlk, -, hk0, ⟨b, hb, hk8⟩, hmn⟩ := hs.idle
  have hmin : ∀ {v : Nat}, WordAt m.dmem (addrOf spawnMinLabel) 8 v → WordAt st3.data.dmem (addrOf spawnMinLabel) 8 v :=
    fun hw ↦ by
      have := std_word hs hi3.fr (r := (addrOf spawnMinLabel, 8)) (by simp [spawnStatics]) (o := 0) (n := 8)
        (show 0 + 8 ≤ 8 by decide) (wz hw)
      rwa [BitVec.add_zero] at this
  refine .done _ ⟨hh3.2.2, σ3, hi3.df, (hm3.regs _ _ wK_regs.1).trans (rsp8 rfl), hm3.regs _ _ wK_regs.2.1,
    hm3.regs _ _ wK_regs.2.2, hi3.fr.mono (fun _ h ↦ .inl h) fun _ h ↦ h, hi3.hole, hi3.w40, w3, hi3.w152, ?_, hi3.sv, ?_,
    ⟨?_, b, hb, ?_⟩, ⟨f, ?_, hf⟩, hmn.imp hmin hmin, fun h ↦ absurd h (by decide),
    hmade3, rfl, .none h.noThread hi3.threads.1 (by unfold NewFromRt; rw [hlive]; exact hnb)⟩
  · exact wordAt_leaf hm3 (v := .bin .add .W64 (.reg .rax) (.label spawnHooksDtpoffLabel))
      (show env2.regions[0]? = some (fb m, 744) from rfl) (by decide) (by decide) (BitVec.isLt _)
      (hcell.trans (ofNat_toNat64 _).symm) (by rw [wK_mem]; decide)
  · have := std_word hs hi3.fr (r := (addrOf envLockLabel, 12)) (by simp [spawnStatics]) (o := 0) (n := 4)
      (show 0 + 4 ≤ 12 by decide) (wz hlk)
    rwa [BitVec.add_zero] at this
  · have := std_word hs hi3.fr (r := (spawnHooksCell tb, 16)) (by simp [spawnStatics]) (o := 0) (n := 8)
      (show 0 + 8 ≤ 16 by decide) (wz hk0)
    rwa [BitVec.add_zero] at this
  · exact std_word hs hi3.fr (r := (spawnHooksCell tb, 16)) (by simp [spawnStatics]) (o := 8) (n := 1)
      (show 8 + 1 ≤ 16 by decide) hk8
  · have := std_word hs hi3.fr (r := (addrOf minStackDlsymLabel, 8)) (by simp [spawnStatics]) (o := 0) (n := 8)
      (show 0 + 8 ≤ 8 by decide) (wz hdl)
    rwa [BitVec.add_zero] at this

/-- **The loop's test**: at `123` with threads `1` to `i - 1` started, to the end if that is all, else to the head. -/
theorem loop_test (hp : NativeRustcX64.Placed code k) (h : RtPre rt (Sc + 736) σ m) (hT : T < 2 ^ 59) {i : Nat}
    (hiT : i ≤ T) {σ1 : RtState} {p w : BitVec 64} {tbs : Nat → BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 123)) (hi : SpawnInv rt Sc σ c P tb off T m p w i σ1 tbs st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ SpawnInv rt Sc σ c P tb off T m p w i σ1 tbs st'.data ∧
      ((i = T ∧ st'.pc = Host.addrOf (k + 616)) ∨ (i < T ∧ st'.pc = Host.addrOf (k + 126)))) st := by
  let env : Env := Env.ofMachine st.data [(fb m, 744)] (fun _ ↦ 0) 0
  have hwf : env.WFRo := frame_wf h hi.fr.off _
  have hm : Match env frameS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    exact hi.rsp.trans (rsp8 rfl).symm
  have htest : (SBool.cmp .eq .W64 (.reg .r13) (.load 0 40 8)).eval env = decide (i = T) := by
    show CmpOp.apply .eq .W64 (reg st.data .r13) (env.load 0 40 8) = _
    rw [load_word (env := env) (r := 0) hi.w40, hi.r13, eq_apply, beq_ofNat (by omega) (by omega)]
  refine Eventually.bind (walk_df hp wJ hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) hpc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  have hc : ∀ {S : SState}, Match env S st'.data → S.mem = [] → S.reg .rsp = some (.ptr 0 8) →
      S.reg .r13 = some (.reg .r13) → S.reg .r14 = some (.reg .r14) →
      SpawnInv rt Sc σ c P tb off T m p w i σ1 tbs st'.data := fun hm' e1 e2 e3 e4 ↦
    hi.congr (hm'.dmem_eq_ro hwf e1) hdf ((hm'.regs _ _ e2).trans (rsp8 rfl)) (hm'.regs _ _ e3) (hm'.regs _ _ e4)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have ht := htest.symm.trans hh.2.1.1
    exact .done _ ⟨hc hh.1 wJ_mem wJ_regs.1 wJ_regs.2.1 wJ_regs.2.2, .inl ⟨of_decide_eq_true ht, hh.2.2⟩⟩
  · have ht := htest.symm.trans hh.2.1.1
    exact .done _ ⟨hc hh.1 wJ_mem wJ_regs.1 wJ_regs.2.1 wJ_regs.2.2,
      .inr ⟨Nat.lt_of_le_of_ne hiT (of_decide_eq_false ht), hh.2.2⟩⟩

/-- **The loop** from its head with `f + 1` threads left to start. -/
theorem spawn_loop (hp : NativeRustcX64.Placed code k) (h : ClosurePre rt Sc σ c P T m) (hT : T < 2 ^ 59)
    {p w : BitVec 64} (hturn : SpawnTurnAt rt Sc off k tb E σ c P T m p w) :
    ∀ (f i : Nat), 1 ≤ i → i + f + 1 = T → ∀ σ1 tbs (st : MachineState), st.pc = Host.addrOf (k + 126) →
      SpawnInv rt Sc σ c P tb off T m p w i σ1 tbs st.data →
      Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 616) ∧
        ∃ σ2 tbs', SpawnInv rt Sc σ c P tb off T m p w T σ2 tbs' st'.data) ∨ E st') st := by
  intro f
  induction f with
  | zero =>
    intro i h1 hf σ1 tbs st hpc hi
    refine Eventually.bind (hturn i h1 (by omega) σ1 tbs st hpc hi) fun st1 hst1 ↦ ?_
    rcases hst1 with ⟨hpc1, σ2, tbs2, hi1⟩ | hs'
    · refine (loop_test hp h.rtp hT (by omega) hpc1 hi1).mono fun st2 ⟨hi2, h2⟩ ↦ ?_
      rcases h2 with ⟨e, hpc2⟩ | ⟨hlt, -⟩
      · rw [e] at hi2; exact .inl ⟨hpc2, σ2, tbs2, hi2⟩
      · omega
    · exact .done _ (.inr hs')
  | succ f ih =>
    intro i h1 hf σ1 tbs st hpc hi
    refine Eventually.bind (hturn i h1 (by omega) σ1 tbs st hpc hi) fun st1 hst1 ↦ ?_
    rcases hst1 with ⟨hpc1, σ2, tbs2, hi1⟩ | hs'
    · refine Eventually.bind (loop_test hp h.rtp hT (by omega) hpc1 hi1) fun st2 ⟨hi2, h2⟩ ↦ ?_
      rcases h2 with ⟨e, -⟩ | ⟨-, hpc2⟩
      · omega
      · exact ih (i + 1) (by omega) (by omega) σ2 tbs2 st2 hpc2 hi2
    · exact .done _ (.inr hs')

/-- **The loop with what follows it**, from its head with `f + 1` threads left to start. -/
theorem spawn_loop_then (hp : NativeRustcX64.Placed code k) (h : ClosurePre rt Sc σ c P T m) (hT : T < 2 ^ 59)
    (hs : SpawnReady Sc σ c P tb m) (hturn : SpawnTurnThen rt Sc off k tb E) {p w : BitVec 64}
    (hX : ∀ st', (st'.pc = Host.addrOf (k + 616) ∧ ∃ σ2 tbs', SpawnInv rt Sc σ c P tb off T m p w T σ2 tbs' st'.data) → Eventually (step1 Host.exe) E st') :
    ∀ (f i : Nat), 1 ≤ i → i + f + 1 = T → ∀ σ1 tbs (st : MachineState), st.pc = Host.addrOf (k + 126) →
      SpawnInv rt Sc σ c P tb off T m p w i σ1 tbs st.data → Eventually (step1 Host.exe) E st := by
  intro f
  induction f with
  | zero =>
    intro i h1 hf σ1 tbs st hpc hi
    refine hturn σ c P T m p w h hs i h1 (by omega) σ1 tbs st hpc hi fun st1 ⟨hpc1, σ2, tbs2, hi1⟩ ↦ ?_
    refine Eventually.bind (loop_test hp h.rtp hT (by omega) hpc1 hi1) fun st2 ⟨hi2, h2⟩ ↦ ?_
    rcases h2 with ⟨e, hpc2⟩ | ⟨hlt, -⟩
    · rw [e] at hi2; exact hX _ ⟨hpc2, σ2, tbs2, hi2⟩
    · omega
  | succ f ih =>
    intro i h1 hf σ1 tbs st hpc hi
    refine hturn σ c P T m p w h hs i h1 (by omega) σ1 tbs st hpc hi fun st1 ⟨hpc1, σ2, tbs2, hi1⟩ ↦ ?_
    refine Eventually.bind (loop_test hp h.rtp hT (by omega) hpc1 hi1) fun st2 ⟨hi2, h2⟩ ↦ ?_
    rcases h2 with ⟨e, -⟩ | ⟨-, hpc2⟩
    · omega
    · exact ih (i + 1) (by omega) (by omega) σ2 tbs2 st2 hpc2 hi2

/-- Between two turns std's private statics hold values that the setups count on. -/
theorem SpawnInv.usable {i : Nat} {σ1 : RtState} {p w : BitVec 64} {tbs : Nat → BitVec 64} {d : MachineData}
    (h : SpawnInv rt Sc σ c P tb off T m p w i σ1 tbs d) : StdUsable tb d.dmem := by
  obtain ⟨f, hw, hf⟩ := h.dlsym
  refine ⟨h.lock, ?_, h.hooks.1, h.hooks.2, h.min⟩
  rcases hf with rfl | rfl | rfl
  · exact .inr (.inl hw)
  · exact .inl hw
  · exact .inr (.inr hw)

/-- **The closure's end**: the `Pool`'s address stored in `POOL`, the registers restored, `ret`. -/
theorem finish_many (hp : NativeRustcX64.Placed code k) (hT2 : 2 ≤ T) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) {σ1 : RtState} {p w : BitVec 64} {tbs : Nat → BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 616)) (hi : SpawnInv rt Sc σ c P tb off T m p w T σ1 tbs st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ClosurePostT rt Sc σ c P tb off T m st'.data) st := by
  have h1 := h.rtp.1.1
  have h2 := h.rtp.1.2.1
  have hPm : ∀ q, InRange P 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦
    ⟨mapped_inRange h.poolMap hq, (h.pOff q hq).2⟩
  let env : Env := Env.ofMachine st.data [(fb m, 744), (P, 8)] (fun _ ↦ p) 0
  have hwf : env.WFRo := by
    refine (Env.wf_of (env := env) ⟨⟨fb_mapped h.rtp hi.fr.off, fb_noWrap h.rtp⟩,
      ⟨fun t ht ↦ hi.fr.off _ (hPm _ (inRange_ofNat ht (by omega))).2 (h.poolMap t ht), h.pNw⟩, trivial⟩
      (List.pairwise_pair.mpr ?_)).toWFRo
    show Apart (fb m) 744 P 8
    exact apart_of_inRange (by decide) (by decide) (fb_noWrap h.rtp) h.pNw fun q hq hq' ↦
      (h.pOff q hq').1 (fb_sr0 h.rtp hq)
  have hm : Match env endS st.data := by
    have hb : Match env (init [744, 8] [(.rsp, .ptr 0 8)]) st.data := by
      refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      exact hi.rsp.trans (rsp8 rfl).symm
    refine (hb.withKnownBytes ?_).withKnownBytes ?_
    · exact known_word (x := p.toNat) hi.w136 (by decide) (ofNat_toNat64 p).symm
    · exact known_word (x := P.toNat) hi.w152 (by decide) ((ptr0_eval env 1).trans (ofNat_toNat64 P).symm)
  refine Eventually.bind (walk_df hp wZ hwf (by
    intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf; trivial) hpc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  have hm' : Match env wZ.S0 st'.data := hh.1
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hwf
  have hso : SameOutside st.data.dmem st'.data.dmem (InRange P 8) := fun q hq ↦
    same_of_covers hm' hwf (L := [(1, 0, 8)]) (by rw [wZ_mem]; decide) q fun ⟨x, hx, hin⟩ ↦ hq (by
      rw [List.mem_singleton] at hx
      subst hx
      have hin' : InRange (P + BitVec.ofNat 64 0) 8 q := hin
      rwa [BitVec.add_zero] at hin')
  have hfr : Fr rt σ σ1 (VT Sc σ c P tb m) m st'.data := frame_step hi.fr hk' hso
    (fun q hq ↦ ⟨.inl (.inr (.inl (.inr hq))), frame_own hi.fr (hPm q hq).1 (hPm q hq).2⟩) h.pGot
  have hth : ThreadsAt σ m σ1 st'.data.dmem off T := hi.threads.write
    fun q hq _ _ _ ↦ hso q (new_off h hs hq).2.1
  have hreg : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r := by
    have hsv : ∀ x ∈ saves, st'.data.regs.get64 x.1 = m.regs.get64 x.1 := fun x hx ↦ by
      rw [hm'.regs _ _ (wZ_saves x hx)]
      show env.load 0 x.2 8 = _
      rw [load_word (env := env) (r := 0) (hi.sv x hx), ofNat_toNat64]
    intro r hr'
    have hx : ∃ x ∈ saves, x.1 = r := by revert hr'; cases r <;> decide
    obtain ⟨x, hx, rfl⟩ := hx
    exact hsv x hx
  refine .done _ ⟨?_, ?_, hdf.trans hi.df, hi.hole.trans (hole_walk hm' hwf rfl), σ1, p, w,
    rtPost_of_frame hreg hfr (fun q hq ↦ ?_),
    fun q hq ↦ (hfr.2.2.2.2.1 q hq).imp_right fun h ↦ h.elim id False.elim, ?_,
    hi.tls ▸ hi.made.move (fun q hq ↦ ⟨hso q (new_off h hs hq.1).2.1, hq.2.1⟩) (fun _ hb ↦ hb) rfl
      (fun j h0 hj q hq ↦ hi.threads.keep_ids (fun q hq _ _ _ ↦ hso q (new_off h hs hq).2.1) j h0 hj q
        (by rw [hi.tls]; exact hq)), hth, fun _ ↦
      usable_agree hi.usable fun q hq ↦ hso q fun hP ↦ (hs.stdOff q hq).1 (.inr (.inl (.inr hP)))⟩
  · -- the return address
    refine Eq.trans (show st'.pc = Int64.ofBitVec (env.load 0 736 8) from hh.2.2) (retOf_load (fun j hj ↦ ?_)
      fun j hj ↦ ?_)
    · exact (stack_mine h.rtp ((sr_iff h.rtp).2 (by rw [toNat_add_of_lt (by omega)]; omega))).1
    · have e : fb m + BitVec.ofNat 64 (736 + j) = rspOf m + BitVec.ofNat 64 j := by
        rw [← addr_add, BitVec.sub_add_cancel]
      show st.data.dmem.get? (fb m + BitVec.ofNat 64 (736 + j)) = _
      rw [e]
      have hn : (rspOf m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat + j := toNat_add_of_lt (by omega)
      have hsr : scratchRet m (Sc + 736) (rspOf m + BitVec.ofNat 64 j) := (sr_iff h.rtp).2 (by omega)
      have hmine := stack_mine h.rtp hsr
      refine hi.fr.get_eq hmine.2 (fun hv ↦ ?_) id hmine.1
      rcases hv with (hv | (hv | hv) | hv | hv) | hv
      · rw [s_iff h.rtp] at hv; omega
      · exact (h.cOff _ hv).1 hsr
      · exact (h.pOff _ hv).1 hsr
      · exact hmine.2 hv
      · exact not_isNone_of_isSome hmine.1 hv
      · exact (hs.stdOff _ hv).2 hsr
  · refine (hm'.regs _ _ wZ_rsp).trans ?_
    show fb m + BitVec.ofInt 64 744 = _
    rw [show BitVec.ofInt 64 744 = BitVec.ofNat 64 (736 + 8) by decide, ← addr_add, BitVec.sub_add_cancel]
  · rcases hq with (hq | hq | hq) | hq
    · exact .inl hq
    · exact .inr (.inl (.inl hq))
    · exact .inr (.inr hq)
    · exact .inr (.inl (.inr ⟨hT2, hq⟩))
  · have := wordAt_leaf hm' (r := 1) (o := 0) (w := 8) (x := p.toNat) (v := .var 0)
      (show env.regions[1]? = some (P, 8) from rfl) (by decide) (by decide) p.isLt (ofNat_toNat64 p).symm
      (by rw [wZ_mem]; decide)
    rwa [BitVec.add_zero] at this

/-- **`POOL`'s closure with `T ≥ 2` threads up to the loop's head**, or an end of its own code in `E`. -/
theorem closure_to_loop (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    (hT2 : 2 ≤ T) {σ : RtState} {c P : BitVec 64} (hE : ClosureEnds T P E) {m : MachineData} (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) :
    Eventually (step1 Host.exe) (fun st ↦ (T < 2 ^ 59 ∧ st.pc = Host.addrOf (k + 126) ∧ ∃ p σ1 tbs wp, SpawnInv rt Sc σ c P tb off T m p wp 1 σ1 tbs st.data) ∨ E st)
      ⟨m, Kraken.label! poolOnceClosureLabel⟩ := by
  rw [show poolOnceClosureLabel = entryLabel from rfl, hp.label entry_at, entry_zero]
  refine Eventually.bind (to_malloc_many hp hE h) fun st1 hst1 ↦ ?_
  rcases hst1 with hs' | ⟨hpc1, hret1, hi1, hr1, hdi1, -, h151, hT⟩
  · exact .done _ (.inr hs')
  refine Eventually.bind (malloc_step hp hE.alloc hmal h.rtp h.al (N := 24 * T) (by omega) (by omega) hpc1 hret1 hi1 hr1 hdi1)
    fun st2 hst2 ↦ ?_
  rcases hst2 with hs' | ⟨hpc2, hr2, σ1, hi2, hbw, hl1, hsv⟩
  · exact .done _ (.inr hs')
  refine Eventually.bind (to_posix_many hp hE.alloc h.rtp hT2 hT hpc2 hr2 hi2 hbw rfl ((hsv .r15 rfl).trans h151))
    fun st3 hst3 ↦ ?_
  rcases hst3 with hs' | ⟨hpc3, hret3, hi3, hr3, hdi3, hsi3, hdx3, hbx3, h143, h153, hbw3, hrow3⟩
  · exact .done _ (.inr hs')
  refine Eventually.bind (posix_step hp hE.alloc hpos h.rtp h.al hpc3 hret3 hi3 hr3 hdi3 hsi3 hdx3) fun st4 hst4 ↦ ?_
  rcases hst4 with hs' | ⟨hpc4, hr4, σ2, p, hi4, hpost, hng, hhd, hl2, hout, hal⟩
  · exact .done _ (.inr hs')
  obtain ⟨hbw4, hag⟩ := hbw3.call h.rtp hr3 hpost hng fun q hq ↦ fb_sr h.rtp (by decide) (by decide) hq
  refine Eventually.bind (to_tls hp hE.alloc h hT2 hT hpc4 hr4 hi4 hbw4 (blk_of_handed hi3.fr hhd) (hbw3.off_handed hhd)
    (hl2.trans (congrArg (List.cons (p, 640)) hl1)) hout ((hpost.1.1 .rbx rfl).trans hbx3)
    ((hpost.1.1 .r14 rfl).trans h143) ((hpost.1.1 .r15 rfl).trans h153)
    (fun j hj ↦ (hrow3 j hj).agree fun t ht ↦ hag _ (inRange_ofNat (by omega) (by omega))) hal (fun _ ↦ 0) off) fun st5 hst5 ↦ ?_
  rcases hst5 with hs' | ⟨hpc5, hr5, hi5, h136, hmade⟩
  · exact .done _ (.inr hs')
  have hnb : NewFromRt σ σ2 m := fun b hb hn q hq ↦ by
    rw [hl2, hl1] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hmade.pNew q hq).1
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact (hmade.wNew q hq).1
      · exact absurd hb hn
  exact (to_loop hp h hs htls hplt hpc5 hr5 hi5 h136 hmade hnb).mono fun st6 ⟨hpc6, σ3, hi6⟩ ↦ .inl ⟨hT, hpc6, _, σ3, _, _, hi6⟩

/-- **`POOL`'s closure with `T ≥ 2` threads at one entry `m`**, from the C library's contracts and the turns of the loop from there
(`SpawnTurnAt`), the ends in `E`. -/
theorem closure_many_at (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hT2 : 2 ≤ T) {σ : RtState} {c P : BitVec 64} (hE : ClosureEnds T P E)
    {m : MachineData} (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hturn : ∀ p wp, SpawnTurnAt rt Sc off k tb E σ c P T m p wp) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ClosurePostT rt Sc σ c P tb off T m st.data) ∨ E st)
      ⟨m, Kraken.label! poolOnceClosureLabel⟩ := by
  refine Eventually.bind (closure_to_loop (off := off) hp hmal hpos htls hplt hT2 hE h hs) fun st6 h6 ↦ ?_
  rcases h6 with ⟨hT, hpc6, p, σ3, tbs, wp, hi6⟩ | hs'
  swap
  · exact .done _ (.inr hs')
  refine Eventually.bind (spawn_loop hp h hT (hturn _ _) (T - 2) 1 (by decide) (by omega) σ3 _ st6 hpc6 hi6)
    fun st7 hst7 ↦ ?_
  rcases hst7 with ⟨hpc7, σ4, tbs, hi7⟩ | hs'
  · exact (finish_many hp hT2 h hs hpc7 hi7).mono fun _ h ↦ .inl h
  · exact .done _ (.inr hs')

/-- **`POOL`'s closure with `T ≥ 2` threads**, from the C library's contracts and one turn of the loop
(`SpawnTurnOr`), the ends in `E`. -/
theorem closure_many_or (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hturn : SpawnTurnOr rt Sc off k tb E)
    (hT2 : 2 ≤ T) (σ : RtState) (c P : BitVec 64) (hE : ClosureEnds T P E) :
    Fmt.SpecOr (step1 Host.exe) E (Kraken.label! poolOnceClosureLabel) (fun m ↦ ClosurePre rt Sc σ c P T m ∧ SpawnReady Sc σ c P tb m)
      (ClosurePostT rt Sc σ c P tb off T) := fun m ⟨h, hs⟩ ↦
  closure_many_at hp hmal hpos htls hplt hT2 hE h hs fun p wp ↦ hturn σ c P T m p wp h hs

/-- **`POOL`'s closure with what follows it**: if each state at its return leads to `E`, its call does. -/
theorem closure_many_then (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hturn : SpawnTurnThen rt Sc off k tb E)
    (hT2 : 2 ≤ T) {σ : RtState} {c P : BitVec 64} (hE : ClosureEnds T P E) {m : MachineData} (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hX : ∀ st', (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ ClosurePostT rt Sc σ c P tb off T m st'.data) → Eventually (step1 Host.exe) E st') :
    Eventually (step1 Host.exe) E ⟨m, Kraken.label! poolOnceClosureLabel⟩ := by
  refine Eventually.bind (closure_to_loop (off := off) hp hmal hpos htls hplt hT2 hE h hs) fun st6 h6 ↦ ?_
  rcases h6 with ⟨hT, hpc6, p, σ3, tbs, wp, hi6⟩ | hs'
  swap
  · exact .done _ hs'
  exact spawn_loop_then hp h hT hs hturn (fun st7 ⟨hpc7, σ4, tbs, hi7⟩ ↦ (finish_many hp hT2 h hs hpc7 hi7).bind hX) (T - 2) 1 (by decide) (by omega) σ3 _ st6 hpc6 hi6

/-- **`POOL`'s closure with `T ≥ 2` threads**, from the C library's contracts and one turn of the loop (`SpawnTurn`,
open). -/
theorem closure_many (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hturn : SpawnTurn rt Sc off k tb)
    (hT2 : 2 ≤ T) (σ : RtState) (c P : BitVec 64) :
    SpecOrStop (Kraken.label! poolOnceClosureLabel) (fun m ↦ ClosurePre rt Sc σ c P T m ∧ SpawnReady Sc σ c P tb m)
      (ClosurePostT rt Sc σ c P tb off T) :=
  closure_many_or hp hmal hpos htls hplt hturn hT2 σ c P closureEnds_atStop

end Run

end

#guard_axioms closure_many_or
#guard_axioms closure_many
#guard_axioms closure_many_then

end ProverAsm.Runtime.X64.PoolInit
