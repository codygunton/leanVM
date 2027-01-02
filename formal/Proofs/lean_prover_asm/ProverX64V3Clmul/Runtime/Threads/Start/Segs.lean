module

public import ProverX64V3Clmul.Runtime.Threads.Start.Walks
public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
import all ProverX64V3Clmul.Runtime.Threads.Start.Walks

/-!
# The segments of a worker's loop head on its frame (threads, a thread's start)

The frame walks of `Start/Walks.lean` as runs whose every step reads and writes only the loop head's frame (`HAcc`):
the 128 bytes at its RSP `fsp` (the 72 bytes of locals, the six pushes and the return address). So each segment is a
step of the thread model whatever the other threads write elsewhere (`Lift.eventually_stepAt`, with `StartHyp`: the
frame is in the thread's stack, which `R` keeps and the thread alone writes). These are the first segments of
`start_safe`'s proof; the accesses at the cuts (`tls24`, `inc27`, `once31`, `dec39`, `got48`, `got49`) and the calls
(`init_current` 240, `OnceLock::initialize` 247, `drop_slow` 41) join them.

A worker stands at a place `j` of the loop head (`HAt`) with RSP `fsp`, R14 the pool `p` and its frame mapped:

- `sCur_run`: after `CURRENT`'s load (25), to `init_current` (240) or the `lock incq` (27);
- `sInc_run`: after it (28), to the overflow's `ud2` (282) or the `Once` word's load (31);
- `sOnce_run`: after that load (32), to `OnceLock::initialize` (247), the GOT load (48) or the `lock decq` (39);
- `sDec_run`, `sDrop_run`, `sGot_run`: after the `lock decq` (40), after `drop_slow` (42) and after the GOT loads (50),
  on to the generation load (51, `StartEnd.ready`'s place).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool

@[expose] public section

/-- A step of the loop head that reads and writes only its frame, the 128 bytes at `fsp`, from a place of its head
(`HeadPc`). -/
abbrev HAcc [Host] (fsp : BitVec 64) (s : MachineState) (P : MachineState → Prop) : Prop :=
  FAccR fsp 128 s P ∧ HeadPc s.pc

/-- The frame walks' environment: the frame alone. -/
abbrev envH (fsp : BitVec 64) (u : MachineData) (ret : BitVec 64) : Env := envF fsp 128 u ret

/-- **A worker in the loop head at `k` at its place `j`**: RSP the frame's base `fsp`, R14 the pool `p`, the frame
mapped. -/
structure HAt [Host] (k : Nat) (fsp p : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = fsp
  r14 : reg st.data .r14 = p
  mapped : Mapped st.data.dmem fsp 128

end

public section

theorem headPath_hCuts {j : Nat} (hj : j ∉ hCuts) (hl : j < Closure0Closure1Closure12.code.length) : HeadPath j :=
  headPath_of (fun _ h ↦ List.mem_append_right _ h) hj hl

theorem headPath_cCuts {j : Nat} (hj : j ∉ cCuts) (hl : j < Closure0Closure1Closure12.code.length) : HeadPath j :=
  headPath_of (fun _ h ↦ List.mem_append_right _ h) hj hl

section
variable [Host] {k : Nat} {fsp p : BitVec 64}

theorem envH_match {u : MachineData} (h : rspOf u = fsp) (ret : BitVec 64) : Match (envH fsp u ret) hFrame u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = fsp + BitVec.ofInt 64 0
    rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial trivial trivial

/-- **A walk on the loop head's frame alone**, from its place `i` (not a cut), its cuts holding the directives off
the start's path (`hOff`), so that each step is at a place of the head (`HeadPc`). -/
theorem hwalkOn (hp : Placed Closure0Closure1Closure12.code k) {cuts : List Nat} (hc : ∀ j ∈ hOff, j ∈ cuts)
    {i : Nat} {lv : List Leaf}
    (hw : run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets cuts i hFrame = some lv)
    (hnw : fsp.toNat + 128 ≤ 2 ^ 64) {u : MachineState} (hu : HAt k fsp p i u) {ret : BitVec 64}
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (envH fsp u.data ret) k) lv) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envH fsp u.data ret) k st → Eventually (HAcc fsp) Q st) lv)
    (hi : i ∉ cuts := by decide) :
    Eventually (HAcc fsp) Q u :=
  fwalkOk (Ok := HeadPc) hp hw hnw hu.pc hu.mapped (envH_match hu.rsp ret) hret cont
    (fun j hj hl ↦ ⟨k, j, hp, headPath_of hc hj hl, rfl⟩) hi

/-- `hwalkOn` with the head's cuts `hCuts`. -/
theorem hwalk (hp : Placed Closure0Closure1Closure12.code k) {i : Nat} {lv : List Leaf}
    (hw : run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts i hFrame = some lv)
    (hnw : fsp.toNat + 128 ≤ 2 ^ 64) {u : MachineState} (hu : HAt k fsp p i u) {ret : BitVec 64}
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (envH fsp u.data ret) k) lv) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envH fsp u.data ret) k st → Eventually (HAcc fsp) Q st) lv)
    (hi : i ∉ hCuts := by decide) :
    Eventually (HAcc fsp) Q u :=
  hwalkOn hp (fun _ h ↦ List.mem_append_right _ h) hw hnw hu hret cont hi

/-- **A leaf of a frame walk is a place**: RSP and R14 as at the start, the frame mapped. -/
theorem leaf_hat (hnw : fsp.toNat + 128 ≤ 2 ^ 64) {u : MachineState} {i : Nat} (hu : HAt k fsp p i u)
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Match (envH fsp u.data ret) S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 0)) (h14 : S.reg .r14 = some (.reg .r14)) {j : Nat}
    (hpc : st.pc = Host.addrOf (k + j)) : HAt k fsp p j st where
  pc := hpc
  rsp := by
    refine (hs.regs .rsp _ hsp).trans ?_
    show fsp + BitVec.ofInt 64 0 = fsp
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  r14 := (hs.regs .r14 _ h14).trans hu.r14
  mapped := leaf_mapped hnw hu.mapped hs

/-! ## The runs -/

variable (hp : Placed Closure0Closure1Closure12.code k) (hnw : fsp.toNat + 128 ≤ 2 ^ 64)
include hp hnw

/-- **The prologue** (0 → the call of `__tls_get_addr` at 11, from the entry, RSP `fsp + 120`): R14 the pool (RDI at
the entry), RBX the worker's number (RSI), RDI `WORKER_ID`'s `tls_index`; DF and the return address kept. -/
theorem sHead_run {u : MachineState} (hpc : u.pc = Host.addrOf (k + 0)) (hrsp : rspOf u.data = fsp + 120#64)
    (hf : Mapped u.data.dmem fsp 128) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp (reg u.data .rdi) 11 st ∧ reg st.data .rbx = reg u.data .rsi ∧
      reg st.data .rdi = (Kraken.label! workerIdTlsIndexLabel).toBitVec ∧ st.data.df = u.data.df ∧
      ∀ q, InRange (fsp + BitVec.ofNat 64 120) 8 q → st.data.dmem.get? q = u.data.dmem.get? q) u :=
  fwalkOk (Ok := HeadPc) (ret := 0) hp sHead hnw hpc hf
    (match_ofMachine ⟨rfl, trivial⟩ ⟨by show rspOf u.data = fsp + BitVec.ofInt 64 120; rw [hrsp]; rfl, trivial⟩
      trivial trivial trivial) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨⟨hq, (leaf_ptr (o := 0) hs rfl).trans (by rw [BitVec.add_zero]),
      hs.regs .r14 _ rfl, leaf_mapped hnw hf hs⟩, hs.regs .rbx _ rfl, hs.regs .rdi _ rfl, hs.df,
      leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩
    (fun j hj hl ↦ ⟨k, j, hp, headPath_hCuts hj hl, rfl⟩) (by decide)

/-- **After `CURRENT`'s load** (25): to `init_current` (240) or the `lock incq` (27). -/
theorem sCur_run {u : MachineState} (hu : HAt k fsp p 25 u) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 240 st ∨ HAt k fsp p 27 st) u :=
  hwalk (ret := 0) hp sCur hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_hat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_hat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the `lock incq`** (28): to the overflow's `ud2` (282) or the `Once` word's load (31). -/
theorem sInc_run {u : MachineState} (hu : HAt k fsp p 28 u) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 282 st ∨ HAt k fsp p 31 st) u :=
  hwalk (ret := 0) hp sInc hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_hat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_hat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the `Once` word's load** (32): to `OnceLock::initialize` (247), the GOT load (48) or the
`lock decq` (39). -/
theorem sOnce_run {u : MachineState} (hu : HAt k fsp p 32 u) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 247 st ∨ HAt k fsp p 48 st ∨ HAt k fsp p 39 st) u :=
  hwalk (ret := 0) hp sOnce hnw hu ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_hat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (.inl (leaf_hat hnw hu hs rfl rfl hq))),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (.inr (leaf_hat hnw hu hs rfl rfl hq))), trivial⟩

/-- **After the `lock decq`** (40): to the GOT load (48) or `drop_slow` (41). -/
theorem sDec_run {u : MachineState} (hu : HAt k fsp p 40 u) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 48 st ∨ HAt k fsp p 41 st) u :=
  hwalk (ret := 0) hp sDec hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_hat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_hat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After `drop_slow` returns** (42): to the GOT load (48). -/
theorem sDrop_run {u : MachineState} (hu : HAt k fsp p 42 u) : Eventually (HAcc fsp) (HAt k fsp p 48) u :=
  hwalk (ret := 0) hp sDrop hnw hu ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (leaf_hat hnw hu hs rfl rfl hq), trivial⟩

/-- **After the GOT loads** (50): to the generation load (51). -/
theorem sGot_run {u : MachineState} (hu : HAt k fsp p 50 u) : Eventually (HAcc fsp) (HAt k fsp p 51) u :=
  hwalk (ret := 0) hp sGot hnw hu ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (leaf_hat hnw hu hs rfl rfl hq), trivial⟩

end

end

end ProverAsm.Threads.Start
