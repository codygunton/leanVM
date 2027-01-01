module

public import ProverX64V3Clmul.Ntt.Transform.GaPass
public import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch's edges: the environment, the pool and the scratches

The facts at 728 (`Call.InlAt`) and at 619 (`Call.PoolAt`) that the task closure's precondition and `DrainSpec`'s take,
from `TransformPre` and the cut. Neither the task closure nor the pool's code is run.

- `Call.DAt.poolReady`: `PoolReady` in this memory, at the runtime's state after the call of `__tls_get_addr`. It holds
  `CellsGot`, the `WORKER_ID` word, `TlsScratch` (`Call.InlAt.rt`) and, for two threads or more, `POOL`'s `Once` word
  and pointer with the pool's words (`Call.PoolAt.pool`).
- `Call.GaN.genv`: the job's environment, `GEnvAt`: its four words, the word that holds the window's address, the
  pass's 24 words, the stream byte, the window.

**The premise** `Call.OffShared`: the `IN_TASK` byte is none that a dispatch reads, and no `SCRATCH` cell is on the
stack. `TransformPre` states neither; `OodEntry` and `CommitPre` give both at `commit_keeping`'s call.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The `IN_TASK` byte `it` is none that a dispatch reads**, **no worker's `SCRATCH` cell is on the call's stack**
or its return address, and `it` is no worker's `WORKER_ID` (`IdMem`). -/
def Call.OffShared (c : Call) (it : BitVec 64) : Prop :=
  (∀ q, PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem q → q ≠ it) ∧
    (∀ i < c.T, ∀ q, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q → ¬ scratchRet c.m0 c.S q) ∧
    ∀ q, IdMem c.T c.sc.tbs q → q ≠ it

/-- A slot of the frame, `o` bytes above its base. -/
def Call.fr (c : Call) (o : Nat) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o

omit [Kraken.Labels] in
theorem Call.fr_off (c : Call) (a b : Nat) : off (c.fr a) b = c.fr (a + b) := by
  unfold Call.fr
  show rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 a + BitVec.ofNat 64 b = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end

/-- The arguments' registers at 728. -/
theorem c728_regs : c728.S.reg .rdi = some (.ptr 0 216) ∧ c728.S.reg .rsi = some (.lit 0) ∧
    c728.S.reg .rdx = some (.var 87) := by
  decide +kernel

/-- A byte whose value is `0` or `1`. -/
theorem byte_flag {x : BitVec 64} {b : Bool} (h : x.toNat % 256 = if b then 1 else 0) :
    byteOf x 0 = if b then 1 else 0 := by
  have e : byteOf x 0 = UInt8.ofNat x.toNat := by
    unfold byteOf
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [e]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat']
  cases b
  · exact h
  · exact h

/-- The pass's words' offsets are multiples of `8` below `192`. -/
theorem gpass_off (c : Call) (stream : Bool) :
    ∀ w ∈ gpassWords c.passGp c.passSrc stream, w.1 % 8 = 0 ∧ w.1 / 8 < 24 := by
  intro w hw
  have hm : w.1 ∈ (gpassWords c.passGp c.passSrc stream).map (·.1) := List.mem_map_of_mem hw
  have he : (gpassWords c.passGp c.passSrc stream).map (·.1) = [0, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144,
      152, 160, 168, 176, 184, 8, 16, 24, 32, 40, 48] := rfl
  rw [he] at hm
  exact (by decide : ∀ x ∈ [0, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184, 8, 16, 24,
    32, 40, 48], x % 8 = 0 ∧ x / 8 < 24) _ hm

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-! ## The runtime, the pool and the scratches -/

/-- The frame and the callee's stack are on the call's stack. -/
theorem Pre.on_stack (h : Pre c) (hSc : Sc + 624 ≤ c.S) {p : BitVec 64}
    (hp : InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz p ∨
      InRange (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sc) Sc p) : scratchRet c.m0 c.S p := by
  have hS0 := h.stackOk.1
  have hS1 := h.stackOk.2.1
  have hf : fsz = 624 := rfl
  have e1 : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have e2 : (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sc).toNat = (rspOf c.m0).toNat - fsz - Sc := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [e1]; omega), e1]
  have hlo : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat hS0
  unfold scratchRet
  rcases hp with hp | hp
  · rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1] at hp
    exact inR (by rw [hlo]; omega) (by rw [hlo]; omega)
  · rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2] at hp
    exact inR (by rw [hlo]; omega) (by rw [hlo]; omega)

/-- **What a dispatch reads** is not on the stack, none of the runtime's and not in the source's record. -/
theorem Pre.reads_off (h : Pre c) (hsh : c.OffShared it) {q : BitVec 64}
    (hq : PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ ¬ InRange (reg c.m0 .r8) 32 q := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := h.pre.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hSP, -, -, hSA, -⟩ := h.pre
  have msrc : (reg c.m0 .r8, 32) ∈
      c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables :=
    List.mem_append_left _ (by simp [TransformArgs.regions, hr8])
  rcases hq with hq | ⟨i, hi, hq⟩
  · obtain ⟨hs, ho, -, hr⟩ := hSA.2.2.2.1 q (.inl hq)
    exact ⟨hs, ho, fun hin => hr ⟨_, List.mem_append_right _ msrc, hin⟩⟩
  · have hc : InRegions (c.sc.regions c.T) q :=
      ⟨(scratchCell (c.sc.tbs i) c.sc.off, scratchCellBytes),
        List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
    exact ⟨hsh.2.1 i hi q hq, ((hPR.1.2.2.2.1 i hi).2.2.2.1 q hq).1, fun hin => hSP q hc ⟨_, msrc, hin⟩⟩

/-- **The workers' `WORKER_ID` words** are not on the stack, none of the runtime's, mapped and not in the source's record. -/
theorem Pre.ids_off (h : Pre c) {q : BitVec 64} (hq : IdMem c.T c.sc.tbs q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ (c.m0.dmem.get? q).isSome ∧ ¬ InRange (reg c.m0 .r8) 32 q := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := h.pre.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, hSA, -⟩ := h.pre
  have msrc : (reg c.m0 .r8, 32) ∈
      c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables :=
    List.mem_append_left _ (by simp [TransformArgs.regions, hr8])
  obtain ⟨i, -, hi, hq'⟩ := hq
  obtain ⟨hs, -, -, hr⟩ := hSA.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hq'⟩))
  have hmo := PoolReady.tlsByte hPR hi (.inr (.inl hq'))
  exact ⟨hs, hmo.2, hmo.1, fun hin => hr ⟨_, List.mem_append_right _ msrc, hin⟩⟩

/-- **The pool ready in this memory**, at a state of the runtime with the entry's live blocks and threads. -/
theorem Call.MemAt.poolReady {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hk : KeptOff c.σ.own c.m0.dmem d.dmem) :
    ∃ σ', RtAt c.rt σ' d.dmem ∧ SameThreads c.σ σ' ∧ σ'.live = c.σ.live ∧
      (∀ p, σ'.own p → c.σ.own p ∨ Unm c.m0 p) ∧ PoolReady σ' c.T c.pool c.wp c.cell c.sc d.dmem := by
  obtain ⟨σ', hat, hlive, hown, hth, -⟩ := h.rt
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  -- A mapped byte off the stack, the runtime's, the source's record and `IN_TASK` is as at the entry.
  have same : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ c.σ.own q → (c.m0.dmem.get? q).isSome → ¬ InRange (reg c.m0 .r8) 32 q →
      q ≠ it → d.dmem.get? q = c.m0.dmem.get? q := fun q hs ho hm hr hi => h.mem q fun hw => by
    rcases hw with (hw | hw | hw) | hw | hw | hw
    · exact hs (hp.on_stack hSc (.inl hw))
    · exact hr (Nat.lt_of_lt_of_le hw (by decide))
    · exact hi (eq_one hw)
    · exact ho hw
    · exact hs (hp.on_stack hSc (.inr hw))
    · unfold Unm at hw
      rw [Option.isNone_iff_eq_none.mp hw] at hm
      cases hm
  refine ⟨σ', hat, hth, hlive, hown, PoolReady.of_agree hPR hth hat.2.1 hk (fun q hq hm => ?_)
    (fun b hb => by rw [hlive]; exact hb) (fun b hb => by rw [hlive] at hb; exact hb) hown fun q hq => ?_⟩
  · obtain ⟨hs, ho, hr⟩ := hp.reads_off hsh hq
    exact same q hs ho hm hr (hsh.1 q hq)
  · obtain ⟨hs, ho, hm, hr⟩ := hp.ids_off hq
    exact same q hs ho hm hr (hsh.2.2 q hq)

/-- `Call.MemAt.poolReady` for the passes' facts. -/
theorem Call.DAt.poolReady {g : Nat → BitVec 64} {d : MachineData} (h : c.DAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hk : KeptOff c.σ.own c.m0.dmem d.dmem) :
    ∃ σ', RtAt c.rt σ' d.dmem ∧ SameThreads c.σ σ' ∧ σ'.live = c.σ.live ∧
      (∀ p, σ'.own p → c.σ.own p ∨ Unm c.m0 p) ∧ PoolReady σ' c.T c.pool c.wp c.cell c.sc d.dmem :=
  h.memAt.poolReady hp hSc hsh hk

/-- **After a call of `__tls_get_addr`**: the `SCRATCH` cells off the GOT slots, the dispatcher's `WORKER_ID` word `0`,
the runtime at a state with the workers' scratches in place. -/
theorem Call.MemAt.scratches {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hk : KeptOff c.σ.own c.m0.dmem d.dmem) :
    CellsGot c.T c.sc.tbs c.sc.off ∧ WordAt d.dmem c.cell 8 0 ∧ ∃ σ', RtAt c.rt σ' d.dmem ∧
      SameThreads c.σ σ' ∧ σ'.live = c.σ.live ∧ (∀ p, σ'.own p → c.σ.own p ∨ Unm c.m0 p) ∧
      TlsScratch σ' c.T c.sc.tbs c.sc.off c.sc.lines d.dmem := by
  obtain ⟨σ', hat, hth, hlive, hown, hPR⟩ := h.poolReady hp hSc hsh hk
  exact ⟨hPR.2.1, hPR.1.2.2.1, σ', hat, hth, hlive, hown, hPR.1.2.2.2.1⟩

/-- **After a call of `__tls_get_addr`, with two threads or more**: the runtime at a state at which the pool is ready.
`POOL` holds the pool's address, its `Once` word is `0`, and the pool is as between two dispatches (`PoolPre`), its lock
free. -/
theorem Call.MemAt.pool {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hk : KeptOff c.σ.own c.m0.dmem d.dmem) (hT : 2 ≤ c.T) :
    WordAt d.dmem (addrOf poolLabel) 8 c.pool.toNat ∧ WordAt d.dmem (addrOf poolLabel + 8#64) 4 0 ∧
      ∃ σ', RtAt c.rt σ' d.dmem ∧ SameThreads c.σ σ' ∧ σ'.live = c.σ.live ∧
        (∀ p, σ'.own p → c.σ.own p ∨ Unm c.m0 p) ∧
        PoolReady σ' c.T c.pool c.wp c.cell c.sc d.dmem ∧
        PoolPre c.pool c.wp c.T (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) c.cell σ' d.dmem := by
  obtain ⟨σ', hat, hth, hlive, hown, hPR⟩ := h.poolReady hp hSc hsh hk
  have hP := hPR.1.2.1 hT
  exact ⟨hP.pool.1, hP.pool.2.1, σ', hat, hth, hlive, hown, hPR, hP⟩

/-- **At the inline call** (728): the `SCRATCH` cells off the GOT slots, the dispatcher's `WORKER_ID` word `0`, the
runtime at a state with the workers' scratches in place. -/
theorem Call.InlAt.rt {B : Cut2} {g : Nat → BitVec 64} {s : MachineState} (hp : Pre c) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B (c.InlAt Sc it) g s (rtRel c.σ.own)) :
    CellsGot c.T c.sc.tbs c.sc.off ∧ WordAt s.data.dmem c.cell 8 0 ∧ ∃ σ', RtAt c.rt σ' s.data.dmem ∧
      SameThreads c.σ σ' ∧ σ'.live = c.σ.live ∧ (∀ p, σ'.own p → c.σ.own p ∨ Unm c.m0 p) ∧
      TlsScratch σ' c.T c.sc.tbs c.sc.off c.sc.lines s.data.dmem :=
  hA.p.1.1.memAt.scratches hp hSc hsh fun _ h1 h2 => hA.kept.getRt h1 h2

/-- **On the pool's path** (619): the runtime at a state at which the pool is ready, so `POOL` holds the pool's address,
its `Once` word is `0`, and the pool is as between two dispatches (`PoolPre`), its lock free. -/
theorem Call.PoolAt.pool {B : Cut2} {g : Nat → BitVec 64} {s : MachineState} (hp : Pre c) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    WordAt s.data.dmem (addrOf poolLabel) 8 c.pool.toNat ∧ WordAt s.data.dmem (addrOf poolLabel + 8#64) 4 0 ∧
      ∃ σ', RtAt c.rt σ' s.data.dmem ∧ SameThreads c.σ σ' ∧ σ'.live = c.σ.live ∧
        (∀ p, σ'.own p → c.σ.own p ∨ Unm c.m0 p) ∧
        PoolReady σ' c.T c.pool c.wp c.cell c.sc s.data.dmem ∧
        PoolPre c.pool c.wp c.T (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) c.cell σ' s.data.dmem :=
  hA.p.1.1.memAt.pool hp hSc hsh (fun _ h1 h2 => hA.kept.getRt h1 h2) hA.p.2.2

/-! ## The job's environment -/

/-- **A word of the frame that a cut knows.** -/
theorem frame_word {B : Cut2} (hBr : B.rs = gaRs) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s (rtRel c.σ.own)) {o : Nat} {v : Sym}
    (hw : (⟨0, o, 8, v⟩ : Write) ∈ B.words) {x : BitVec 64} (hx : v.eval (B.envAt k g s.data) = x) :
    UsizeAt s.data.dmem (c.fr o) x.toNat := by
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (B.envAt k g s.data).base 0 = g 17 := Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))
  refine ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => ?_
  have h : s.data.dmem.get? ((B.envAt k g s.data).base 0 + BitVec.ofNat 64 (o + i)) =
      some (byteOf (v.eval (B.envAt k g s.data)) i) := hA.m.known ⟨0, o, 8, v⟩ hw i hi
  rw [b0, h17, hx] at h
  unfold Call.fr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h

/-- **The window in this memory** is the entry's. -/
theorem Call.DAt.window {g : Nat → BitVec 64} {d : MachineData} (h : c.DAt Sc it g d) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hk : KeptOff c.σ.own c.m0.dmem d.dmem) :
    WindowAt d.dmem c.a.win c.a.w (c.a.windowRows * c.a.numNtts) c.a.numNtts c.a.firstRow := by
  obtain ⟨ev, tb, -, hrdx, ⟨w0, w8, w16, w24, w32, hnw, hal, hmw⟩, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ :=
    hp.args
  have same : ∀ i < 33, d.dmem.get? (c.a.win + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.a.win + BitVec.ofNat 64 i) :=
    fun i hi => by
      rw [← hrdx]
      exact (h.same2 hp hit harg hSc).1 _ (in_off hi (by decide))
  have word : ∀ {o v : Nat}, o + 8 ≤ 32 → UsizeAt c.m0.dmem (off c.a.win o) v → UsizeAt d.dmem (off c.a.win o) v :=
    fun {o v} ho hw => ProverAsm.Bus.X64.UsizeAt.of_eq hw fun j hj => by
      show d.dmem.get? (c.a.win + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        c.m0.dmem.get? (c.a.win + BitVec.ofNat 64 o + BitVec.ofNat 64 j)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact same (o + j) (by omega)
  have mw : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈
      c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables :=
    List.mem_append_left _ (by simp [TransformArgs.regions])
  refine ⟨ProverAsm.Bus.X64.UsizeAt.of_eq w0 fun j hj => same j (by omega), word (by decide) w8, word (by decide) w16,
    word (by decide) w24, fun i hi => ?_, hnw, hal, fun i hi => hk _ ((hR.entry mw).2.1 i hi) (hmw i hi)⟩
  have h32 := w32 i hi
  have e : off c.a.win 32 + BitVec.ofNat 64 i = c.a.win + BitVec.ofNat 64 (32 + i) := by
    show c.a.win + BitVec.ofNat 64 32 + BitVec.ofNat 64 i = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e] at h32 ⊢
  rw [same (32 + i) (by omega)]
  exact h32

/-- **The job's environment past the dispatch's head** (`GEnvAt`): at `208(%rsp)`, the pass at `320(%rsp)`, the window,
the table and the address `80(%rsp)` of a word that holds the window's words. -/
theorem Call.GaN.genv {B : Cut2} (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hBr : B.rs = gaRs) (hBw : ∀ w ∈ passW, w ∈ B.words) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s (rtRel c.σ.own)) (hN : c.GaN Sc it g s.data) :
    ∃ stream, (stream = true → c.a.w.toNat % 64 = 0) ∧ GEnvAt s.data.dmem (c.fr 216) (c.fr 328) c.a.win
      (reg c.m0 .rsi) (c.fr 88) c.a.w c.passGp c.passSrc stream := by
  obtain ⟨hD, -, -, -, -, hw, stream, hst, hal, hpw⟩ := hN
  obtain ⟨_, _, -, hrdx, -⟩ := hp.args
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (B.envAt k g s.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))).trans h17
  have b1 : (B.envAt k g s.data).base 1 = c.a.win :=
    (Env.base_eq (regions_at (j := Reg64.rdx.idx) (n := 33) (by rw [hBr]; rfl))).trans
      ((hA.fixed.regs .rdx).trans hrdx)
  have b2 : (B.envAt k g s.data).base 2 = reg c.m0 .rsi :=
    (Env.base_eq (regions_at (j := Reg64.rsi.idx) (n := 48) (by rw [hBr]; rfl))).trans (hA.fixed.regs .rsi)
  have z : ∀ a : BitVec 64, a + BitVec.ofInt 64 0 = a := fun a => BitVec.add_zero a
  have e0 : (Sym.ptr 0 328).eval (B.envAt k g s.data) = c.fr 328 := by
    show (B.envAt k g s.data).base 0 + BitVec.ofInt 64 328 = _
    rw [b0]
    rfl
  have e1 : (Sym.ptr 1 0).eval (B.envAt k g s.data) = c.a.win := by
    show (B.envAt k g s.data).base 1 + BitVec.ofInt 64 0 = _
    rw [b1, z]
  have e2 : (Sym.ptr 2 0).eval (B.envAt k g s.data) = reg c.m0 .rsi := by
    show (B.envAt k g s.data).base 2 + BitVec.ofInt 64 0 = _
    rw [b2, z]
  have e3 : (Sym.ptr 0 88).eval (B.envAt k g s.data) = c.fr 88 := by
    show (B.envAt k g s.data).base 0 + BitVec.ofInt 64 88 = _
    rw [b0]
    rfl
  have m216 : (⟨0, 216, 8, .ptr 0 328⟩ : Write) ∈ passW := by decide +kernel
  have m224 : (⟨0, 224, 8, .ptr 1 0⟩ : Write) ∈ passW := by decide +kernel
  have m232 : (⟨0, 232, 8, .ptr 2 0⟩ : Write) ∈ passW := by decide +kernel
  have m240 : (⟨0, 240, 8, .ptr 0 88⟩ : Write) ∈ passW := by decide +kernel
  have m88 : (⟨0, 88, 8, .var 100⟩ : Write) ∈ passW := by decide +kernel
  have m520 : (⟨0, 520, 1, .var 131⟩ : Write) ∈ passW := by decide +kernel
  refine ⟨stream, hal, frame_word hBr hA (hBw _ m216) e0, ?_, ?_, ?_, frame_word hBr hA (hBw _ m88) hw, fun w hm => ?_,
    fun i hi => ?_, hD.window hp hit harg hSc fun p h1 h2 => hA.kept.getRt h1 h2⟩
  · rw [Call.fr_off]
    exact frame_word hBr hA (hBw _ m224) e1
  · rw [Call.fr_off]
    exact frame_word hBr hA (hBw _ m232) e2
  · rw [Call.fr_off]
    exact frame_word hBr hA (hBw _ m240) e3
  · -- the pass's 24 words
    obtain ⟨h8, h24⟩ := gpass_off c stream w hm
    have hmem : (⟨0, 328 + 8 * (w.1 / 8), 8, .var (106 + w.1 / 8)⟩ : Write) ∈ passW :=
      List.mem_append_right _ (List.mem_map.mpr ⟨w.1 / 8, List.mem_range.mpr h24, rfl⟩)
    have h := frame_word hBr hA (hBw _ hmem) (x := g (106 + w.1 / 8)) rfl
    rw [hpw w hm, show 328 + 8 * (w.1 / 8) = 328 + w.1 by omega] at h
    rw [Call.fr_off]
    exact h
  · -- the stream byte
    have hi1 : i < 1 := hi
    obtain rfl : i = 0 := by omega
    have h : s.data.dmem.get? ((B.envAt k g s.data).base 0 + BitVec.ofNat 64 (520 + 0)) = some (byteOf (g 131) 0) :=
      hA.m.known ⟨0, 520, 1, .var 131⟩ (hBw _ m520) 0 (by decide)
    rw [b0, byte_flag hst] at h
    rw [Call.fr_off]
    show s.data.dmem.get? (c.fr 520 + BitVec.ofNat 64 0) = some (if stream then 1 else 0)
    rw [show c.fr 520 + BitVec.ofNat 64 0 = c.fr 520 from BitVec.add_zero _]
    exact h

/-- **At the inline call** (728): the job's environment, RDI its address, RSI `0`, RDX the task count. -/
theorem Call.InlAt.env (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c728 (c.InlAt Sc it) g s (rtRel c.σ.own)) :
    (reg s.data .rdi = c.fr 216 ∧ reg s.data .rsi = 0 ∧ (reg s.data .rdx).toNat = c.passStep / 8) ∧
      ∃ stream, (stream = true → c.a.w.toNat % 64 = 0) ∧ GEnvAt s.data.dmem (c.fr 216) (c.fr 328) c.a.win
        (reg c.m0 .rsi) (c.fr 88) c.a.w c.passGp c.passSrc stream := by
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (c728.envAt k g s.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (A := c728) (r := 0) (j := 17) (n := fsz + 8) rfl)).trans h17
  obtain ⟨r1, r2, r3⟩ := c728_regs
  have hdi : reg s.data .rdi = (c728.envAt k g s.data).base 0 + BitVec.ofInt 64 216 := hA.m.regs .rdi _ r1
  have hsi : reg s.data .rsi = BitVec.ofNat 64 0 := hA.m.regs .rsi _ r2
  have hdx : reg s.data .rdx = g 87 := hA.m.regs .rdx _ r3
  refine ⟨⟨?_, hsi, ?_⟩, Call.GaN.genv hp hit harg hSc (B := c728) rfl
    (fun w hw => List.mem_append_right _ (List.mem_append_left _ hw)) hA hA.p.1⟩
  · rw [hdi, b0]
    rfl
  · rw [hdx]
    exact hA.p.1.2.2.2.2.1

end

end

#guard_axioms Call.MemAt.scratches
#guard_axioms Call.MemAt.pool
#guard_axioms Call.DAt.poolReady
#guard_axioms Call.InlAt.rt
#guard_axioms Call.PoolAt.pool
#guard_axioms Call.GaN.genv
#guard_axioms Call.InlAt.env

end ProverX64V3Clmul.Ntt.Transform
