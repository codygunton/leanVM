module

public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellCopy
public import ProverX64V3Clmul.Execute.WalkMem.Top
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `walk::<Mem>`'s handlers: the put's error exit (x86-64)

A handler's inlined `Machine::put` calls `Mem::conflict` or `Mem::spread` into the
`Result<(), ExecError>` at `144(%rsp)` (region `0`'s `152`). On an error the handler stages the
error: its first word in RAX, its byte `8` in CL, its bytes `9` to `104` at `752(%rsp)` (region
`0`'s `760`), directly (after `Mem::spread`, `.LExecuteMem_1185`) or through `464(%rsp)` (after
`Mem::conflict`, then `.LExecuteMem_1179`, directive 8118); `.LExecuteMem_1186` (8144) writes the
result and jumps to the error exit (7658).

- `ErrStaged d0 o m`: the error at `144` of the memory `d0`, staged at `m` with its bytes `9` on at
  region `0`'s `o`.
- `ErrStaged.of_leaf`: a walk's leaf that staged the error from its environment's memory.
- `stage_1179`: from `ErrStaged d0 472` at 8118, `ErrStaged d0 760` at 8144.
- `exit_1186`: from `ErrStaged d0 760` at 8144, the error exit with the error at the result.

A handler's fault calls `ExecError::new` into a frame slot itself, then copies the error to the
result and jumps to the error exit:

- `err_tailG`: from the call's return, the walk (`exitLeafOk`) to the error exit, the error at the
  result; any call that leaves a `NewErrAt` in a frame slot ends this way.
- `fault_exitO`, `err_tailO`: the same for a fault that owns blocks (`FaultOwns`), to `FaultPostO`;
  `fault_exitT`: the call (any slots and program, the fault's tag already at its slot), then
  `err_tailG`, to `FaultPost`; `fault_exitG` the walk writing the tag. Its instances: `oom_exitAt` (`OutOfMemory`), `oom_exit` (slot `144`, fault at
  `464`), and `E2.BitsBase`'s `fault_exit`, `fault_exit_at`. `E4.Deref.err_exit` is separate: it
  starts at the call leaf, with the hint loop's slots free (`frameFree false`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec ErrNewPost NewErrAt errBytes faultBytes
  execErrorNewLabel)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)

set_option Elab.async false

sym_walk w1179 := run code jt [8144] 8118 (handlerS [] [] [] [])
sym_walk w1186 := run code jt [7658] 8144 (handlerS [] [] [] [])

@[expose] public section

/-- **`w1179`'s leaf** (8144): the error's bytes `9` on copied from region `0`'s `472` to `760`;
RAX, RCX and RSP kept. -/
theorem w1179_leaf : copiesAt w1179.S0.mem 0 760 95 472 = true ∧
    writesWithin w1179.S0 [(0, 760, 855)] = true ∧ frameFree true [] [(0, 760, 855)] = true ∧
    w1179.S0.reg .rax = some (.reg .rax) ∧ w1179.S0.reg .rcx = some (.reg .rcx) ∧
    w1179.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- **`w1186`'s leaf** (7658): the result's first word from RAX, its byte `8` from CL, its bytes
`9` on from region `0`'s `760`. -/
theorem w1186_leaf : (∀ i < 8, findWrite 1 (0 + i) w1186.S0.mem = some (.reg .rax, i)) ∧
    findWrite 1 8 w1186.S0.mem = some (.un .trunc .W8 (.reg .rcx), 0) ∧
    copiesAt w1186.S0.mem 1 9 95 760 = true ∧ writesWithin w1186.S0 [(1, 0, 104)] = true ∧
    w1186.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The low byte of a truncation to 8 bits. -/
theorem byteOf_trunc8 (x : BitVec 64) : Sym.byteOf (UnOp.apply .trunc .W8 x) 0 = Sym.byteOf x 0 := by
  apply UInt8.toNat_inj.mp
  simp [Sym.byteOf, UnOp.apply, low, ext, Width.bits]

/-- The low byte of a zero extension from 8 bits. -/
theorem byteOf_zext8 (x : BitVec 64) : Sym.byteOf (UnOp.apply (.zext .W8) .W32 x) 0 = Sym.byteOf x 0 := by
  apply UInt8.toNat_inj.mp
  simp [Sym.byteOf, UnOp.apply, low, ext, Width.bits]

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- **The error staged**: the `ExecError` at slot `144` of the memory `d0`, at `m` its first word
in `ra`, its byte `8` in `rb`'s low byte, its bytes `9` to `104` at region `0`'s `o`. -/
def ErrStaged (c : Ctx) (d0 : DataMem) (o : Nat) (ra rb : Reg64) (m : MachineData) : Prop :=
  (∀ i < 8, d0.get? (c.slot 144 + BitVec.ofNat 64 i) = some (Sym.byteOf (reg m ra) i)) ∧
    d0.get? (c.slot 144 + BitVec.ofNat 64 8) = some (Sym.byteOf (reg m rb) 0) ∧
    ∀ i < 95, m.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 (o + i)) =
      d0.get? (c.slot 144 + BitVec.ofNat 64 (9 + i))

/-- **A leaf that staged the error** from its environment's memory: `ra` the word at region `0`'s
`152`, `rb` its byte `160` zero-extended, the bytes `161` on copied to `o`. -/
theorem ErrStaged.of_leaf {m m' : MachineData} (h : On c s L m) {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m [] [] ret) S m') {ra rb : Reg64} (hrax : S.reg ra = some (.load 0 152 8))
    (hrcx : S.reg rb = some (.un (.zext .W8) .W32 (.load 0 160 1))) {o : Nat}
    (hcp : copiesAt S.mem 0 o 95 161 = true) (ho : o + 95 ≤ frameBytes) :
    ErrStaged c m.dmem o ra rb m' := by
  set env := c.env m [] [] ret with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb0' : env.base 0 = c.R - 8#64 := Env.base_eq hb0
  have hmap : ∀ j < 104, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (152 + j))).isSome :=
    fun j hj ↦ by
      rw [hb0']
      exact (h.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
        (by have : frameBytes = 2696 := rfl; omega))).1
  have hslot : ∀ j, c.slot 144 + BitVec.ofNat 64 j = env.base 0 + BitVec.ofNat 64 (152 + j) :=
    fun j ↦ by rw [hb0', c.slot_add 144 j]
  have hbyte : ∀ j < 104, ∀ {off n t : Nat}, t < n → n ≤ 8 → off + t = 152 + j →
      m.dmem.get? (c.slot 144 + BitVec.ofNat 64 j) = some (Sym.byteOf (env.load 0 off n) t) := by
    intro j hj off n t ht hn he
    rw [Sym.byteOf_load ht hn, he, hslot]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmap j hj)
    exact hx.trans (by rw [hx]; rfl)
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [show reg m' ra = _ from hm.regs ra _ hrax]
    exact hbyte i (by omega) hi (by decide) rfl
  · rw [show reg m' rb = _ from hm.regs rb _ hrcx]
    show _ = some (Sym.byteOf (UnOp.apply (.zext .W8) .W32 (env.load 0 160 1)) 0)
    rw [byteOf_zext8]
    exact hbyte 8 (by decide) (by decide) (by decide) rfl
  · have := Match.copy_bytes hm hcp hb0 (by omega) (fun j hj ↦ by
      have := hmap (9 + j) (by omega); rwa [show 152 + (9 + j) = 161 + j by omega] at this) i hi
    rw [this, show 161 + i = 152 + (9 + i) by omega, ← hslot]
    rfl

/-- **The error's second staging**: from the loop at `s` with the error staged at `472` (`ra`,
`rb`), a walk from `i` that copies region `0`'s `472` to `760` and keeps `ra`, `rb` reaches `j`
with it staged at `760`, the loop still at `s`, the locals kept. -/
theorem stage_at (hpl : Placed ExecuteMem.code k) {i j : Nat} {S : SState}
    (hw : run code jt [j] i (handlerS [] [] [] []) = some [⟨[], S, .at j⟩]) {ra rb : Reg64}
    (hl : copiesAt S.mem 0 760 95 472 = true ∧
      writesWithin S [(0, 760, 855)] = true ∧ frameFree true [] [(0, 760, 855)] = true ∧
      S.reg ra = some (.reg ra) ∧ S.reg rb = some (.reg rb) ∧ S.reg .rsp = some (.ptr 0 8))
    {st : MachineState} (h : On c s L st.data)
    (hpc : st.pc = Host.addrOf (k + i)) {d0 : DataMem} (hE : ErrStaged c d0 472 ra rb st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧
      On c s L st'.data ∧ KeepsLocals c true st.data st'.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 st.data →
        Step c s0 s eb0 m0 st'.data) ∧ ErrStaged c d0 760 ra rb st'.data) st := by
  set env := c.env st.data [] [] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf : env.WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env (handlerS [] [] [] []) st.data := h.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hcp, hww, hff, hrax, hrcx, hrsp⟩ := hl
  refine walk_then hpl hw hwf ⟨trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨hon', kl, hstep⟩ := h.leaf hwf hm' hrsp hww hff
  have hk : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hwf
  have hs := hm'.sameOutside_within hwf hww
  have hok := h.spills_ok (ex := []) (ret := 0) hff
  obtain ⟨hE0, hE8, hE9⟩ := hE
  refine ⟨hpc', hon', kl, fun hst ↦ hst.then_fixed h hk hs fun p hp ↦
      c.frame_or_name (hok p hp).1.1, ?_, ?_, fun i hi ↦ ?_⟩
  · intro i hi; rw [hE0 i hi, show reg st'.data ra = _ from hm'.regs ra _ hrax]; rfl
  · rw [hE8, show reg st'.data rb = _ from hm'.regs rb _ hrcx]; rfl
  · have hmap : ∀ j < 95, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (472 + j))).isSome :=
      fun j hj ↦ by
        rw [Env.base_eq hb0]
        exact (h.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
          (by have : frameBytes = 2696 := rfl; omega))).1
    rw [Match.copy_bytes hm' hcp hb0 (by decide) hmap i hi, Env.base_eq hb0]
    exact hE9 i hi

/-- **The error's second staging** (`.LExecuteMem_1179`, 8118): from the loop at `s` with the
error staged at `472`, it staged at `760` at 8144, the loop still at `s`, the locals kept. -/
theorem stage_1179 (hpl : Placed ExecuteMem.code k) {st : MachineState} (h : On c s L st.data)
    (hpc : st.pc = Host.addrOf (k + 8118)) {d0 : DataMem}
    (hE : ErrStaged c d0 472 .rax .rcx st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 8144) ∧
      On c s L st'.data ∧ KeepsLocals c true st.data st'.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 st.data →
        Step c s0 s eb0 m0 st'.data) ∧ ErrStaged c d0 760 .rax .rcx st'.data) st :=
  stage_at hpl w1179 w1179_leaf h hpc hE

/-- **The error's exit**: from the loop at `s` with the error of `d0`'s slot `144` (`NewErrAt`,
its fault's tag `t ≠ 5`) staged at `760` (`ra`, `rb`), a walk from `i` that writes the result
from them reaches the error exit (7658) with the error at the result, the loop still at `s`, the
locals kept. -/
theorem exit_at (hpl : Placed ExecuteMem.code k) {i : Nat} {S : SState}
    (hw : run code jt [7658] i (handlerS [] [] [] []) = some [⟨[], S, .at 7658⟩]) {ra rb : Reg64}
    (hl : (∀ i < 8, findWrite 1 (0 + i) S.mem = some (.reg ra, i)) ∧
      findWrite 1 8 S.mem = some (.un .trunc .W8 (.reg rb), 0) ∧
      copiesAt S.mem 1 9 95 760 = true ∧ writesWithin S [(1, 0, 104)] = true ∧
      S.reg .rsp = some (.ptr 0 8))
    {st : MachineState} (h : On c s L st.data)
    (hpc : st.pc = Host.addrOf (k + i)) {d0 : DataMem} (hE : ErrStaged c d0 760 ra rb st.data)
    {f : Nat → Option UInt8} {pc t : Nat} {eb : List Region}
    (hnew : NewErrAt d0 (c.slot 144) f pc eb) (ht : WordAt d0 (c.slot 144 + 24#64) 4 t)
    (h5 : t ≠ 5) (hpcI : c.PcIs pc) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7658) ∧
      On c s L st'.data ∧ KeepsLocals c true st.data st'.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 st.data →
        Step c s0 s eb0 m0 st'.data) ∧ ErrFor c st'.data.dmem eb t) st := by
  set env := c.env st.data [] [] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb1 : env.regions[1]? = some (c.res, walkResBytes) := rfl
  have hwf : env.WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env (handlerS [] [] [] []) st.data := h.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hax, hcx, hcp, hww, hrsp⟩ := hl
  refine walk_then hpl hw hwf ⟨trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨hE0, hE8, hE9⟩ := hE
  have hmap : ∀ j < 95, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (760 + j))).isSome :=
    fun j hj ↦ by
      rw [Env.base_eq hb0]
      exact (h.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
        (by have : frameBytes = 2696 := rfl; omega))).1
  have hres : ∀ i < 104, st'.data.dmem.get? (c.res + BitVec.ofNat 64 i) =
      d0.get? (c.slot 144 + BitVec.ofNat 64 i) := by
    intro i hi
    rcases Nat.lt_or_ge i 8 with h8 | h8
    · have := Match.reg_bytes hm' hb1 (d := 0) (n := 8) (by decide) hax i h8
      rw [Nat.zero_add] at this
      rw [this, hE0 i h8]; rfl
    rcases Nat.lt_or_ge i 9 with h9 | h9
    · have hi8 : i = 8 := by omega
      subst hi8
      rw [hm'.mem 1 c.res walkResBytes hb1 8 (by decide), hE8]
      unfold memByte
      rw [hcx]
      show some (Sym.byteOf (UnOp.apply .trunc .W8 (env.regs rb)) 0) = _
      rw [byteOf_trunc8]; rfl
    · have := Match.copy_bytes hm' hcp hb1 (by decide) hmap (i - 9) (by omega)
      rw [show 9 + (i - 9) = i by omega] at this
      rw [this, Env.base_eq hb0]
      exact (hE9 (i - 9) (by omega)).trans (by rw [show 9 + (i - 9) = i by omega])
  obtain ⟨hon', kl, hlift, herr⟩ := h.err_exit hm' hrsp hww hnew ht h5 hpcI hres
  exact ⟨hpc', hon', kl, hlift, herr⟩

/-- **The error's exit** (`.LExecuteMem_1186`, 8144): from the loop at `s` with the error of
`d0`'s slot `144` (`NewErrAt`, its fault's tag `t ≠ 5`) staged at `760`, the error exit (7658)
with the error at the result, the loop still at `s`, the locals kept. -/
theorem exit_1186 (hpl : Placed ExecuteMem.code k) {st : MachineState} (h : On c s L st.data)
    (hpc : st.pc = Host.addrOf (k + 8144)) {d0 : DataMem}
    (hE : ErrStaged c d0 760 .rax .rcx st.data)
    {f : Nat → Option UInt8} {pc t : Nat} {eb : List Region}
    (hnew : NewErrAt d0 (c.slot 144) f pc eb) (ht : WordAt d0 (c.slot 144 + 24#64) 4 t)
    (h5 : t ≠ 5) (hpcI : c.PcIs pc) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7658) ∧
      On c s L st'.data ∧ KeepsLocals c true st.data st'.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 st.data →
        Step c s0 s eb0 m0 st'.data) ∧ ErrFor c st'.data.dmem eb t) st :=
  exit_at hpl w1186 w1186_leaf h hpc hE hnew ht h5 hpcI

/-- `ExecError::new`'s `Ok` niche: the result's first word at slot `o` is `2^64 - 1`. -/
def okAt (o : Nat) : SBool := .cmp .eq .W64 (.load 0 (o + 8) 8) (.lit 18446744073709551615)

/-- Not `ExecError::new`'s `Ok` niche at slot `o`. -/
def nicheAt (o : Nat) : SBool := .not (okAt o)

/-- **A leaf of the walk from `ExecError::new`'s return into slot `o`, to `t`**: at `t` (the error
exit, or where the handler frees blocks it holds before it), slot `o` copied to the result
(`copiesAt`, or `E4.Deref.Modes.copiesAt'` when the error went through a frame buffer whose moves
overlap, as `AllocDyn`'s through slot `752`), frame scratch `lim2` written besides (off the
locals), RSP `R`; or at a directive under the `Ok` niche's condition, in either polarity (`okAt`
taken, or `nicheAt` not taken), which `NewErrAt` rules out. -/
def exitLeafOkAt (t o : Nat) (lim2 : List (Nat × Nat × Nat)) (lf : Leaf) : Bool :=
  (decide (lf.stop = .at t) &&
      (copiesAt lf.S.mem 1 0 104 (o + 8) || E4.Deref.Modes.copiesAt' lf.S.mem 1 0 104 (o + 8)) &&
      writesWithin lf.S ((1, 0, 104) :: lim2) && frameFree true [] lim2 &&
      lf.S.reg .rsp == some (.ptr 0 8)) ||
    ((decide ((okAt o, true) ∈ lf.conds) || decide ((nicheAt o, false) ∈ lf.conds)) &&
      match lf.stop with
      | .at _ => true
      | _ => false)

/-- `exitLeafOkAt` to the error exit (7658). -/
abbrev exitLeafOk (o : Nat) (lim2 : List (Nat × Nat × Nat)) (lf : Leaf) : Bool :=
  exitLeafOkAt 7658 o lim2 lf

omit [Host] in
/-- **A return walk of a single leaf at the error exit** whose leaf copies slot `o` to the result
satisfies `exitLeafOk`. -/
theorem exitLeafOk_exit {o : Nat} {lim2 : List (Nat × Nat × Nat)} {S : SState}
    (h : copiesAt S.mem 1 0 104 (o + 8) = true ∧ writesWithin S ((1, 0, 104) :: lim2) = true ∧
      frameFree true [] lim2 = true ∧ S.reg .rsp = some (.ptr 0 8)) :
    [(⟨[], S, .at 7658⟩ : Leaf)].all (exitLeafOk o lim2) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [List.all_cons, List.all_nil, Bool.and_true, exitLeafOk, exitLeafOkAt, decide_true, h1,
    h2, h3, h4, beq_self_eq_true, Bool.and_self, Bool.true_or, Bool.and_true]

/-- **The error exit after a fault** of the tag `ft`: the error at the result (`ErrFor`), owning
new blocks `eb`, the locals kept since `m0`, the loop in a state `s'` of the call's runtime; or a stop. -/
def FaultPost (c : Ctx) (k : Nat) (s : LS) (L ft : Nat) (m0 : MachineData) (st : MachineState) :
    Prop :=
  (st.pc = Host.addrOf (k + 7658) ∧ KeepsLocals c true m0 st.data ∧
    ∃ (s' : LS) (eb : List Region), On c s' L st.data ∧ Step c s s' eb m0 st.data ∧
      ErrFor c st.data.dmem eb ft ∧ (∀ b ∈ eb, b ∉ s'.blocks) ∧ s'.ks = s.ks ∧ s'.es = s.es) ∨
    FailStop c.Wide st

/-- **The error exit after a fault that owns the blocks `ef`**: `FaultPost`, the error owning these after its own; the loop's blocks as at `s`. -/
def FaultPostO (c : Ctx) (k : Nat) (s : LS) (L ft : Nat) (ef : List Region) (m0 : MachineData) (st : MachineState) :
    Prop :=
  (st.pc = Host.addrOf (k + 7658) ∧ KeepsLocals c true m0 st.data ∧
    ∃ (s' : LS) (eb : List Region), On c s' L st.data ∧ Step c s s' eb m0 st.data ∧
      ErrFor c st.data.dmem (eb ++ ef) ft ∧ (∀ b ∈ eb, b ∉ s'.blocks) ∧ s'.blocks = s.blocks ∧ s'.ks = s.ks ∧ s'.es = s.es) ∨
    FailStop c.Wide st

/-- The program's word at slot `op`, as a walk loads it into RSI. -/
theorem prog_load {m : MachineData} {op : Nat} {r : BitVec 64}
    (hprog : WordAt m.dmem (c.slot op) 8 c.ph.program.toNat) :
    (Sym.load 0 (op + 8) 8).eval (c.env m [] [] r) = c.ph.program := by
  have hb0 : (c.env m [] [] r).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  show (c.env m [] [] r).load 0 (op + 8) 8 = _
  rw [load_of_wordAt (o := op + 8) (Env.base_eq hb0) (by rw [slot_eq c op]; exact hprog)]
  simp

/-- **From `ExecError::new`'s return to the error exit**: from the loop at `s2` (`On`) at `i1`, the
error `NewErrAt` at frame slot `oo` (its fault, of tag `ft`, owning `ef`, its pc the pass's), a walk from the bounds
`bd` (`hbd`, given the loop's state) whose leaves copy slot `oo` to the result, write at most frame
scratch `lim2` besides and jump to `t` (the error exit 7658, or a block that frees what the
handler holds before it), unless the result is `Ok`'s niche (`exitLeafOkAt`), which the error's
capacity below `2^63` rules out. The machine reaches `t` with the loop still at `s2`, the locals
kept, every step to `st2` a step to it, the error at the result, and the frame above `R` off
`lim2` as at `st2`; or a stop. -/
theorem err_tailO (hpl : Placed ExecuteMem.code k) {s2 : LS} {st2 : MachineState}
    (hon2 : On c s2 L st2.data) {i1 oo ft pc : Nat} (hpc2 : st2.pc = Host.addrOf (k + i1))
    (hooF : oo + 8 + 104 ≤ frameBytes) {f : Nat → Option UInt8} {eb ef : List Region}
    (hnew : NewErrAt st2.data.dmem (c.slot oo) f pc eb)
    (hF : FaultOwns st2.data.dmem (c.slot oo + 24#64) ft ef) (hne : ∀ b ∈ eb, ∀ x ∈ ef, b.1 ≠ x.1)
    (hpcI : c.PcIs pc) {bd : List (Sym × Nat)} {lim2 : List (Nat × Nat × Nat)}
    (hbd : ∀ q ∈ bd, (q.1.eval (c.env st2.data [] [] 0)).toNat < q.2)
    {cuts : List Nat} {lv : List Leaf}
    (hw2 : run ExecuteMem.code jt cuts i1 (handlerS [] [] [] [] [] [] bd) = some lv)
    {t : Nat} (hlv : lv.all (exitLeafOkAt t oo lim2) = true) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + t) ∧
      On c s2 L st.data ∧ KeepsLocals c true st2.data st.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s2 eb0 m0 st2.data →
        Step c s0 s2 eb0 m0 st.data) ∧ ErrFor c st.data.dmem (eb ++ ef) ft ∧
      ∀ p, InRange c.R walkFrame p → ¬ limW (c.env st2.data [] [] 0) lim2 p →
        st.data.dmem.get? p = st2.data.dmem.get? p) ∨ FailStop c.Wide st) st2 := by
  have hfb : frameBytes = 2696 := rfl
  set env2 := c.env st2.data [] [] 0 with henv2
  have hb0₂ : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb1₂ : env2.regions[1]? = some (c.res, walkResBytes) := rfl
  have hwf2 : env2.WFRo := hon2.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match env2 (handlerS [] [] [] [] [] [] bd) st2.data :=
    hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil) hbd
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
  have hok : ∀ lf ∈ lv, exitLeafOkAt t oo lim2 lf = true := fun lf hlf ↦
    List.all_eq_true.mp hlv lf hlf
  refine walk_cases hpl hw2 hwf2 (fun lf hlf ↦ ?_) hpc2 hm2 fun lf hlf st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_
  · have h := hok lf hlf
    simp only [exitLeafOkAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩ | ⟨-, h⟩
    · rw [hs]; trivial
    · revert h; cases lf.stop <;> simp [Stop.RetOk]
  have h := hok lf hlf
  simp only [exitLeafOkAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hs, hcopy⟩, hww3⟩, hff3⟩, hrsp3⟩ | ⟨hc, -⟩
  rotate_left
  · -- `ExecError::new`'s `Ok` niche, which its error's capacity below `2^63` rules out.
    exfalso
    obtain ⟨cap, ptr, hcap, hcap63, -⟩ := id hnew
    have hload : env2.load 0 (oo + 8) 8 = BitVec.ofNat 64 cap :=
      load_of_wordAt (o := oo + 8) (Env.base_eq hb0₂) (by rw [slot_eq c oo]; exact hcap)
    have h1 : (okAt oo).eval env2 = true := by
      rcases hc with hc | hc
      · exact mem_of_allOf hc3 hc
      · have := mem_of_allOf hc3 hc
        simp only [nicheAt, SBool.eval, Bool.not_eq_false'] at this
        exact this
    simp only [okAt, SBool.eval, CmpOp.apply, low_W64, Sym.eval] at h1
    rw [show env2.load 0 (oo + 8) 8 = _ from hload] at h1
    have h2 := congrArg BitVec.toNat (beq_iff_eq.mp h1)
    simp only [BitVec.toNat_ofNat, Width.bits] at h2
    omega
  rw [hs] at hpc3
  refine .done _ (.inl ⟨hpc3, ?_⟩)
  -- At `t`: the result written, the locals kept, the loop's state the call's.
  have hmap : ∀ i < 104,
      (env2.mem0.get? (env2.base 0 + BitVec.ofNat 64 (oo + 8 + i))).isSome := fun i hi ↦ by
    rw [Env.base_eq hb0₂]
    exact (hon2.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
      (by omega))).1
  have hres : ∀ i < 104, st3.data.dmem.get? (c.res + BitVec.ofNat 64 i) =
      st2.data.dmem.get? (c.slot oo + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := hcopy.elim (fun h ↦ Match.copy_bytes hm3 h hb1₂ (by decide) hmap i hi)
      (fun h ↦ Match.copy_bytes' hm3 h hb1₂ (by decide) hmap i hi)
    rw [Nat.zero_add] at this
    rw [this, c.slot_add oo i, Nat.add_assoc, Env.base_eq hb0₂]
    rfl
  obtain ⟨hon3, kl3, hlift, herr⟩ := On.err_exit_own hon2 hm3 hrsp3 hww3 hff3 hnew hF hne hpcI hres
  -- The frame above `R` off `lim2`: the leaf's other writes are the result's, apart from it.
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (limW env2 ((1, 0, 104) :: lim2)) :=
    hm3.sameOutside_within hwf2 hww3
  refine ⟨hon3, kl3, hlift, herr, fun p hp hnl ↦ hs3 p fun hw ↦ ?_⟩
  rcases limW_cons hw with ⟨q, hq, b, sz, hb, h1, h2⟩ | hw
  · rw [List.mem_singleton.mp hq] at hb h1 h2
    have hb' : (c.res, walkResBytes) = (b, sz) := Option.some.inj (hb1₂.symm.trans hb)
    have hbr : b = c.res := (congrArg Prod.fst hb').symm
    rw [hbr] at h1 h2
    have hnwR : NoWrap c.res walkResBytes :=
      hon2.fixed_noWrap (r := (c.res, walkResBytes)) (by simp [Ctx.fixedRegs])
    have hfr : InRange (c.R - 8#64) frameBytes p := by
      have hnw := hon2.frame_noWrap
      have hW : walkFrame = 2688 := rfl
      unfold NoWrap at hnw
      have hR8 : (c.R - 8#64).toNat + 8 = c.R.toNat := by
        have e : c.R - 8#64 + 8#64 = c.R := BitVec.sub_add_cancel _ _
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      rw [inRange_iff (by omega)] at hp
      rw [inRange_iff (by omega)]; omega
    refine hon2.res_not_frame (p := p) ?_ hfr
    have hnwR' := hnwR
    unfold NoWrap at hnwR'
    rw [inRange_iff hnwR']
    have : walkResBytes = 104 := rfl
    simp only at h1 h2
    omega
  · exact hnl hw

/-- **`err_tailO`** for a fault that owns nothing (its tag not `Stop`'s `5`). -/
theorem err_tailF (hpl : Placed ExecuteMem.code k) {s2 : LS} {st2 : MachineState}
    (hon2 : On c s2 L st2.data) {i1 oo ft pc : Nat} (hpc2 : st2.pc = Host.addrOf (k + i1))
    (hooF : oo + 8 + 104 ≤ frameBytes) {f : Nat → Option UInt8} {eb : List Region}
    (hnew : NewErrAt st2.data.dmem (c.slot oo) f pc eb)
    (htag2 : WordAt st2.data.dmem (c.slot oo + 24#64) 4 ft) (hft5 : ft ≠ 5)
    (hpcI : c.PcIs pc) {bd : List (Sym × Nat)} {lim2 : List (Nat × Nat × Nat)}
    (hbd : ∀ q ∈ bd, (q.1.eval (c.env st2.data [] [] 0)).toNat < q.2)
    {cuts : List Nat} {lv : List Leaf}
    (hw2 : run ExecuteMem.code jt cuts i1 (handlerS [] [] [] [] [] [] bd) = some lv)
    {t : Nat} (hlv : lv.all (exitLeafOkAt t oo lim2) = true) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + t) ∧
      On c s2 L st.data ∧ KeepsLocals c true st2.data st.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s2 eb0 m0 st2.data →
        Step c s0 s2 eb0 m0 st.data) ∧ ErrFor c st.data.dmem eb ft ∧
      ∀ p, InRange c.R walkFrame p → ¬ limW (c.env st2.data [] [] 0) lim2 p →
        st.data.dmem.get? p = st2.data.dmem.get? p) ∨ FailStop c.Wide st) st2 := by
  have := err_tailO hpl hon2 hpc2 hooF hnew ⟨htag2, .inl ⟨hft5, rfl⟩⟩ (fun _ _ _ h ↦ absurd h List.not_mem_nil) hpcI hbd hw2 hlv
  simpa only [List.append_nil] using this

/-- **`err_tailF` without the frame**: from `ExecError::new`'s return to `t`, the error at the
result (see `err_tailF`). -/
theorem err_tailG (hpl : Placed ExecuteMem.code k) {s2 : LS} {st2 : MachineState}
    (hon2 : On c s2 L st2.data) {i1 oo ft pc : Nat} (hpc2 : st2.pc = Host.addrOf (k + i1))
    (hooF : oo + 8 + 104 ≤ frameBytes) {f : Nat → Option UInt8} {eb : List Region}
    (hnew : NewErrAt st2.data.dmem (c.slot oo) f pc eb)
    (htag2 : WordAt st2.data.dmem (c.slot oo + 24#64) 4 ft) (hft5 : ft ≠ 5)
    (hpcI : c.PcIs pc) {bd : List (Sym × Nat)} {lim2 : List (Nat × Nat × Nat)}
    (hbd : ∀ q ∈ bd, (q.1.eval (c.env st2.data [] [] 0)).toNat < q.2)
    {cuts : List Nat} {lv : List Leaf}
    (hw2 : run ExecuteMem.code jt cuts i1 (handlerS [] [] [] [] [] [] bd) = some lv)
    {t : Nat} (hlv : lv.all (exitLeafOkAt t oo lim2) = true) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + t) ∧
      On c s2 L st.data ∧ KeepsLocals c true st2.data st.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s2 eb0 m0 st2.data →
        Step c s0 s2 eb0 m0 st.data) ∧ ErrFor c st.data.dmem eb ft) ∨ FailStop c.Wide st) st2 :=
  (err_tailF hpl hon2 hpc2 hooF hnew htag2 hft5 hpcI hbd hw2 hlv).mono fun _ h ↦
    h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **A fault in frame slot `of`, `ExecError::new` into frame slot `oo`, then the error exit**: from
the loop at `s` (`On`) at `i0`, a walk from `handlerS [] [] [] []` to the call of `ExecError::new`
(`h1`: the program `rs`; its writes in `lim`, off the locals), the fault, of tag `ft`, at
slot `of` at the call (`hfl`: the walk wrote it, or a callee did before), owning the live blocks `ef`, none of the loop's, the pass's pc in
EDX (`hdx`), then from its return `i1` a walk from the bounds `bd` (`hbd`, given the loop's state)
whose leaves copy slot `oo` to the result, write at most frame scratch `lim2` besides and jump to
the error exit (7658), unless the result is `Ok`'s niche (`exitLeafOk`), which the error's capacity
below `2^63` rules out. The machine reaches the error exit with the locals kept and the loop in a
state of the call's runtime, the error at the result, its blocks new, and the fault's; or a stop (`FaultPostO`). -/
theorem fault_exitO (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 : Nat} {S1 : SState} {lim : List (Nat × Nat × Nat)} {rs : Sym}
    {ft i1 oo of : Nat} {ef : List Region}
    (hoo : frameFree true [] [(0, oo + 8, oo + 8 + 104)] = true) (hooF : oo + 8 + 104 ≤ frameBytes)
    (hof : of + 8 + 72 ≤ frameBytes)
    (hap : oo + 104 ≤ of ∨ of + 72 ≤ oo)
    (hw1 : run ExecuteMem.code jt [] i0 (handlerS [] [] [] []) =
      some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.reg .rdi = some (.ptr 0 ((oo + 8 : Nat) : Int)) ∧
      S1.reg .rcx = some (.ptr 0 ((of + 8 : Nat) : Int)) ∧
      S1.reg .rsi = some rs ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 lim = true ∧ frameFree true [] lim = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (hrs : rs.eval (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) = c.ph.program)
    (hfl : ∀ m1 : MachineData, Match (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) S1 m1 →
      FaultOwns m1.dmem (c.slot of) ft ef)
    (hef : ∀ b ∈ ef, b ∈ s.σ.live ∧ b ∉ s.blocks ∧ 0 < b.2) {bd : List (Sym × Nat)} {lim2 : List (Nat × Nat × Nat)}
    (hbd : ∀ {s' : LS} {m : MachineData}, On c s' L m →
      ∀ q ∈ bd, (q.1.eval (c.env m [] [] 0)).toNat < q.2)
    {cuts : List Nat} {lv : List Leaf}
    (hw2 : run ExecuteMem.code jt cuts i1 (handlerS [] [] [] [] [] [] bd) = some lv)
    (hlv : lv.all (exitLeafOk oo lim2) = true)
    (hdx : ∀ m1 : MachineData, Match (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) S1 m1 →
      c.PcIs (SegWalk.u32Arg m1 .rdx)) :
    Eventually (step1 Host.exe) (FaultPostO c k s L ft ef st0.data) st0 := by
  have hnw := hon0.frame_noWrap
  set env := c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf : env.WFRo := hon0.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env (handlerS [] [] [] []) st0.data :=
    hon0.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (slot_eq c o)
  obtain ⟨hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩ := h1
  refine walk_then hpl hw1 hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  -- At `ExecError::new`'s call.
  have hk1 : Kept st0.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside st0.data.dmem st1.data.dmem (limW env lim) :=
    hm1.sameOutside_within hwf hww1
  have hok1 := hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec) hff1
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    exact (eval_ptr hb0 0).trans (by simp)
  have hdf1 : st1.data.df = false := hm1.df.trans hon0.df
  have hrdi : reg st1.data .rdi = c.slot oo := (hm1.regs .rdi _ hrdi1).trans (hslot oo)
  have hrcx : reg st1.data .rcx = c.slot of := (hm1.regs .rcx _ hrcx1).trans (hslot of)
  have hrsi : reg st1.data .rsi = c.ph.program := (hm1.regs .rsi _ hrsi1).trans hrs
  have P := hon0.errNewPre hrsp hdf1 hk1 hs1 (fun p hp ↦ ⟨(hok1 p hp).1.1, (hok1 p hp).1.2.1⟩)
    (oo := oo) (of := of) hrdi hooF hrcx hof hap hrsi
  refine ((hS.part s.σ).at _).leaf (env := env) hpc1 P (fun st2 hpc2 hrsp2 hpost ↦ ?_)
    fun st' h ↦ .done _ (.inr (h.imp (hon0.wide hk1 hs1 (fun p hp ↦ (hok1 p hp).1.2.1) hrsi)))
  -- Back from `ExecError::new`: the loop's state with the runtime's new state.
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hout : ∀ p, InRange (reg st1.data .rdi) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
    intro p hp
    rw [hrdi] at hp
    have hl := limW_of_slot (env := env) hb0 hnw (o := oo) (n := errBytes) hooF (by decide) hp
    have hok := (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec)
      (lim := [(0, oo + 8, oo + 8 + 104)]) (hl := true) hoo p hl).1
    have hf : InRange (c.R - 8#64) frameBytes p := by
      obtain ⟨h1, h2⟩ := slot_range hnw (o := oo) (n := errBytes) hooF (by decide) hp
      have hnw' := hnw
      unfold NoWrap at hnw'
      rw [inRange_iff hnw']
      have : frameBytes = 2696 := rfl
      have : errBytes = 104 := rfl
      omega
    exact ⟨hf, hok.2⟩
  obtain ⟨σ', tb', eb, hon2, hstep2, hnew, hfresh, hkeep2⟩ :=
    hon0.of_errNew hrsp hdf1 hk1 hs1 (fun p hp ↦ (hok1 p hp).1) hout hpost hrsp2' hbaby
  set s2 : LS := { s with σ := σ', tb := tb' } with hs2
  -- The locals, so far.
  have kl1 : KeepsLocals c true st0.data st1.data := fun p hp ↦ hs1 p fun hw ↦ (hok1 p hw).2 hp
  have kl2 : KeepsLocals c true st1.data st2.data := fun p hp ↦
    hkeep2 p (local_inFrame hnw hp) fun hin ↦ by
      rw [hrdi] at hin
      have hl := limW_of_slot (env := env) hb0 hnw (o := oo) (n := errBytes) hooF
        (by decide) hin
      exact (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec)
        (lim := [(0, oo + 8, oo + 8 + 104)]) (hl := true) hoo p hl).2 hp
  -- The fault at slot `of`, which `ExecError::new` copies.
  have hfl2 : FaultOwns st2.data.dmem (c.slot oo + 24#64) ft ef := (hfl st1.data hm1).of_copy fun i hi ↦ by
    obtain ⟨-, -, -, -, -, -, hf, -⟩ := hnew
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hrdi]
    exact (hf i hi).trans (by rw [hrcx])
  -- The error's block is new, the fault's live before.
  have hne : ∀ b ∈ eb, ∀ x ∈ ef, b.1 ≠ x.1 := fun b hb x hx he ↦ by
    obtain ⟨hxl, hxb, hxp⟩ := hef x hx
    rcases hstep2.handed b (by simp [hb]) with h | h
    · exact hfresh b hb h
    · rw [he] at h
      exact Step.not_handed hon0 hxl hxb hxp h (NewErrAt.pos hnew b hb)
  -- Back at `i1`: the walk to the error exit.
  rw [hrdi] at hnew
  refine (err_tailO hpl hon2 hpc2 hooF hnew hfl2 hne (hdx _ hm1) (hbd hon2) hw2 hlv).mono ?_
  rintro st3 (⟨hpc3, hon3, kl3, hlift, herr, -⟩ | hstop)
  · exact .inl ⟨hpc3, kl1.trans (kl2.trans kl3), s2, eb, hon3, hlift hstep2, herr, hfresh, rfl, rfl, rfl⟩
  · exact .inr hstop

/-- **`fault_exitO`** for a fault that owns nothing (its tag not `Stop`'s `5`), to `FaultPost`. -/
theorem fault_exitT (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 : Nat} {S1 : SState} {lim : List (Nat × Nat × Nat)} {rs : Sym}
    {ft i1 oo of : Nat}
    (hoo : frameFree true [] [(0, oo + 8, oo + 8 + 104)] = true) (hooF : oo + 8 + 104 ≤ frameBytes)
    (hof : of + 8 + 72 ≤ frameBytes)
    (hap : oo + 104 ≤ of ∨ of + 72 ≤ oo)
    (hw1 : run ExecuteMem.code jt [] i0 (handlerS [] [] [] []) =
      some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.reg .rdi = some (.ptr 0 ((oo + 8 : Nat) : Int)) ∧
      S1.reg .rcx = some (.ptr 0 ((of + 8 : Nat) : Int)) ∧
      S1.reg .rsi = some rs ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 lim = true ∧ frameFree true [] lim = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (hrs : rs.eval (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) = c.ph.program)
    (htag : ∀ m1 : MachineData, Match (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) S1 m1 →
      WordAt m1.dmem (c.slot of) 4 ft)
    (hft5 : ft ≠ 5) {bd : List (Sym × Nat)} {lim2 : List (Nat × Nat × Nat)}
    (hbd : ∀ {s' : LS} {m : MachineData}, On c s' L m →
      ∀ q ∈ bd, (q.1.eval (c.env m [] [] 0)).toNat < q.2)
    {cuts : List Nat} {lv : List Leaf}
    (hw2 : run ExecuteMem.code jt cuts i1 (handlerS [] [] [] [] [] [] bd) = some lv)
    (hlv : lv.all (exitLeafOk oo lim2) = true)
    (hdx : ∀ m1 : MachineData, Match (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) S1 m1 →
      c.PcIs (SegWalk.u32Arg m1 .rdx)) :
    Eventually (step1 Host.exe) (FaultPost c k s L ft st0.data) st0 :=
  (fault_exitO hpl hS hbaby hoo hooF hof hap hw1 h1 hon0 hpc hrs (fun m1 hm1 ↦ ⟨htag m1 hm1, .inl ⟨hft5, rfl⟩⟩)
    (fun _ h ↦ absurd h List.not_mem_nil) hbd hw2 hlv hdx).mono fun _ h ↦
      h.imp_left fun ⟨h1, h2, s', eb, h3, h4, h5, h6, _, h7⟩ ↦
        ⟨h1, h2, s', eb, h3, h4, by rwa [List.append_nil] at h5, h6, h7⟩

/-- **A fault, `ExecError::new` into frame slot `oo` with the fault at slot `of`, then the error
exit**: `fault_exitT` with the fault's tag `tv` (of value `ft`) written by the walk to the call. -/
theorem fault_exitG (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 : Nat} {S1 : SState} {lim : List (Nat × Nat × Nat)} {tv rs : Sym}
    {ft i1 oo of : Nat}
    (hoo : frameFree true [] [(0, oo + 8, oo + 8 + 104)] = true) (hooF : oo + 8 + 104 ≤ frameBytes)
    (hof : of + 8 + 72 ≤ frameBytes)
    (hap : oo + 104 ≤ of ∨ of + 72 ≤ oo)
    (hw1 : run ExecuteMem.code jt [] i0 (handlerS [] [] [] []) =
      some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.reg .rdi = some (.ptr 0 ((oo + 8 : Nat) : Int)) ∧
      S1.reg .rcx = some (.ptr 0 ((of + 8 : Nat) : Int)) ∧
      S1.reg .rsi = some rs ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 lim = true ∧ frameFree true [] lim = true ∧
      (List.range 4).all (fun t ↦ findWrite 0 (of + 8 + t) S1.mem == some (tv, t)) = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (hrs : rs.eval (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) = c.ph.program)
    (htv : ∀ r, tv.eval (c.env st0.data [] [] r) = BitVec.ofNat 64 ft) (hft : ft < 2 ^ 32)
    (hft5 : ft ≠ 5) {bd : List (Sym × Nat)} {lim2 : List (Nat × Nat × Nat)}
    (hbd : ∀ {s' : LS} {m : MachineData}, On c s' L m →
      ∀ q ∈ bd, (q.1.eval (c.env m [] [] 0)).toNat < q.2)
    {cuts : List Nat} {lv : List Leaf}
    (hw2 : run ExecuteMem.code jt cuts i1 (handlerS [] [] [] [] [] [] bd) = some lv)
    (hlv : lv.all (exitLeafOk oo lim2) = true)
    (hdx : ∀ m1 : MachineData, Match (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) S1 m1 →
      c.PcIs (SegWalk.u32Arg m1 .rdx)) :
    Eventually (step1 Host.exe) (FaultPost c k s L ft st0.data) st0 := by
  have hb0 : (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec).regions[0]? =
      some (c.R - 8#64, frameBytes) := rfl
  obtain ⟨hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1, htag⟩ := h1
  refine fault_exitT hpl hS hbaby hoo hooF hof hap hw1 ⟨hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩
    hon0 hpc hrs (fun m1 hm1 ↦ ?_) hft5 hbd hw2 hlv hdx
  -- The fault's tag `ft`, which the walk wrote to slot `of`.
  refine wordAt_of_digits (by omega) fun t ht ↦ ?_
  have e : c.slot of + BitVec.ofNat 64 t = c.R - 8#64 + BitVec.ofNat 64 (of + 8 + t) := by
    rw [c.slot_add of t, Nat.add_assoc]
  have hf : findWrite 0 (of + 8 + t) S1.mem = some (tv, t) := by
    have := List.all_eq_true.mp htag t (List.mem_range.mpr ht)
    simpa using this
  rw [e, hm1.mem 0 _ _ hb0 (of + 8 + t) (by omega)]
  unfold memByte
  have htv' : tv.eval (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) =
      BitVec.ofNat 64 ft := htv _
  rw [hf]
  simp only [htv', Sym.byteOf, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show ft < 2 ^ 64 by omega), Nat.pow_mul]

/-- **`ExecError::new` for `OutOfMemory` into slot `oo`, then the error exit**: `fault_exitG` with
the fault's tag `6` at slot `of`, the return walk from `handlerS [] [] [] []` writing only the
result. -/
theorem oom_exitAt (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {oo of : Nat} (hoo : oo + 8 + errBytes ≤ frameBytes)
    (hof : of + 8 + faultBytes ≤ frameBytes) (hap : oo + errBytes ≤ of ∨ of + faultBytes ≤ oo)
    (hfo : frameFree true [] [(0, oo + 8, oo + 8 + errBytes)] = true)
    {i0 i1 : Nat} {S1 : SState} {rs : Sym}
    (hw1 : run ExecuteMem.code jt [] i0 (handlerS [] [] [] []) =
      some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : (∀ t < 4, findWrite 0 (of + 8 + t) S1.mem = some (.lit 6, t)) ∧
      S1.reg .rdi = some (.ptr 0 ((oo + 8 : Nat) : Int)) ∧
      S1.reg .rcx = some (.ptr 0 ((of + 8 : Nat) : Int)) ∧
      S1.reg .rsi = some rs ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 [(0, 0, 8), (0, of + 8, of + 12)] = true ∧
      frameFree true [] [(0, 0, 8), (0, of + 8, of + 12)] = true)
    {cuts : List Nat} {lv : List Leaf}
    (hw2 : run ExecuteMem.code jt cuts i1 (handlerS [] [] [] []) = some lv)
    (h3 : lv.all (exitLeafOk oo []) = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (hrs : rs.eval (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) = c.ph.program)
    (hdx : ∀ m1 : MachineData, Match (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) S1 m1 →
      c.PcIs (SegWalk.u32Arg m1 .rdx)) :
    Eventually (step1 Host.exe) (FaultPost c k s L 6 st0.data) st0 :=
  have ⟨htag, h1⟩ := h1
  fault_exitG hpl hS hbaby (tv := .lit 6) (ft := 6) hfo hoo hof hap hw1
    ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2,
      List.all_eq_true.mpr fun t ht ↦ by simp [htag t (List.mem_range.mp ht)]⟩
    hon0 hpc hrs (fun _ ↦ rfl) (by decide) (by decide) (bd := [])
    (fun _ _ h ↦ absurd h List.not_mem_nil) hw2 h3 hdx

/-- The `Ok` niche's test after `ExecError::new` into slot `144`. -/
abbrev nicheC : SBool := nicheAt 144

/-- **`ExecError::new` for `OutOfMemory` into slot `144`, then the error exit** (`oom_exitAt`
with the fault at slot `464`), the return walk's two leaves the error exit and the niche. -/
theorem oom_exitG (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 i1 j : Nat} {S1 S3 S4 : SState} {rs : Sym}
    (hw1 : run ExecuteMem.code jt [] i0 (handlerS [] [] [] []) =
      some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
      S1.reg .rdi = some (.ptr 0 152) ∧ S1.reg .rcx = some (.ptr 0 472) ∧
      S1.reg .rsi = some rs ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 [(0, 0, 8), (0, 472, 476)] = true ∧
      frameFree true [] [(0, 0, 8), (0, 472, 476)] = true)
    (hw2 : run ExecuteMem.code jt [7658, j] i1 (handlerS [] [] [] []) =
      some [⟨[(nicheC, true)], S3, .at 7658⟩, ⟨[(nicheC, false)], S4, .at j⟩])
    (h3 : copiesAt S3.mem 1 0 104 152 = true ∧ writesWithin S3 [(1, 0, 104)] = true ∧
      S3.reg .rsp = some (.ptr 0 8))
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (hrs : rs.eval (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) = c.ph.program)
    (hdx : ∀ m1 : MachineData, Match (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) S1 m1 →
      c.PcIs (SegWalk.u32Arg m1 .rdx)) :
    Eventually (step1 Host.exe) (FaultPost c k s L 6 st0.data) st0 := by
  obtain ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩ := h1
  obtain ⟨hc3, hw3, hr3⟩ := h3
  refine oom_exitAt hpl hS hbaby (oo := 144) (of := 464) (by decide) (by decide) (by decide)
    (by decide) hw1 ⟨fun t ht ↦ ?_, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩ hw2 ?_ hon0 hpc hrs hdx
  · rw [hmem1]; interval_cases t <;> rfl
  · have hff : frameFree true [] [] = true := rfl
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    refine ⟨?_, ?_⟩ <;> simp [exitLeafOk, exitLeafOkAt, hc3, hw3, hr3, hff]

/-- **`oom_exitG`, the pc loaded by the walk to the call** (`dxOk`). -/
theorem oom_exit (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 i1 j : Nat} {S1 S3 S4 : SState} {rs : Sym}
    (hw1 : run ExecuteMem.code jt [] i0 (handlerS [] [] [] []) =
      some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
      S1.reg .rdi = some (.ptr 0 152) ∧ S1.reg .rcx = some (.ptr 0 472) ∧
      S1.reg .rsi = some rs ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 [(0, 0, 8), (0, 472, 476)] = true ∧
      frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧ dxOk S1 = true)
    (hw2 : run ExecuteMem.code jt [7658, j] i1 (handlerS [] [] [] []) =
      some [⟨[(nicheC, true)], S3, .at 7658⟩, ⟨[(nicheC, false)], S4, .at j⟩])
    (h3 : copiesAt S3.mem 1 0 104 152 = true ∧ writesWithin S3 [(1, 0, 104)] = true ∧
      S3.reg .rsp = some (.ptr 0 8))
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (hrs : rs.eval (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) = c.ph.program) :
    Eventually (step1 Host.exe) (FaultPost c k s L 6 st0.data) st0 :=
  oom_exitG hpl hS hbaby hw1 ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1⟩ hw2 h3 hon0 hpc hrs fun _ hm ↦ hon0.pcIs_dx hm h1.2.2.2.2.2.2.2

#guard_axioms err_tailG
#guard_axioms err_tailF
#guard_axioms fault_exitT
#guard_axioms fault_exitG
#guard_axioms oom_exitAt
#guard_axioms oom_exit

end

end ProverX64V3Clmul.Execute.WalkMem
