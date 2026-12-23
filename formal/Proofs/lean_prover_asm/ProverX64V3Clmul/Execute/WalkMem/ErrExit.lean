module

public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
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
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec ErrNewPost NewErrAt errBytes faultBytes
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
    (h5 : t ≠ 5) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7658) ∧
      On c s L st'.data ∧ KeepsLocals c true st.data st'.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 st.data →
        Step c s0 s eb0 m0 st'.data) ∧ ErrAt st'.data.dmem c.res eb) st := by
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
  obtain ⟨hon', kl, hlift, herr⟩ := h.err_exit hm' hrsp hww hnew ht h5 hres
  exact ⟨hpc', hon', kl, hlift, herr⟩

/-- **The error's exit** (`.LExecuteMem_1186`, 8144): from the loop at `s` with the error of
`d0`'s slot `144` (`NewErrAt`, its fault's tag `t ≠ 5`) staged at `760`, the error exit (7658)
with the error at the result, the loop still at `s`, the locals kept. -/
theorem exit_1186 (hpl : Placed ExecuteMem.code k) {st : MachineState} (h : On c s L st.data)
    (hpc : st.pc = Host.addrOf (k + 8144)) {d0 : DataMem}
    (hE : ErrStaged c d0 760 .rax .rcx st.data)
    {f : Nat → Option UInt8} {pc t : Nat} {eb : List Region}
    (hnew : NewErrAt d0 (c.slot 144) f pc eb) (ht : WordAt d0 (c.slot 144 + 24#64) 4 t)
    (h5 : t ≠ 5) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7658) ∧
      On c s L st'.data ∧ KeepsLocals c true st.data st'.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 st.data →
        Step c s0 s eb0 m0 st'.data) ∧ ErrAt st'.data.dmem c.res eb) st :=
  exit_at hpl w1186 w1186_leaf h hpc hE hnew ht h5

/-- `ExecError::new`'s `Ok` niche: the result's first word at slot `o` is `2^64 - 1`. -/
def okAt (o : Nat) : SBool := .cmp .eq .W64 (.load 0 (o + 8) 8) (.lit 18446744073709551615)

/-- Not `ExecError::new`'s `Ok` niche at slot `o`. -/
def nicheAt (o : Nat) : SBool := .not (okAt o)

/-- **A leaf after `ExecError::new` into slot `oo`**: at the error exit (7658), the error's 104
bytes copied to the result, RSP `R`; or at a directive under the `Ok` niche's condition, in either
polarity (`okAt` taken, or `nicheAt` not taken), which `NewErrAt` rules out. -/
def errRetLeafAt (oo : Nat) (lf : Leaf) : Bool :=
  (decide (lf.stop = .at 7658) && copiesAt lf.S.mem 1 0 104 (oo + 8) &&
      writesWithin lf.S [(1, 0, 104)] && decide (lf.S.reg .rsp = some (.ptr 0 8))) ||
    ((decide ((okAt oo, true) ∈ lf.conds) || decide ((nicheAt oo, false) ∈ lf.conds)) &&
      match lf.stop with | .at _ => true | _ => false)

/-- **`ExecError::new` for `OutOfMemory` into slot `oo`, then the error exit**: from the loop at
`s` (`On`) at `i0`, a walk from `(handlerS [] [] [] [])` to the call of `ExecError::new` into slot
`oo` with the fault's tag `6` at slot `of` and the program `rs` (`h1`), then from its return `i1` a
walk whose leaves copy slot `oo` to the result and jump to the error exit (7658) unless the result
is `Ok`'s niche (`errRetLeafAt`), which the error's capacity below `2^63` rules out. The machine
reaches the error exit with the locals kept and the loop in a state of the call's runtime, the
error at the result, its blocks new; or a stop. -/
theorem oom_exitAt (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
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
    (h3 : lv.all (errRetLeafAt oo) = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (hrs : rs.eval (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) = c.ph.program) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 7658) ∧
      KeepsLocals c true st0.data st.data ∧ ∃ (s' : LS) (eb : List Region), On c s' L st.data ∧
        Step c s s' eb st0.data st.data ∧ ErrAt st.data.dmem c.res eb ∧
        (∀ b ∈ eb, b ∉ s'.blocks) ∧ s'.ks = s.ks ∧ s'.es = s.es) ∨ AtStop st) st0 := by
  have hnw := hon0.frame_noWrap
  have hF : frameBytes = 2696 := rfl
  have hE : errBytes = 104 := rfl
  have hFa : faultBytes = 72 := rfl
  set env := c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf : env.WFRo := hon0.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env (handlerS [] [] [] []) st0.data := hon0.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (slot_eq c o)
  obtain ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩ := h1
  refine walk_then hpl hw1 hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  -- At `ExecError::new`'s call.
  have hk1 : Kept st0.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside st0.data.dmem st1.data.dmem
      (limW env [(0, 0, 8), (0, of + 8, of + 12)]) :=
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
    (oo := oo) (of := of) hrdi hoo hrcx hof hap hrsi
  refine call_leafS (env := env) hpc1 (hS s.σ) P (fun st2 hpc2 hrsp2 hpost ↦ ?_)
    fun st' h ↦ .done _ (.inr h)
  -- Back from `ExecError::new`: the loop's state with the runtime's new state.
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hout : ∀ p, InRange (reg st1.data .rdi) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
    intro p hp
    rw [hrdi] at hp
    have hl := limW_of_slot (env := env) hb0 hnw (o := oo) (n := errBytes) hoo (by decide) hp
    have hok := (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec)
      (lim := [(0, oo + 8, oo + 8 + errBytes)]) (hl := true) hfo p hl).1
    have hf : InRange (c.R - 8#64) frameBytes p := by
      obtain ⟨h1, h2⟩ := slot_range hnw (o := oo) (n := errBytes) hoo (by decide) hp
      have hnw' := hnw
      unfold NoWrap at hnw'
      rw [inRange_iff hnw']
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
      have hl := limW_of_slot (env := env) hb0 hnw (o := oo) (n := errBytes) hoo (by decide) hin
      exact (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec)
        (lim := [(0, oo + 8, oo + 8 + errBytes)]) (hl := true) hfo p hl).2 hp
  -- The fault's tag `6`, which the walk wrote to slot `of` and `ExecError::new` copied.
  have htag1 : WordAt st1.data.dmem (c.slot of) 4 6 := by
    have hB := hm1.bytesAt_write hb0 (o := of + 8) (n := 4) (by omega) hmem1
    refine wordAt_of_digits (by decide) fun t ht ↦ ?_
    have e : c.slot of + BitVec.ofNat 64 t = c.R - 8#64 + BitVec.ofNat 64 (of + 8) +
        BitVec.ofNat 64 t := by
      rw [c.slot_add of t, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, hB t (by simpa using ht)]
    simp only [List.getElem_map, List.getElem_range]
    interval_cases t <;> rfl
  have htag2 : WordAt st2.data.dmem (c.slot oo + 24#64) 4 6 := by
    obtain ⟨-, -, -, -, -, -, hf, -⟩ := hnew
    have hw := wordAt_copy (d := st1.data.dmem) (d' := st2.data.dmem) (a := c.slot of)
      (a' := c.slot oo + 24#64) (o := 0) (n := 4) (v := 6) (fun i hi ↦ by
        rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← hrdi]
        exact hf i (by omega) |>.trans (by rw [hrcx]))
      (by rw [BitVec.add_zero]; exact htag1)
    rwa [BitVec.add_zero] at hw
  -- Back at `i1`: the walk to the error exit.
  set env2 := c.env st2.data [] [] 0 with henv2
  have hb0₂ : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb1₂ : env2.regions[1]? = some (c.res, walkResBytes) := rfl
  have hwf2 : env2.WFRo := hon2.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match env2 (handlerS [] [] [] []) st2.data := hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨cap, ptr, hcap, hcap63, -⟩ := id hnew
  have hload : env2.load 0 (oo + 8) 8 = BitVec.ofNat 64 cap :=
    load_of_wordAt (o := oo + 8) (Env.base_eq hb0₂) (by rw [slot_eq c oo, ← hrdi]; exact hcap)
  have hat : ∀ lf ∈ lv, ∃ i, lf.stop = .at i := fun lf hlf ↦ by
    have hb := List.all_eq_true.mp h3 lf hlf
    unfold errRetLeafAt at hb
    revert hb
    cases lf.stop <;> simp
  refine walk_cases hpl hw2 hwf2 (fun lf hlf ↦ by obtain ⟨i, hi⟩ := hat lf hlf; rw [hi]; trivial)
    hpc2 hm2 fun lf hlf st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_
  have hb := List.all_eq_true.mp h3 lf hlf
  unfold errRetLeafAt at hb
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨hst, hcopy⟩, hww3⟩, hrsp3⟩ | ⟨hcn, -⟩
  swap
  · -- `ExecError::new`'s `Ok` niche, which its error's capacity below `2^63` rules out.
    exfalso
    have hn : (okAt oo).eval env2 = true := by
      rcases hcn with hcn | hcn
      · exact mem_of_allOf hc3 hcn
      · have h := mem_of_allOf hc3 hcn
        simp only [nicheAt, SBool.eval, Bool.not_eq_false'] at h
        exact h
    have hc : (BitVec.ofNat 64 cap == BitVec.ofNat 64 18446744073709551615) = true := by
      simp only [okAt, SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hn
      rwa [show env2.load 0 (oo + 8) 8 = _ from hload] at hn
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [hst] at hpc3
  refine .done _ (.inl ⟨hpc3, ?_⟩)
  -- 7658: the result written, the locals kept, the loop's state the call's.
  have hmap : ∀ i < 104,
      (env2.mem0.get? (env2.base 0 + BitVec.ofNat 64 (oo + 8 + i))).isSome := fun i hi ↦ by
    rw [Env.base_eq hb0₂]
    exact (hon2.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
      (by omega))).1
  have hres : ∀ i < 104, st3.data.dmem.get? (c.res + BitVec.ofNat 64 i) =
      st2.data.dmem.get? (c.slot oo + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := Match.copy_bytes hm3 hcopy hb1₂ (by decide) hmap i hi
    rw [Nat.zero_add] at this
    rw [this, c.slot_add oo i, Env.base_eq hb0₂]
    rfl
  rw [hrdi] at hnew
  obtain ⟨hon3, kl3, hlift, herr⟩ := hon2.err_exit hm3 hrsp3 hww3 hnew htag2 (by decide) hres
  exact ⟨KeepsLocals.trans kl1 (KeepsLocals.trans kl2 kl3), s2, eb, hon3, hlift hstep2, herr, hfresh,
    rfl, rfl⟩

/-- The `Ok` niche's test after `ExecError::new` into slot `144`. -/
abbrev nicheC : SBool := nicheAt 144

/-- **`ExecError::new` for `OutOfMemory` into slot `144`, then the error exit** (`oom_exitAt`
with the fault at slot `464`), the return walk's two leaves the error exit and the niche. -/
theorem oom_exit (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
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
    (hrs : rs.eval (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) = c.ph.program) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 7658) ∧
      KeepsLocals c true st0.data st.data ∧ ∃ (s' : LS) (eb : List Region), On c s' L st.data ∧
        Step c s s' eb st0.data st.data ∧ ErrAt st.data.dmem c.res eb ∧
        (∀ b ∈ eb, b ∉ s'.blocks) ∧ s'.ks = s.ks ∧ s'.es = s.es) ∨ AtStop st) st0 := by
  obtain ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩ := h1
  obtain ⟨hc3, hw3, hr3⟩ := h3
  refine oom_exitAt hpl hS hbaby (oo := 144) (of := 464) (by decide) (by decide) (by decide)
    (by decide) hw1 ⟨fun t ht ↦ ?_, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩ hw2 ?_ hon0 hpc hrs
  · rw [hmem1]; interval_cases t <;> rfl
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    refine ⟨?_, ?_⟩ <;> simp [errRetLeafAt, hc3, hw3, hr3]

end

end ProverX64V3Clmul.Execute.WalkMem
