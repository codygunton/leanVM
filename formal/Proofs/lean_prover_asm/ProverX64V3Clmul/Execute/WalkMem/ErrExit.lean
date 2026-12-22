module

public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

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
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)

set_option Elab.async false

sym_walk w1179 := run code jt [8144] 8118 sNone
sym_walk w1186 := run code jt [7658] 8144 sNone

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
theorem byteOf_trunc8 (x : BitVec 64) : byteOf (UnOp.apply .trunc .W8 x) 0 = byteOf x 0 := by
  apply UInt8.toNat_inj.mp
  simp [byteOf, UnOp.apply, low, ext, Width.bits]
  omega

/-- The low byte of a zero extension from 8 bits. -/
theorem byteOf_zext8 (x : BitVec 64) : byteOf (UnOp.apply (.zext .W8) .W32 x) 0 = byteOf x 0 := by
  apply UInt8.toNat_inj.mp
  simp [byteOf, UnOp.apply, low, ext, Width.bits]
  omega

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- **The error staged**: the `ExecError` at slot `144` of the memory `d0`, at `m` its first word
in RAX, its byte `8` in CL, its bytes `9` to `104` at region `0`'s `o`. -/
def ErrStaged (c : Ctx) (d0 : DataMem) (o : Nat) (m : MachineData) : Prop :=
  (∀ i < 8, d0.get? (c.slot 144 + BitVec.ofNat 64 i) = some (byteOf (reg m .rax) i)) ∧
    d0.get? (c.slot 144 + BitVec.ofNat 64 8) = some (byteOf (reg m .rcx) 0) ∧
    ∀ i < 95, m.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 (o + i)) =
      d0.get? (c.slot 144 + BitVec.ofNat 64 (9 + i))

/-- **A leaf that staged the error** from its environment's memory: RAX the word at region `0`'s
`152`, RCX its byte `160` zero-extended, the bytes `161` on copied to `o`. -/
theorem ErrStaged.of_leaf {m m' : MachineData} (h : On c s L m) {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m [] [] ret) S m') (hrax : S.reg .rax = some (.load 0 152 8))
    (hrcx : S.reg .rcx = some (.un (.zext .W8) .W32 (.load 0 160 1))) {o : Nat}
    (hcp : copiesAt S.mem 0 o 95 161 = true) (ho : o + 95 ≤ frameBytes) :
    ErrStaged c m.dmem o m' := by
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
      m.dmem.get? (c.slot 144 + BitVec.ofNat 64 j) = some (byteOf (env.load 0 off n) t) := by
    intro j hj off n t ht hn he
    rw [byteOf_load ht hn, he, hslot]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmap j hj)
    exact hx.trans (by rw [hx]; rfl)
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [show reg m' .rax = _ from hm.regs .rax _ hrax]
    exact hbyte i (by omega) hi (by decide) rfl
  · rw [show reg m' .rcx = _ from hm.regs .rcx _ hrcx]
    show _ = some (byteOf (UnOp.apply (.zext .W8) .W32 (env.load 0 160 1)) 0)
    rw [byteOf_zext8]
    exact hbyte 8 (by decide) (by decide) (by decide) rfl
  · have := Match.copy_bytes hm hcp hb0 (by omega) (fun j hj ↦ by
      have := hmap (9 + j) (by omega); rwa [show 152 + (9 + j) = 161 + j by omega] at this) i hi
    rw [this, show 161 + i = 152 + (9 + i) by omega, ← hslot]

/-- **The error's second staging** (`.LExecuteMem_1179`, 8118): from the loop at `s` with the
error staged at `472`, it staged at `760` at 8144, the loop still at `s`, the locals kept. -/
theorem stage_1179 (hpl : Placed ExecuteMem.code k) {st : MachineState} (h : On c s L st.data)
    (hpc : st.pc = Host.addrOf (k + 8118)) {d0 : DataMem} (hE : ErrStaged c d0 472 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 8144) ∧
      On c s L st'.data ∧ KeepsLocals c true st.data st'.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 st.data →
        Step c s0 s eb0 m0 st'.data) ∧ ErrStaged c d0 760 st'.data) st := by
  set env := c.env st.data [] [] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf : env.WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env sNone st.data := h.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hcp, hww, hff, hrax, hrcx, hrsp⟩ := w1179_leaf
  refine walk_then hpl w1179 hwf ⟨trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨hon', kl, hstep⟩ := h.leaf hwf hm' hrsp hww hff
  have hk : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hwf
  have hs := hm'.sameOutside_within hwf hww
  have hok := h.spills_ok (ex := []) (ret := 0) hff
  obtain ⟨hE0, hE8, hE9⟩ := hE
  refine ⟨hpc', hon', kl, fun hst ↦ hst.then_fixed h hk hs fun p hp ↦
      c.frame_or_name (hok p hp).1.1, ?_, ?_, fun i hi ↦ ?_⟩
  · intro i hi; rw [hE0 i hi, show reg st'.data .rax = _ from hm'.regs .rax _ hrax]; rfl
  · rw [hE8, show reg st'.data .rcx = _ from hm'.regs .rcx _ hrcx]; rfl
  · have hmap : ∀ j < 95, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (472 + j))).isSome :=
      fun j hj ↦ by
        rw [Env.base_eq hb0]
        exact (h.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
          (by have : frameBytes = 2696 := rfl; omega))).1
    rw [Match.copy_bytes hm' hcp hb0 (by decide) hmap i hi, Env.base_eq hb0]
    exact hE9 i hi

/-- **The error's exit** (`.LExecuteMem_1186`, 8144): from the loop at `s` with the error of
`d0`'s slot `144` (`NewErrAt`, its fault's tag `t ≠ 5`) staged at `760`, the error exit (7658)
with the error at the result, the loop still at `s`, the locals kept. -/
theorem exit_1186 (hpl : Placed ExecuteMem.code k) {st : MachineState} (h : On c s L st.data)
    (hpc : st.pc = Host.addrOf (k + 8144)) {d0 : DataMem} (hE : ErrStaged c d0 760 st.data)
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
  have hm : Match env sNone st.data := h.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hax, hcx, hcp, hww, hrsp⟩ := w1186_leaf
  refine walk_then hpl w1186 hwf ⟨trivial, trivial⟩ hpc hm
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
      show some (byteOf (UnOp.apply .trunc .W8 (env.regs .rcx)) 0) = _
      rw [byteOf_trunc8]; rfl
    · have := Match.copy_bytes hm' hcp hb1 (by decide) hmap (i - 9) (by omega)
      rw [show 9 + (i - 9) = i by omega] at this
      rw [this, Env.base_eq hb0, hE9 (i - 9) (by omega), show 9 + (i - 9) = i by omega]
  obtain ⟨hon', kl, hlift, herr⟩ := h.err_exit hm' hrsp hww hnew ht h5 hres
  exact ⟨hpc', hon', kl, hlift, herr⟩

end

end ProverX64V3Clmul.Execute.WalkMem
