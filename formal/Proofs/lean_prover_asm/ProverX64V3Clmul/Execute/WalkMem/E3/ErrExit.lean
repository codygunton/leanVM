module

public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Set.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# B-E3's op handlers: the error exit of `Mem::conflict` and `Mem::spread` (x86-64)

An op handler calls `Mem::conflict` or `Mem::spread` into the `Result<(), ExecError>` at
`144(%rsp)` (region `0`'s `152`). On an error the code stages it: its first word in RAX, its byte
`8` in CL, its bytes `9` to `11` in EDX, its bytes `12` to `104` at `752(%rsp)` (region `0`'s
`760`), directly (after `Mem::spread`, `.LBB484_1177`) or through `464(%rsp)` (after
`Mem::conflict`, then `.LBB484_1176`, cut at directive 8094); `.LBB484_1178` (8113) writes the
result (its bytes `8` to `11` as `CL | EDX << 8`) and goes to the error exit (7658).

- `ErrStagedE d0 o m`: the error at slot `144` of the memory `d0`, staged at `m` with its bytes
  `12` on at region `0`'s `o`.
- `ErrStagedE.of_leaf`: a walk's leaf that staged the error from its environment's memory.
- `stage_8094`: from `ErrStagedE d0 472` at 8094, `ErrStagedE d0 760` at 8113.
- `exit_8113`: from `ErrStagedE d0 760` at 8113, the error exit with the error at the result.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt errBytes)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)

set_option Elab.async false

sym_walk w8094 := run code jt [8113] 8094 Set.sNone
sym_walk w8113 := run code jt [7658] 8113 Set.sNone

@[expose] public section

/-- EDX as the code stages the error's bytes `9` to `11`: `161(%rsp)`'s word, `163(%rsp)`'s byte
`<< 16`. -/
def rdxS : Sym :=
  .bin .or .W32 (.un (.zext .W16) .W32 (.load 0 161 2))
    (.bin .shl .W32 (.un (.zext .W8) .W32 (.load 0 163 1)) (.lit 16))

/-- The result's bytes `8` to `11`: `CL | EDX << 8`. -/
def lowS : Sym :=
  .bin .or .W32 (.un (.zext .W8) .W32 (.reg .rcx)) (.bin .shl .W32 (.reg .rdx) (.lit 8))

/-- **`w8094`'s leaf** (8113): the error's bytes `12` on copied from region `0`'s `472` to `760`;
RAX, RCX, RDX and RSP kept. -/
theorem w8094_leaf : copiesAt w8094.S0.mem 0 760 92 472 = true ∧
    writesWithin w8094.S0 [(0, 760, 852)] = true ∧ frameFree true [] [(0, 760, 852)] = true ∧
    w8094.S0.reg .rax = some (.reg .rax) ∧ w8094.S0.reg .rcx = some (.reg .rcx) ∧
    w8094.S0.reg .rdx = some (.reg .rdx) ∧ w8094.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`w8113`'s leaf** (7658): the result's first word from RAX, its bytes `8` to `11` `lowS`, its
bytes `12` on from region `0`'s `760`. -/
theorem w8113_leaf : (∀ i < 8, findWrite 1 (0 + i) w8113.S0.mem = some (.reg .rax, i)) ∧
    (∀ i < 4, findWrite 1 (8 + i) w8113.S0.mem = some (lowS, i)) ∧
    copiesAt w8113.S0.mem 1 12 92 760 = true ∧ writesWithin w8113.S0 [(1, 0, 104)] = true ∧
    w8113.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-! ## The staged bytes -/

/-- Two bytes of values are equal when their bits are. -/
theorem byteOf_eq_of_getLsbD {x y : BitVec 64} {t u : Nat}
    (h : ∀ j < 8, x.getLsbD (8 * t + j) = y.getLsbD (8 * u + j)) : Sym.byteOf x t = Sym.byteOf y u := by
  unfold Sym.byteOf
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and]
    have := h j hj
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat] at this
    rwa [Nat.add_comm j, Nat.add_comm j]
  · simp [hj]

section
variable [Kraken.Labels] {env : Env}

/-- `lowS`'s byte `0`: CL. -/
theorem byteOf_lowS0 : Sym.byteOf (lowS.eval env) 0 = Sym.byteOf (env.regs .rcx) 0 := by
  apply byteOf_eq_of_getLsbD
  intro j hj
  simp only [lowS, Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask]
  interval_cases j <;> simp

/-- `lowS`'s bytes `1` to `3`: EDX's `0` to `2`. -/
theorem byteOf_lowS {i : Nat} (hi : i < 3) :
    Sym.byteOf (lowS.eval env) (i + 1) = Sym.byteOf (env.regs .rdx) i := by
  apply byteOf_eq_of_getLsbD
  intro j hj
  simp only [lowS, Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask]
  interval_cases i <;> interval_cases j <;> simp

/-- `rdxS`'s bytes: region `0`'s `161`, `162`, `163`. -/
theorem byteOf_rdxS {i : Nat} (hi : i < 3) :
    Sym.byteOf (rdxS.eval env) i = Sym.byteOf (env.load 0 (161 + i) 1) 0 := by
  have e01 : ∀ t < 2, Sym.byteOf (env.load 0 161 2) t = Sym.byteOf (env.load 0 (161 + t) 1) 0 := by
    intro t ht
    rw [byteOf_load ht (by decide), byteOf_load (by decide) (by decide), Nat.add_zero]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [← e01 0 (by decide)]
    apply byteOf_eq_of_getLsbD
    intro j hj
    simp only [rdxS, Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask]
    interval_cases j <;> simp
  · rw [← e01 1 (by decide)]
    apply byteOf_eq_of_getLsbD
    intro j hj
    simp only [rdxS, Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask]
    interval_cases j <;> simp
  · apply byteOf_eq_of_getLsbD
    intro j hj
    simp only [rdxS, Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask]
    interval_cases j <;> simp

end

/-! ## The staged error -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- **The error staged**: the `ExecError` at slot `144` of the memory `d0`, at `m` its first word
in RAX, its byte `8` in CL, its bytes `9` to `11` in EDX, its bytes `12` to `104` at region `0`'s
`o`. -/
def ErrStagedE (c : Ctx) (d0 : DataMem) (o : Nat) (m : MachineData) : Prop :=
  (∀ i < 8, d0.get? (c.slot 144 + BitVec.ofNat 64 i) = some (Sym.byteOf (reg m .rax) i)) ∧
    d0.get? (c.slot 144 + BitVec.ofNat 64 8) = some (Sym.byteOf (reg m .rcx) 0) ∧
    (∀ i < 3, d0.get? (c.slot 144 + BitVec.ofNat 64 (9 + i)) = some (Sym.byteOf (reg m .rdx) i)) ∧
    ∀ i < 92, m.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 (o + i)) =
      d0.get? (c.slot 144 + BitVec.ofNat 64 (12 + i))

/-- **A leaf that staged the error** from its environment's memory: RAX the word at region `0`'s
`152`, RCX its byte `160` zero-extended, RDX `rdxS`, the bytes `164` on copied to `o`. -/
theorem ErrStagedE.of_leaf {m m' : MachineData} (h : On c s L m) {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m [] [] ret) S m') (hrax : S.reg .rax = some (.load 0 152 8))
    (hrcx : S.reg .rcx = some (.un (.zext .W8) .W32 (.load 0 160 1)))
    (hrdx : S.reg .rdx = some rdxS) {o : Nat}
    (hcp : copiesAt S.mem 0 o 92 164 = true) (ho : o + 92 ≤ frameBytes) :
    ErrStagedE c m.dmem o m' := by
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
    rw [byteOf_load ht hn, he, hslot]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmap j hj)
    exact hx.trans (by rw [hx]; rfl)
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [show reg m' .rax = _ from hm.regs .rax _ hrax]
    exact hbyte i (by omega) hi (by decide) rfl
  · rw [show reg m' .rcx = _ from hm.regs .rcx _ hrcx]
    show _ = some (Sym.byteOf (UnOp.apply (.zext .W8) .W32 (env.load 0 160 1)) 0)
    rw [byteOf_zext8]
    exact hbyte 8 (by decide) (by decide) (by decide) rfl
  · rw [show reg m' .rdx = _ from hm.regs .rdx _ hrdx, byteOf_rdxS hi]
    exact hbyte (9 + i) (by omega) (by decide) (by decide) (by omega)
  · have := Match.copy_bytes hm hcp hb0 (by omega) (fun j hj ↦ by
      have := hmap (12 + j) (by omega); rwa [show 152 + (12 + j) = 164 + j by omega] at this) i hi
    rw [this, show 164 + i = 152 + (12 + i) by omega, ← hslot]; rfl

/-- **The conflict's second staging** (8094): from the loop at `s` with the error staged at `472`,
it staged at `760` at 8113, the loop still at `s`, the locals kept. -/
theorem stage_8094 (hpl : Placed ExecuteMem.code k) {st : MachineState} (h : On c s L st.data)
    (hpc : st.pc = Host.addrOf (k + 8094)) {d0 : DataMem} (hE : ErrStagedE c d0 472 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 8113) ∧
      On c s L st'.data ∧ KeepsLocals c true st.data st'.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 st.data →
        Step c s0 s eb0 m0 st'.data) ∧ ErrStagedE c d0 760 st'.data) st := by
  set env := c.env st.data [] [] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf : env.WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env Set.sNone st.data := h.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hcp, hww, hff, hrax, hrcx, hrdx, hrsp⟩ := w8094_leaf
  refine walk_then hpl w8094 hwf ⟨trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨hon', kl, -⟩ := h.leaf hwf hm' hrsp hww hff
  have hk : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hwf
  have hs := hm'.sameOutside_within hwf hww
  have hok := h.spills_ok (ex := []) (ret := 0) hff
  obtain ⟨hE0, hE8, hE9, hE12⟩ := hE
  refine ⟨hpc', hon', kl, fun hst ↦ hst.then_fixed h hk hs fun p hp ↦
      c.frame_or_name (hok p hp).1.1, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hE0 i hi, show reg st'.data .rax = _ from hm'.regs .rax _ hrax]; rfl
  · rw [hE8, show reg st'.data .rcx = _ from hm'.regs .rcx _ hrcx]; rfl
  · rw [hE9 i hi, show reg st'.data .rdx = _ from hm'.regs .rdx _ hrdx]; rfl
  · have hmap : ∀ j < 92, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (472 + j))).isSome :=
      fun j hj ↦ by
        rw [Env.base_eq hb0]
        exact (h.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
          (by have : frameBytes = 2696 := rfl; omega))).1
    rw [Match.copy_bytes hm' hcp hb0 (by decide) hmap i hi, Env.base_eq hb0]
    exact hE12 i hi

/-- **The error's exit** (8113): from the loop at `s` with the error of `d0`'s slot `144`
(`NewErrAt`, its fault's tag `t ≠ 5`) staged at `760`, the error exit (7658) with the error at the
result, the loop still at `s`, the locals kept. -/
theorem exit_8113 (hpl : Placed ExecuteMem.code k) {st : MachineState} (h : On c s L st.data)
    (hpc : st.pc = Host.addrOf (k + 8113)) {d0 : DataMem} (hE : ErrStagedE c d0 760 st.data)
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
  have hm : Match env Set.sNone st.data := h.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hax, hlow, hcp, hww, hrsp⟩ := w8113_leaf
  refine walk_then hpl w8113 hwf ⟨trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨hE0, hE8, hE9, hE12⟩ := hE
  have hmap : ∀ j < 92, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (760 + j))).isSome :=
    fun j hj ↦ by
      rw [Env.base_eq hb0]
      exact (h.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
        (by have : frameBytes = 2696 := rfl; omega))).1
  have hlowB : ∀ i < 4, st'.data.dmem.get? (c.res + BitVec.ofNat 64 (8 + i)) =
      some (Sym.byteOf (lowS.eval env) i) := fun i hi ↦ by
    rw [hm'.mem 1 c.res walkResBytes hb1 (8 + i) (by have : walkResBytes = 104 := rfl; omega)]
    unfold memByte
    rw [hlow i hi]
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
      rw [hlowB 0 (by decide), byteOf_lowS0, hE8]; rfl
    rcases Nat.lt_or_ge i 12 with h12 | h12
    · have e := hlowB (i - 8) (by omega)
      rw [show 8 + (i - 8) = i by omega, show i - 8 = (i - 9) + 1 by omega,
        byteOf_lowS (by omega)] at e
      have e9 := hE9 (i - 9) (by omega)
      rw [show 9 + (i - 9) = i by omega] at e9
      rw [e, e9]; rfl
    · have := Match.copy_bytes hm' hcp hb1 (by decide) hmap (i - 12) (by omega)
      rw [show 12 + (i - 12) = i by omega] at this
      rw [this, Env.base_eq hb0]
      exact (hE12 (i - 12) (by omega)).trans (by rw [show 12 + (i - 12) = i by omega])
  obtain ⟨hon', kl, hlift, herr⟩ := h.err_exit hm' hrsp hww hnew ht h5 hres
  exact ⟨hpc', hon', kl, hlift, herr⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E3
