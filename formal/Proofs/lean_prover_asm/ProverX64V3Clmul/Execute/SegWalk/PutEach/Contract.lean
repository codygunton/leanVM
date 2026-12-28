module

public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop
public import ProverX64V3Clmul.Runtime.Ghost.Cfg
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract

/-!
# The contract shape of `walk::<Segment>`'s bit and limb handlers (x86-64)

`Log2Ceil`, `BitDecompose`, `BitDecomposeExp`, `WindowsExp`, `DigitDecomposeExp` and `FieldLimbs`
share their exits and the shape of their contracts (`HSpec`): from the handler's entry, either

- the hint loop's next hint (directive 250, `.LBB520_30`), the model's machine `s'` after the hint
  (`HandlerNext`), or
- an error exit, `.LBB520_1586` (9580, an `ExecError` made by the shared `ExecError::new` call at
  10164 for a fault of `run_at`, `heap_base` or `bounded_dlog`) or `.LBB520_1550` (9593, the
  value's cell past `MAX_CELLS`), the error stored at `192(%rsp)` with its fault's tag
  (`ErrStored`), the model faulting, the machine some `s'` with `c.s`'s rows (`observe` or `over`
  may have changed it before the fault), and at 9593 the registers the exit copies from
  (`ErrRegs9593`), or
- a stop entry: a callee's, or a panic on the hint's shape (`nbits > 192`, a window past bit 192,
  `len` not in `1..=3`).

The hint's `BitsDest` is two `u32`s, its tag (`0` stack, `1` heap) and its offset (`BitsAt`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutEach

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Fault)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **A `BitsDest` at `a`**: its tag (`0` stack, `1` heap) and its offset, `u32`s. -/
def BitsAt (d : DataMem) (a : BitVec 64) : LeanVM.Prover.Exec.BitsDest → Prop
  | .stack base => WordAt d a 4 0 ∧ WordAt d (a + 4#64) 4 base
  | .heap ptr => WordAt d a 4 1 ∧ WordAt d (a + 4#64) 4 ptr

/-- What a handler writes in its frame: a callee's return slot (`R - 8`) and the ranges `rs`,
offsets from `R`. -/
def frameW (c : HCtx) (rs : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64) 8 p ∨ ∃ r ∈ rs, InRange (c.R + BitVec.ofNat 64 r.1) r.2 p

/-- The register the handlers keep: R15, `free`'s GOT entry, which the walk loads once. RBX, RBP
and R12 to R14 are their scratch, which the hint loop does not read after a hint. -/
def kept : List Reg64 := [.r15]

/-- The handlers' error exits: `.LBB520_1586`, `.LBB520_1550`, and `BitDecomposeExp`'s and
`DigitDecomposeExp`'s `.LBB520_1611` (10190) and `.LBB520_1615` (10233). -/
def errExits : List Nat := [9580, 9593, 10190, 10233]

/-- The registers the error exit `.LBB520_1550` (9593) copies the error's first 12 bytes from:
RAX the error's word at `192(%rsp)`, EBX its `u32` at `200(%rsp)` (`Op.ErrExitRegs`'s 9593 over
the handler's context). `.LBB520_1586` (9580) copies all of it from the frame. -/
def ErrRegs9593 (c : HCtx) (m : MachineData) : Prop :=
  WordAt m.dmem (c.R + 192#64) 8 (reg m .rax).toNat ∧
    WordAt m.dmem (c.R + 200#64) 4 ((reg m .rbx).setWidth 32).toNat

/-- **A bit or limb handler's contract**, its code placed at `k`, entered at directive `entry`, under the run `ρ`,
writing `fw` in its frame, the model's result `res` from `c.s`: the next hint with `res = .ok s'`;
an error exit with `res` a fault, the machine `s'` at the fault (its rows `c.s`'s), the error
stored with its fault's tag, and at 9593 the registers the exit copies from; or a stop entry. -/
def HSpec [Host] (ρ : RunCfg) (k entry : Nat) (c : HCtx) (fw : BitVec 64 → Prop)
    (res : Except Fault (SegMem GPow)) : Prop :=
  Eventually ρ.tr
    (fun st ↦ (st.pc = Host.addrOf (k + 250) ∧ ∃ s', res = .ok s' ∧ HandlerNext c fw kept s' st.data) ∨
      (∃ e ∈ errExits, st.pc = Host.addrOf (k + e) ∧ ∃ f tag s', res = .error f ∧
        s'.seg.rows = c.s.seg.rows ∧ ErrOut c fw kept s' (ErrStored c tag) st.data ∧
        (e = 9593 → ErrRegs9593 c st.data)) ∨
      ρ.Stp st)
    ⟨c.m0, Host.addrOf (k + entry)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.PutEach
