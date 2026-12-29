module

public import ProverAsm.Layout.FillJob.Kit
public import ProverAsm.Runtime.Fragment
public import Elf.X64.Sym.WalkIn

/-!
# The fills' block closures as fragments: the conventions

A table's block closure (`FillBlockIn`) runs inside its trampoline from a state `m0` (`FillBlockPre`). Its cut
proofs treat it as a function entered from `m0` with `fsz = 8`, as `Layout.X64.Frag` does `layout_of`'s fragment:
ghost 17 is RSP − 8 (`Fragment.fragBase`), region 0 is the trampoline's frame from there, `frameSize + 8` bytes, so
that the frame slot `o(%rsp)` is offset `o + 8` of region 0, and the callees' return slot is offset `0`.

- `OutB`: the block's outer memory: every byte that is not of the frame region, not one the claims read at a fixed
  place (`FillReads`), not one of `TABLES`' buffers and not one of a GOT slot off the block's stack. A cut's region
  holds no outer byte (`At2.outer`), so each byte
  of a region is one a step of the block may read, with no work at the edges.
- `start_at`: the state at the piece's start is at a cut whose ghosts below 18 are the fixed ones.
- `scratch_below`, `scratchRet_below`: the stack of a callee entered at the frame's base.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

/-- The frame region's bytes: from the callees' return slot, RSP − 8, to the frame's end. -/
abbrev InFrameB (m0 : MachineData) (frameSize : Nat) (a : BitVec 64) : Prop :=
  InRange (Fragment.fragBase m0) (frameSize + 8) a

/-- **The block's outer memory**: the bytes that are not of the frame region, that the claims do not read at a fixed
place, that are not of `TABLES`' buffers `tb`, and that are not of a GOT slot off the block's stack, `S` bytes below
RSP. -/
def OutB [Kraken.Labels] (S frameSize : Nat) (kind : TableKind) (y : FillEnv) (a : FillArgs)
    (tb : List (BitVec 64 × Nat)) (m0 : MachineData) (p : BitVec 64) : Prop :=
  ¬ InFrameB m0 frameSize p ∧ ¬ FillReads kind y a p ∧ ¬ InRegions tb p ∧ ¬ (CallGot p ∧ ¬ scratch m0 S p)

/-- **A byte that is no outer memory** is a frame byte, one the claims read, one of `TABLES`' buffers or one of
a GOT slot off the stack. -/
theorem not_outB [Kraken.Labels] {S frameSize : Nat} {kind : TableKind} {y : FillEnv} {a : FillArgs}
    {tb : List (BitVec 64 × Nat)} {m0 : MachineData} {p : BitVec 64} :
    ¬ OutB S frameSize kind y a tb m0 p ↔ InFrameB m0 frameSize p ∨ FillReads kind y a p ∨ InRegions tb p ∨
      CallGot p ∧ ¬ scratch m0 S p := by
  unfold OutB
  tauto

/-! ## The start -/

section
variable [Host]

/-- **The piece's start is at a cut** `c` whose ghosts `g` below 18 are the fixed ones (`fixedG m0 8`), as a function
entered from `m0` with `fsz = 8`: given its environment well formed, its registers, words, labels, aliases, vector
registers and bounds, no region byte outer memory, no born region, and its facts. -/
theorem start_at {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hg : ∀ j < 18, g j = fixedG m0 8 j) (hwf : (c.envAt k g m0).WFRo)
    (hr : ∀ p ∈ c.regs, m0.regs.get64 p.1 = p.2.eval (c.envAt k g m0))
    (hk : ∀ w ∈ c.words, ∀ i < w.n,
      m0.dmem.get? ((c.envAt k g m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.envAt k g m0)) i))
    (hl : ∀ p ∈ c.labels, (c.envAt k g m0).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (ha : ∀ p ∈ c.aliases,
      p.1.eval (c.envAt k g m0) = (c.envAt k g m0).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ c.vregs, VecOk (c.envAt k g m0) p.2 (m0.zmms.get512 p.1))
    (hb : ∀ p ∈ c.bounds, (p.1.eval (c.envAt k g m0)).toNat < p.2)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ i < n, ¬ Out
        (b + BitVec.ofNat 64 i))
    (hborn : c.born = []) (hP : P g m0) :
    At2 k m0 8 Out H c P g ⟨m0, Host.addrOf (k + c.i)⟩ := by
  have hfix : Fixed m0 8 g :=
    ⟨fun r => by rw [hg r.idx (by cases r <;> decide)]; exact fixedG_reg m0 8 r,
      by rw [hg 16 (by decide)]; rfl,
      by rw [hg 17 (by decide)]; exact BitVec.sub_add_cancel _ _⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of hr hk hl ha hv hb, Kept.refl _, SameOutside.refl _ _,
    fun r b n h _ => hout r b n h, fun r hr => (by rw [hborn] at hr; cases hr), hP⟩

end

/-! ## A callee's stack -/

section
variable {S frameSize : Nat} {m0 : MachineData}

/-- A byte of the stack below RSP is one with the return slot. -/
theorem scratchRet_of_scratch {p : BitVec 64} (h : scratch m0 S p) : scratchRet m0 S p := by
  unfold scratch at h
  unfold scratchRet
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

/-- **A callee's stack is below the frame region**: entered at the frame's base (the callees' return
slot) with `Sc + 8 ≤ S` bytes of stack, its `Sc` bytes are among the `S` below RSP and no frame byte. -/
theorem scratch_below {Sc : Nat} {d1 : MachineData} (hrsp : rspOf d1 = Fragment.fragBase m0) (hSc : Sc + 8 ≤ S)
    (hS : S ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) frameSize) {p : BitVec 64} (h : scratch d1 Sc p) :
    scratch m0 S p ∧ ¬ InFrameB m0 frameSize p := by
  unfold NoWrap at hnw
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS
  have hsub1 : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc := by
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb]
  unfold scratch at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub1]; omega), hsub1] at h
  refine ⟨?_, fun hf ↦ ?_⟩
  · unfold scratch
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub]; omega), hsub]
    omega
  · unfold InFrameB at hf
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfb]; omega), hfb] at hf
    omega

/-- **A callee's stack with its return slot is the block's**: among the `S` bytes below RSP and the
return slot at the start. -/
theorem scratchRet_below {Sc : Nat} {d1 : MachineData} (hrsp : rspOf d1 = Fragment.fragBase m0) (hSc : Sc + 8 ≤ S)
    (hstk : StackOk m0 S) {p : BitVec 64} (h : scratchRet d1 Sc p) : scratchRet m0 S p := by
  obtain ⟨hS0, hS1, -⟩ := hstk
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  have hsub1 : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc := by
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb]
  unfold scratchRet at h ⊢
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub1]; omega), hsub1] at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub]; omega), hsub]
  omega

end

end

end ProverAsm.Layout.FillJob.Block
