module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Contract
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Setup

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), to the loop: the piece and its entry

The handler's path to the loop is `ObsKit`'s piece over the handler's own context `c`: its cell
`t = fp + value`, the hint's four fields (`fsB`: the value, `nbits`, the bits' tag and offset,
ghosts `60` to `63`). Its frame ranges are the handler's (`fwRs`).

- `tagOf`, `offOf`: a `BitsDest`'s two `u32`s; `fsB`: the hint's fields;
- `X`: the piece; `opre`: `ObsKit.OPre` from the handler's precondition, the other copies of the
  program and the pc (`HintLocals2`) and the hint (`HintAt`);
- `entry_shape`: the cut `entry` is an `ObsKit` entry cut; `entry_at`: the handler's entry is at it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx gE)
open LeanVM.Prover (Exec.BitsDest)

@[expose] public section

/-- A `BitsDest`'s tag: `0` stack, `1` heap. -/
def tagOf : Exec.BitsDest → Nat
  | .stack _ => 0
  | .heap _ => 1

/-- A `BitsDest`'s offset. -/
def offOf : Exec.BitsDest → Nat
  | .stack b => b
  | .heap p => p

/-- **The hint's fields**: the value, `nbits`, the bits' tag and offset. -/
def fsB (value : Nat) (bits : Exec.BitsDest) (nbits : Nat) : List (Nat × Nat × Nat) :=
  fsOf value nbits (tagOf bits) (offOf bits)

/-- **The piece**: `ObsKit`'s, the value's cell `fp + value`. -/
def X (c : HCtx) (value : Nat) (bits : Exec.BitsDest) (nbits : Nat) : PCtx :=
  ObsKit.X c (c.fp + value) (fsB value bits nbits)

end

public section

variable {c : HCtx} {value : Nat} {bits : Exec.BitsDest} {nbits : Nat}

/-- **The cut `entry` is an `ObsKit` entry cut.** -/
theorem entry_shape : ObsKit.EntryShape entry 24 (fsB value bits nbits) [56] where
  rs := rfl
  regs := rfl
  words := rfl
  aliases := rfl
  labels := rfl
  vregs := rfl
  bounds := rfl
  born := rfl
  ro := rfl

variable [Host] {k : Nat}

/-- **`ObsKit`'s precondition**, the hint's first 24 bytes. -/
theorem opre (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q value bits nbits) : ObsKit.OPre c 24 (fsB value bits nbits) where
  toHandlerPre := H
  locals2 := hl2
  fields f hf := by
    obtain ⟨hv, hb, hn⟩ := hh
    have ht : WordAt c.m0.dmem (c.q + 12#64) 4 (tagOf bits) := by cases bits <;> exact hb.1
    have ho : WordAt c.m0.dmem (c.q + 16#64) 4 (offOf bits) := by
      have e : c.q + 16#64 = c.q + 12#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
      rw [e]
      cases bits <;> exact hb.2
    simp only [fsB, fsOf, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨hv, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hn, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨ht, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨ho, by dsimp only; omega, by dsimp only; omega⟩
  nLe := by decide

/-- **The handler's entry is at the cut `entry`**, with the kit's facts. -/
theorem entry_at (H : ObsKit.OPre c 24 (fsB value bits nbits)) :
    At2 k c.m0 8 (Out c) NoH entry (ObsKit.PE c (c.fp + value) (fsB value bits nbits) fwRs)
      (gE (X c value bits nbits)) ⟨c.m0, Host.addrOf (k + 467)⟩ :=
  ObsKit.entry_at (k := k) H (by decide) entry_shape

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs
