module

public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Bytes
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Mem
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.FieldLanes.X4
public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverX64V3Clmul.Execute.SegRun.WordMove
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.Pool.Basic

/-!
# A walk's ends: leaves by their shape, words written, blocks given back (x86-64)

What the ends of `walk::<Mem>` and `walk::<Segment>` (the write-back, the error exit) share, with no
walk in it:

- `LSpec`, `meets`, `walk_meets`: a walk's leaves checked against shapes (the conditions, the stop,
  the writes, some registers), and run by their shape;
- `writesWords`, `Match.word_written`: the words a walk wrote;
- `wordAt_moveOff`, `vecHdrAt_move`: words that moved with their bytes (`WordAt.move`);
- `mem_eraseAll_iff`: the live blocks after blocks were given back;
- `frame_extend`, `errAt_of_agree`, `wordAt_retOf`.
-/

namespace ProverX64V3Clmul.Execute.Ends
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (Frame eraseAll)
open ProverX64V3Clmul.Execute.SegRun (walkResBytes ErrAt)
@[expose] public section
end
public section
section
variable [Kraken.Labels] {m : MachineData} {fixed : List Region} {ro : List Nat} {ret : BitVec 64}
end
/-- The digits of a little-endian number below `256 ^ n`. -/
theorem sum_digits_lt (f : Nat → Nat) (hf : ∀ i, f i < 256) :
    ∀ n, ((List.range n).map fun i ↦ f i * 256 ^ i).sum < 256 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      pow_succ]
    have h1 := sum_digits_lt f hf n
    have h2 : f n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by have := hf n; omega)
    omega
theorem wordOf8_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  have := sum_digits_lt (fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat)
    (fun i ↦ UInt8.toNat_lt _) 8
  unfold wordOf
  simpa using this
/-- **The return address's word**, mapped. -/
theorem wordAt_retOf [Kraken.Labels] {m : MachineData} (hm : Mapped m.dmem (rspOf m) 8) :
    WordAt m.dmem (rspOf m) 8 (retOf m).toBitVec.toNat := by
  refine ⟨hm, ?_⟩
  have hb : (Env.ofMachine m [(rspOf m, 8)]).base 0 = rspOf m := Env.base_eq rfl
  have hr : (retOf m).toBitVec = (Env.ofMachine m [(rspOf m, 8)]).load 0 0 8 := by
    unfold retOf
    rw [loadInt_of_get? _ _ 8 (fun i ↦ (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).getD 0)
      (fun i hi ↦ by obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi); rw [hy]; rfl)]
    unfold Env.load
    rw [hb]
    simp only [Option.getD_some, Nat.zero_add]
    rfl
  rw [hr, ProverX64V3Clmul.Pool.load_eq_wordOf, hb, BitVec.toNat_ofNat,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    Nat.mod_eq_of_lt (wordOf8_lt _ _)]
  rfl
end
end ProverX64V3Clmul.Execute.Ends
