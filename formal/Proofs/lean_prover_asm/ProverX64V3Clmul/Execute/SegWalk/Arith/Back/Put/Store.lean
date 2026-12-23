module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsO
public import Common.KBits
public import Common.FieldLaws

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), a `put`'s store

What any inlined `put`'s store needs, over a piece's frame ranges `fr`:

- `wordAt_of_bytes`: a walk's write of a value as a word in memory;
- `cellAt_written`: the cell `store` writes, from the old cell's count and the walk's writes;
- `stepped_setSlot`: the slot's cell rewritten in place (an own cell in its page, any other in
  its overlay bucket), a step to `s.setSlot t x`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre Stepped SlotPlace)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 setSlot_g
  setSlot_ownR s1_slot s1_seg_own put_s3 wordAt_of_bytes toBitVec_eq_ofNat word_eq load_word
  cellAt_written linked_eval events_block stepped_withQ stepped_same blocks_out out_pgt
  stepped_setSlot)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

public section






variable [Host] {X : PCtx}




end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
