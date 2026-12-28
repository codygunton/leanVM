module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Machine
public import ProverX64V3Clmul.Shim.Start

/-!
# `walk::<Segment>`'s prologue: the words it wrote (x86-64)

At the prologue's leaf `m'` (`wEntry.S0`): the fixed locals (`Opened.leaf_slots`), `fp`,
`next_free` and the step count (`leaf_iter`), the rows' tables moved from the run to the frame
(`leaf_rows`), the run's placeholders (`leaf_places`), and the registers the loop's head reads
(`leaf_regs`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Segments (SegOut)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.Ends (writesWords)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

public section

/-! ## Words -/

/-- **A word's bytes moved**: two words of one value hold the same bytes. -/
theorem bytes_of_words {d d' : DataMem} {a a' : BitVec 64} {k v : Nat} (h : WordAt d a k v)
    (h' : WordAt d' a' k v) : ∀ i < k, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
  fun i hi ↦ by rw [get?_of_wordAt h' hi, get?_of_wordAt h hi]

/-- **A table of rows moved**: its 32 bytes copied, the chunks' `Vec`'s block kept. -/
theorem rowTableAt_move {d d' : DataMem} {a a' : BitVec 64} {x : RowTable} (h : RowTableAt d a x)
    (hc : ∀ i < 32, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (x.outer.block 24) p → d'.get? p = d.get? p) : RowTableAt d' a' x := by
  refine { h with
    outer := Ends.vecHdrAt_move h.outer fun i hi ↦ hc i (by omega)
    chunks := fun i hi ↦ VecHdrAt.of_agree (h.chunks i hi) fun p hp ↦ hb p
      (LoopEnv.VecHdr.inBlock_of (by have := h.outer.2.2.2; omega) hp)
    count := Ends.wordAt_moveOff (o := 24) h.count fun i hi ↦ hc _ (by omega) }

/-- **An empty table of rows** in its 32 bytes' words. -/
theorem rowTableAt_empty {d : DataMem} {a : BitVec 64} (h0 : WordAt d a 8 0)
    (h8 : WordAt d (a + 8#64) 8 8) (h16 : WordAt d (a + 16#64) 8 0) (h24 : WordAt d (a + 24#64) 8 0) :
    RowTableAt d a emptyRowTable where
  outer := ⟨h0, h8, h16, Nat.le_refl _⟩
  chunks i hi := absurd hi (by simp [emptyRowTable])
  count := h24
  caps i hi := absurd hi (by simp [emptyRowTable])
  lens i hi := absurd hi (by simp [emptyRowTable])
  nChunks := rfl
  cap := by decide
  align := ⟨by decide, fun _ h ↦ absurd h List.not_mem_nil⟩

/-- A 4-byte word, the low half of an 8-byte one below `2^32`. -/
theorem wordAt_four {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 32) :
    WordAt d a 4 v :=
  ⟨fun i hi ↦ h.1 i (by omega), by rw [Shim.wordOf_four, h.2, Nat.mod_eq_of_lt hv]⟩

/-- `a + (x + y) = a + x + y`. -/
theorem add_off (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A `u32` compare of two `u32`s. -/
theorem ult32_eval {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.ult_iff_lt, BitVec.lt_def]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega), Nat.mod_eq_of_lt hy]

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : ProverAsm.Model.Segments.Stop}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)
  (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) (hS : walkFrame + 8 ≤ S)
  {m' : MachineData} (hm : Match (E.env rt stop) wEntry.S0 m')

local notation "cE" => E.c rt stop

/-! ## Values -/

/-- A run's word `o` as the walk loads it. -/
theorem Opened.ev_run {o k val : Nat} (h : WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 o) k val)
    (hk : k ≤ 8) : ((Sym.load 2 o k).eval (E.env rt stop)).toNat % 256 ^ k = val :=
  E.eval_run h hk

/-- A plan word `8 + o` as the walk loads it. -/
theorem Opened.ev_plan {o val : Nat} (h : WordAt m.dmem (reg m .rsi + BitVec.ofNat 64 (8 + o)) 8 val) :
    ((Sym.load 5 o 8).eval (E.env rt stop)).toNat % 256 ^ 8 = val :=
  E.eval_plan h (le_refl _)

/-- A pointer into region `j` as a word. -/
theorem Opened.ev_ptr {j : Nat} {b : BitVec 64} {sz : Nat} (hj : (E.env rt stop).regions[j]? = some (b, sz))
    (o : Nat) : ((Sym.ptr j (o : Int)).eval (E.env rt stop)).toNat % 256 ^ 8 = (b + BitVec.ofNat 64 o).toNat :=
  E.eval_ptr8 hj o

/-- A register as a word. -/
theorem Opened.ev_reg (r : Reg64) : ((Sym.reg r).eval (E.env rt stop)).toNat % 256 ^ 8 = (reg m r).toNat :=
  eval_word8 _

/-- **`ending_pc`**: the ops' length less one. -/
theorem Opened.ev_end : endS.eval (E.env rt stop) = BitVec.ofNat 64 (plan.prog.size - 1) := by
  have hL : (Sym.load 7 0 4).eval (E.env rt stop) = BitVec.ofNat 64 plan.prog.size := by
    show (E.env rt stop).load 7 0 4 = _
    have hw : WordAt (E.env rt stop).mem0 (E.ph.program + 16#64 + BitVec.ofNat 64 0) 4 plan.prog.size := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact wordAt_four E.planAt.opsLen E.planAt.fits
    exact LoopEnv.load_of_wordAt (Env.base_eq (E.env_regions (rt := rt) (stop := stop)).2.2.2.2.2.2.2.1) hw
  show BinOp.apply .sub .W32 ((Sym.load 7 0 4).eval (E.env rt stop)) (BitVec.ofNat 64 1) = _
  rw [hL]
  exact LoopEntry.sub32_one E.planAt.nonempty E.planAt.fits

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
