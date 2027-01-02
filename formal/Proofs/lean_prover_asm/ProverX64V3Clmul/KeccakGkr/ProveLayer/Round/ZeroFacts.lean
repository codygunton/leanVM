module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Push
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.HeadStep
import ProverAsm.Heavy

/-!
# The coefficient where the coordinate is zero, what its steps keep (x86-64)

- `ZKeep`: the facts of `MidCut` that the steps to `CoefCut` carry; `ZKeep.eff`;
- `RdModel.zeroLay`: where the round's coordinate is zero the table has the rows of the state: `m / 2` pairs in each segment, one for each weight;
- `RdHeld.rowAt`: a row of the table or of the padding rows, as the code finds it: its address, its words, its place in the scratch;
- `zSum`: the sums after some weights; `valueAtOneW_eq`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks)
open ToRound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

@[expose] public section

/-- **What the steps keep**: the facts of a round, the quad, the round's values and the two coefficients that are ready. -/
structure ZKeep [Host] (a : LayerArgs) (i : Nat) (m0 : MachineData) (P : Ptrs3) (h : Bool) (x : LayerState) (tw : TailStateW) (padsW : Array WRow) (m : MachineData) : Prop where
  held : RdHeld a m0 P h x tw.bound tw padsW m
  quad : QuadOk m0 tw.quad m
  v0 : SplitAt m.dmem (lf m0 192) (lf m0 512) tw.values.1
  v1 : SplitAt m.dmem (lf m0 256) (lf m0 352) tw.values.2
  round : FW m0 m 384 i ∧ FW m0 m 96 (3 * (i + 1))
  c0 : SplitAt m.dmem (lf m0 1312) (lf m0 1328) tw.values.1
  c2 : SplitAt m.dmem (lf m0 1360) (lf m0 1376) tw.values.2

/-- The frame's ranges that it speaks of. -/
abbrev zR : List (Nat × Nat) := heldR ++ quadR ++ [(192, 208), (256, 272), (352, 360), (512, 520), (384, 392), (96, 104), (1312, 1336), (1360, 1384)]

/-- The blocks that it speaks of. -/
def allK (a : LayerArgs) (P : Ptrs3) : List Region := P.blocks a.claim.point.length ++ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)]

/-- The sums after the first `t` weights, `H` pairs of rows in a segment. -/
def zSum (a : LayerArgs) (i : Nat) (s : E) (tw : TailStateW) (padsW : Array WRow) (H t : Nat) : SumsW :=
  (List.range t).foldl (fun sums k ↦ addQuadW (basisAt s) s (roundData a s) sums (fun _ ↦ rowW tw.layout tw.src padsW (k / H) (2 * (k % H) + 1)) ((eqTable (a.claim.point.drop (i + 1))).getD k 0)) zeroSums

/-- Where the code finds row `r` of a segment. -/
def rowAt (a : LayerArgs) (h : Bool) (tw : TailStateW) (seg r : Nat) : BitVec 64 :=
  if r < tw.layout.live then (half a h).1 + BitVec.ofNat 64 (38400 * (tw.layout.live * seg + r)) else a.pads.1 + BitVec.ofNat 64 (38400 * seg)

end

public section

section
variable [Host] {a : LayerArgs} {i : Nat} {m0 m m' : MachineData} {P : Ptrs3} {h : Bool} {x : LayerState} {tw : TailStateW} {padsW : Array WRow}

theorem ZKeep.eff {rt : Runtime} {S : Nat} (H : ZKeep a i m0 P h x tw padsW m) {W : List (Nat × Nat)} (E : Eff (a.call rt S m0) (allK a P) W m.dmem m'.dmem) (hW : offR zR W = true) : ZKeep a i m0 P h x tw padsW m' := by
  have hd : Same (FrB m0 zR) m.dmem m'.dmem := E.fr hW
  refine ⟨H.held.to (fun q hq ↦ hd q (hq.mem fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h))) fun q hq ↦ ?_,
    H.quad.congr fun q hq ↦ hd q (hq.mem fun _ h ↦ List.mem_append_left _ (List.mem_append_right _ h)), H.v0.congr hd (by decide) (by decide) (by decide), H.v1.congr hd (by decide) (by decide) (by decide),
    ⟨fwSame hd (by decide) H.round.1, fwSame hd (by decide) H.round.2⟩, H.c0.congr hd (by decide) (by decide) (by decide), H.c2.congr hd (by decide) (by decide) (by decide)⟩
  rcases hq with hq | hq | hq
  · exact E.bls (fun b hb ↦ List.mem_append_left _ hb) q hq
  · exact E.blk (b := (a.table.1, 8 * a.table.2)) (by simp [allK]) q (H.held.half_sub hq)
  · refine E.blk (b := (a.pads.1, 8 * a.pads.2)) (by simp [allK]) q ?_
    show InRange a.pads.1 (8 * a.pads.2) q
    rw [H.held.sizes.2]
    exact hq

/-- The blocks are the run's or the call's. -/
theorem allK_kept {rt : Runtime} {S : Nat} {bl : List Region} (hbl : ∀ b ∈ P.blocks a.claim.point.length, b ∈ bl) : ∀ b ∈ allK a P, KeptB (a.call rt S m0) bl b := fun b hb ↦
  (List.mem_append.mp hb).imp (hbl b) scratch_rs

/-- **The rows are in their halves, and the halves in memory**: the numbers that the code computes do not wrap. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.RdHeld.room_lt {bd : List E} {rt : Runtime} {S : Nat} (he : LEntry (a.call rt S m0)) (H : RdHeld a m0 P h x bd tw padsW m) : 38400 * (tw.layout.m * tw.layout.segments) < 2 ^ 64 ∧ 8 * (half a h).2 < 2 ^ 64 := by
  have h1 : a.table.1.toNat + 8 * a.table.2 ≤ 2 ^ 64 := (he.rsOk (a.table.1, 8 * a.table.2) (scratch_rs (List.mem_cons_self ..))).1
  have h2 := H.sizes.1
  have h3 := H.table.room
  have h4 : 0 < nRows a := Nat.two_pow_pos _
  have h5 : (half a h).2 ≤ 4800 * nRows a := by cases h <;> simp only [half] <;> omega
  omega

/-- **A row, as the code finds it.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.RdHeld.rowAt {bd : List E} (H : RdHeld a m0 P h x bd tw padsW m) {seg r : Nat} (hs : seg < tw.layout.segments) (h2 : seg < 2) :
    Layer.RoundAdd.WordsAt m.dmem (Round.rowAt a h tw seg r) 4800 (rowW tw.layout tw.src padsW seg r) ∧
      ∃ b ∈ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)], ∀ q, InRange (Round.rowAt a h tw seg r) 38400 q → InRange b.1 b.2 q := by
  unfold Round.rowAt rowW
  split
  · rename_i hl
    have hz : tw.layout.live * seg + r < tw.layout.len := by
      have := Nat.mul_le_mul_left tw.layout.live (Nat.succ_le_of_lt hs)
      rw [show tw.layout.len = tw.layout.segments * tw.layout.live from rfl, Nat.mul_comm tw.layout.segments]
      rw [Nat.mul_succ] at this
      omega
    refine ⟨H.table.rows _ hz, _, List.mem_cons_self .., fun q hq ↦ H.half_sub (sub_in (b := ((half a h).1, 38400 * tw.layout.len)) (show _ + 38400 ≤ 38400 * tw.layout.len by omega) hq)⟩
  · refine ⟨H.table.padRows _ h2, _, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun q hq ↦ sub_in (b := (a.pads.1, 8 * a.pads.2)) (show _ + 38400 ≤ 8 * a.pads.2 by rw [H.sizes.2]; omega) hq⟩

end

variable {a : LayerArgs} {d i : Nat} {x : LayerState} {base : PackState} {tw : TailStateW} {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8}

/-- **The layout where the coordinate is zero**: no challenge waits, so the table has the state's rows. -/
theorem RdModel.zeroLay (h : RdModel a d i x base tw ts padsW pads sp pf) (hi : i < a.claim.point.length) (h0 : a.claim.point.getD i 0 = 0) :
    ∃ H, tw.layout.m = 2 * H ∧ 0 < H ∧ H * tw.layout.segments = 2 ^ (a.claim.point.length - (i + 1)) ∧ tw.layout.segments ≤ 2 := by
  have hst : x.st.rest = a.claim.point.getD i 0 :: a.claim.point.drop (i + 1) := h.rest.trans (drop_getD hi 0)
  have hb : ts.bound = [] := by
    by_contra hb
    exact (h.inv.pending hb).2 (by rw [hst]; exact h0)
  have hbase : x.st = base := by rw [h.inv.fold, hb]; rfl
  have hL := h.inv.layout
  rw [← hbase, hst, List.length_cons, List.length_drop, ← h.rep.1.layout] at hL
  have h2 := hL.two_le
  obtain ⟨b, hm⟩ := hL.pow
  have ht := hL.total
  rcases b with _ | b
  · rw [pow_zero] at hm; omega
  · rw [pow_succ] at hm ht
    refine ⟨2 ^ b, by omega, Nat.two_pow_pos b, ?_, by rcases hL.segs with h | h <;> omega⟩
    have : 2 * (2 ^ b * tw.layout.segments) = 2 * 2 ^ (a.claim.point.length - (i + 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ b), ← hm, ht, Nat.mul_comm]
    omega

/-- **The value at `1`** is that of the sums after all weights. -/
theorem valueAtOneW_eq (s : E) {H : Nat} (hm : tw.layout.m = 2 * H) :
    valueAtOneW (basisAt s) s (roundData a s) tw.src tw.layout padsW (a.claim.point.drop (i + 1)) = evalSums s (zSum a i s tw padsW H (2 ^ (a.claim.point.length - (i + 1))) 0) := by
  have e : tw.layout.m / 2 = H := by omega
  unfold valueAtOneW zSum
  dsimp only
  rw [ProverAsm.Mle.eqTable_size, List.length_drop, e]

end

#guard_axioms ZKeep.eff
#guard_axioms RdHeld.rowAt
#guard_axioms RdModel.zeroLay

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
