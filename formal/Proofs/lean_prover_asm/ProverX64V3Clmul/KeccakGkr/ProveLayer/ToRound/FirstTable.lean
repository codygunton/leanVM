module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.SlotsHead
import ProverAsm.Heavy

/-!
# The state at the first table's dispatch, from what the code made before it (x86-64)

`PtHeld.cut`: `FirstCut` (`5188`) from `PtHeld`, `CapHeld`, the slots and the registers.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (WRow)
open ProverX64V3Clmul.KeccakGkr.Prove (drive)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

public section

variable [Host] {rt : Runtime} {S : Nat} {a : LayerArgs} {d : Nat} {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}
  {B V C w eb sl : BitVec 64} {padsW : Array WRow}

omit [Host] in
/-- The same blocks in the order of `firstBl`. -/
theorem ptBl_perm : (ptBl a P B V C w eb).Perm (firstBl a (p3 P B V C) w eb) :=
  .cons _ (.cons _ ((List.perm_append_comm (l₁ := [(V, 115200), (B, 442368), (C, 38400)]) (l₂ := P.blocks a.claim.point.length)).trans (.append_left _ (.swap ..))))

/-- **The state at the first table's dispatch.** -/
theorem PtHeld.cut (h5 : 5 ≤ packLog a.steps) (hlen : a.claim.point.length = packLog a.steps + 1) (h4 : x.rs.length = 4) (hs : a.table.2 = 7200 * nRows a ∧ a.pads.2 = 9600) (H : PtHeld a d m0 P B V C x w eb padsW m)
    (K : CapHeld a m0 m) (hb : Base (a.call rt S m0) lines ((sl, 640 * a.X.T) :: ptBl a P B V C w eb) sp pf pv σ 16 m) (hE : ∀ w < a.X.T, WordAt m.dmem (sl + BitVec.ofNat 64 (640 * w)) 8 18446744073709551615)
    (hv : FW m0 m 11456 sl.toNat ∧ FW m0 m 11464 1 ∧ FW m0 m 11472 a.X.T) (hj : FW m0 m 1008 (lf m0 11456).toNat ∧ FW m0 m 1016 (lf m0 3008).toNat)
    (hr : reg m .r9 = BitVec.ofNat 64 a.X.T ∧ reg m .rdi = sl ∧ reg m .r8 = BitVec.ofNat 64 (640 * a.X.T) ∧ reg m .r12 = BitVec.ofNat 64 a.X.T ∧ reg m .r13 = 2#64 ∧ reg m .r15 = a.X.it)
    (hd : drive (a.at_ d 4) a.sponge a.proof = some (x, sp, pf)) : FirstCut rt S a d m0 lines (p3 P B V C) x padsW sp pf pv σ w eb sl m := by
  have D := H.core.held
  have sk := D.sk
  have new := D.new
  have z := D.sizes
  have hm := firstL_m (a := a) h5
  exact {
    pt := ⟨hb.rsp, hb.rbp, hb.df, hb.saved, hb.run.perm (.cons _ ptBl_perm)⟩
    keep := {
      words0 := sk.words0, words1 := sk.words1, words3 := sk.words3
      words4 := ⟨new.sums, new.eval, new.split, new.consts⟩
      field := sk.field, roundOk := new.ok, kappa := new.kappa, value := sk.value, lenX := ⟨h4, by omega⟩, sizes := hs
      layout := H.layout, layout' := ⟨by rw [hm]; exact H.core.m, H.core.words.live, H.core.segs⟩
      powers := H.core.ptr, scratch := D.scratch, nRest := sk.nRest
      halves := ⟨z.table, H.core.words.top, z.rest⟩
      pads := z.pads, padRows := H.rows, group := H.group, eq := H.eq, eqs := H.eqs, counts := K.counts }
    empty := hE, view := hv, job := hj, outer := K.outer, caps := K.caps, tasks := K.tasks, dstP := K.dstP, write := H.write
    maps := ⟨H.one, fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      exact WordAt.byte H.core.one (i := 0) (by decide)⟩
    rowMaps := ⟨H.core.rowMaps, H.core.tabs⟩
    layer := ⟨sk.nRounds, sk.witness, sk.list⟩
    regs := hr, padsOf := H.padsOf, drive := hd }

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PtHeld.cut
