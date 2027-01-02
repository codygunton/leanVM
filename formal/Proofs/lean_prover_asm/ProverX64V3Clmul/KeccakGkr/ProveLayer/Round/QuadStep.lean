module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Lookup
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.QuadWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Cuts
import ProverAsm.Heavy

/-!
# The quad gives the next round's values (x86-64)

`TurnCut.quadStep`: from `.L569` (`6129`), where the pass before gave a quad and the next coordinate is not zero, to `HeadCut (i + 1)`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF toE_toF WRow TailStateW TailRep RepArr)
open ProverAsm.Model.KeccakGkr.Layer (TailState Quad)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

public section

variable [Host] {rt : Runtime} {S : Nat} {a : LayerArgs} {d i k : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState}
  {tw : TailStateW} {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}

/-- The walk's elements: the challenge, its square, and the quad's. -/
@[expose] def quadEl (q : Quad) (ch : E) (n : Nat) : F192 :=
  toF ([ch, ch * ch, q.f0, q.f0 + q.f1 + q.q01, q.q01, q.q02, q.q02 + q.q13 + q.q0123, q.q0123].getD n 0)

omit [Host] in
/-- The sums that the second walk writes are the quad's values. -/
theorem quad_vals (q : Quad) (ch : E) : (valE (quadEl q ch) [.s [2], .m [0] [3], .m [1] [4]]).toE = (q.at ch).1 ∧ (valE (quadEl q ch) [.s [5], .m [0] [6], .m [1] [7]]).toE = (q.at ch).2 := by
  have z : (⟨0, 0, 0⟩ : F192).toE = 0 := toE_zero
  constructor <;>
  · simp only [valE, It.val, sumE, List.foldr_cons, List.foldr_nil, toE_add, toE_mul, z, add_zero, quadEl, toE_toF, Quad.at, List.getD_cons_zero, List.getD_cons_succ]
    rw [← add_assoc]

/-- **The quad's round.** -/
theorem TurnCut.quadStep (hp : Placed code k) (he : LEntry (a.call rt S m0)) {st : MachineState} (H : TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data) {q : Quad}
    (hq : tw.quad = some q) (h0 : a.claim.point.getD (i + 1) 0 ≠ 0) (hpc : st.pc = Host.addrOf (k + 6129)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6363) ∧
      HeadCut rt S a d (i + 1) m0 lines P h (nextSt x ch) base (quadW tw q ch ((nextSt x ch).value a.claim))
        ⟨q.at ch, none, (nextSt x ch).value a.claim, ts.point ++ [ch], ts.bound ++ [ch], ts.layout, ts.src⟩ padsW pads sp pf pv σ st'.data) st := by
  obtain ⟨c0, c1, c2⟩ := H.challenge
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, lf_add] at c1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, lf_add] at c2
  have w0 := wordAt_of_kw c0; have w1 := wordAt_of_kw c1; have w2 := wordAt_of_kw c2
  refine H.pt.walkF hp he hpc 0 (rs := []) okQA_run rfl (by decide) trivial (by simp) trivial trivial trivial fun T hT s1 W1 p1 _ ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have hpc1 := W1.stop
  obtain ⟨S1, hm1, hl⟩ := W1.raw
  simp only [toQA, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, l1⟩, l2⟩, l3⟩ := hl
  have kr1 : ∀ r ∈ [Reg64.r13, .r14, .r15, .r12], reg s1.data r = reg st.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact W1.kept (by simp [toQA])
  have hsub : ∀ b ∈ P.blocks a.claim.point.length, b ∈ P.blocks a.claim.point.length := fun _ h ↦ h
  have held1 := H.held.lst he H.pt.run hsub W1.lst (by decide) fun _ h _ ↦ ⟨h, id, fun ⟨x, hx, _⟩ ↦ by cases hx⟩
  have quad1 := H.quad.congr (W1.lst.sameFr rfl (by decide))
  -- The square and the challenge's limbs, where the second walk reads them.
  obtain ⟨q0, q1, q2⟩ := sq_limbs ch
  have e0 : (fL 1680).eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) = (toF ch).c0 := fL_eval w0
  have e1 : (fL 1688).eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) = (toF ch).c1 := fL_eval w1
  have e2 : (fL 1696).eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) = (toF ch).c2 := fL_eval w2
  obtain ⟨v, hv, r1⟩ := regIs_get r1 hm1
  rw [sqS_eval hv, e0, ← q0] at r1
  obtain ⟨v, hv, r2⟩ := regIs_get r2 hm1
  rw [sqS_eval hv, e2, ← q1] at r2
  obtain ⟨v, hv, r3⟩ := regIs_get r3 hm1
  rw [sqS2_eval hv, e1, e2, ← q2] at r3
  have r4 : reg s1.data .rax = (toF ch).c1 ^^^ (toF ch).c0 := (W1.regs (.rax, _) (by simp [toQA]; rfl)).trans (by
    show BinOp.apply .xor .W64 ((fL 1688).eval _) ((fL 1680).eval _) = _
    rw [e0, e1]; rfl)
  obtain ⟨v, hv, l1⟩ := laneIs_get l1 (by decide) hm1
  rw [of_decide_eq_true hv, e2] at l1
  obtain ⟨v, hv, l2⟩ := laneIs_get l2 (by decide) hm1
  rw [of_decide_eq_true hv, e0] at l2
  obtain ⟨v, hv, l3⟩ := laneIs_get l3 (by decide) hm1
  rw [of_decide_eq_true hv, e1] at l3
  -- The second walk.
  refine p1.walkF hp he hpc1 0 (rs := []) okQB_run rfl (by decide) trivial (by simp) trivial trivial trivial fun T hT s2 W2 p2 _ ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have hpc2 := W2.stop
  obtain ⟨S2, hm2, hl⟩ := W2.raw
  simp only [toQB, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨wq, v0⟩, v1⟩, t0⟩, t1⟩ := hl
  have kr2 : ∀ r ∈ [Reg64.r13, .r14, .r15, .r12], reg s2.data r = reg s1.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact W2.kept (by simp [toQB])
  have held2 := held1.lst he p1.run hsub W2.lst (by decide) fun _ h _ ↦ ⟨h, id, fun ⟨x, hx, _⟩ ↦ by cases hx⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := quad1.some q hq
  have hat : AtOk (arE s1.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) (quadEl q ch) qbL := by
    have n0 : ∀ {n k : Nat}, k < 3 → limbN (quadEl q ch) (3 * n + k) = limb (quadEl q ch n) k := fun hk ↦ limbN_at _ _ _ hk
    refine .append (.append (.append (.append (.append (.append (.append ?_ (splL_ok rfl a1)) (karL_ok rfl a3)) (karL_ok rfl a4)) (splL_ok rfl a2)) (karL_ok rfl a5)) (karL_ok rfl a6)) ?_
    · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))
      · rw [xorN_one]; exact l2
      · rw [xorN_one]; exact l3
      · rw [xorN_one]; exact l1
      · rw [xorN_two, BitVec.xor_comm]; exact r4
      · rw [xorN_one]; exact r1
      · rw [xorN_one]; exact r2
      · rw [xorN_one]; exact r3
    · refine .cons ?_ .nil
      rw [xorN_one]
      exact (kr1 .r13 (by simp)).trans (H.regs.r13 q hq)
  have V0 := splIs_get v0 (by decide) (by decide) hat hm2 (quad_vals q ch).1
  have V1 := splIs_get v1 (by decide) (by decide) hat hm2 (quad_vals q ch).2
  have kr : ∀ r ∈ [Reg64.r13, .r14, .r15, .r12], reg s2.data r = reg st.data r := fun r hr ↦ (kr2 r hr).trans (kr1 r hr)
  have hqt : a.claim.point.length > i + 1 := H.core.quadLt (by rw [hq]; rfl)
  refine .done _ ⟨hpc2, p2, ⟨by have := H.range.1; omega, hqt⟩, held2.table_of rfl rfl, ⟨?_, fun x hx ↦ by cases hx⟩, V0, V1,
    ⟨(kr .r12 (by simp)).trans H.regs.r12, (fun x hx ↦ by cases hx), (kr .r14 (by simp)).trans H.regs.r14, (kr .r15 (by simp)).trans H.regs.r15⟩, ⟨?_, ?_⟩, H.core.quad H.range.2 hq h0 H.drive⟩
  · have hb := hm2.bytesAt_write (r := 0) (o := 720) (n := 4) (b := (a.call rt S m0).l) (sz := 74480) rfl (by decide) (wroteAt_get wq) 0 (by simp)
    rw [BitVec.add_zero] at hb
    have hb : s2.data.dmem.get? ((a.call rt S m0).l + BitVec.ofNat 64 720) = some 0 := hb.trans (by simp; rfl)
    have e : lf m0 704 = (a.call rt S m0).l + BitVec.ofNat 64 720 := lf_eq (a.call rt S m0) 704
    rw [e]
    exact zero_byte hb
  · obtain ⟨v, hv, t0⟩ := laneIs_get t0 (by decide) hm2
    rw [t0, of_decide_eq_true hv]; rfl
  · obtain ⟨v, hv, t1⟩ := laneIs_get t1 (by decide) hm2
    rw [t1, of_decide_eq_true hv]; rfl

end

#guard_axioms TurnCut.quadStep

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
