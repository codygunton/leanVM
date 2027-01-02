module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SwapWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.HeadStep
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# From a pass to the next round (x86-64)

`SwapCut` is the state at `.L568` (`6060`): a pass over the half `h` of the table is done, and there is a round `i` to go. `SwapCut.step`: the halves change places, and the quad's operands go to the frame, to `HeadCut i`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF toE_toF WRow TailStateW)
open ProverAsm.Model.KeccakGkr.Layer (TailState Quad)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

@[expose] public section

/-- The limbs of an element, the low two in a vector register. -/
def InXmm (m : MachineData) (r : RegMm) (hi : BitVec 64) (x : E) : Prop := lane64 (m.zmms.get512 r) 0 = (toF x).c0 ∧ lane64 (m.zmms.get512 r) 1 = (toF x).c1 ∧ hi = (toF x).c2

/-- **The table in the half `h` after a pass**, with what the frame has of its layout. -/
structure NewTab (a : LayerArgs) (m0 : MachineData) (h : Bool) (tw : TailStateW) (pads : Array WRow) (m : MachineData) : Prop where
  room : 4800 * (tw.layout.m * tw.layout.segments) ≤ (half a h).2
  live : tw.layout.live ≤ tw.layout.m
  layout : FW m0 m 800 tw.layout.m ∧ FW m0 m 288 tw.layout.live ∧ FW m0 m 456 tw.layout.segments
  rows : RowsAt m.dmem (half a h).1 tw.src tw.layout.len
  padWords : FW m0 m 64 a.pads.1.toNat ∧ FW m0 m 160 9600 ∧ FW m0 m 1408 2
  padRows : RowsAt m.dmem a.pads.1 pads 2

/-- **A pass is done** and round `i` is to go (`6060`). The words of the two halves are not yet exchanged: the table is in the half that the frame names as the next target. Conditions not shown together. -/
structure SwapCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (base : PackState)
    (tw : TailStateW) (ts : TailState) (padsW : Array WRow) (pads : Array ProverAsm.Model.KeccakGkr.Layer.Row) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 m
  range : 4 ≤ i ∧ i < a.claim.point.length
  rest : RdRest a m0 P x tw.bound m
  table : NewTab a m0 h tw padsW m
  old : FW m0 m 848 (half a (!h)).1.toNat ∧ FW m0 m 656 (half a (!h)).2
  rax : reg m .rax = BitVec.ofNat 64 (half a h).2
  rcx : reg m .rcx = (half a h).1
  r11 : reg m .r11 = BitVec.ofNat 64 tw.layout.m
  rsi : reg m .rsi = BitVec.ofNat 64 i
  r15 : reg m .r15 = a.pb.1
  flag : WordAt m.dmem (lf m0 704) 1 (if tw.quad.isSome then 1 else 0)
  v0 : SplitAt m.dmem (lf m0 192) (lf m0 512) tw.values.1
  v1 : SplitAt m.dmem (lf m0 256) (lf m0 352) tw.values.2
  quad : ∀ q, tw.quad = some q → InXmm m .mm0 (reg m .rbx) q.f0 ∧ (∃ w, FW m0 m 672 w.toNat ∧ InXmm m .mm1 w q.f1) ∧ (∃ w, FW m0 m 448 w.toNat ∧ InXmm m .mm2 w q.q01) ∧
    InXmm m .mm3 (reg m .r13) q.q02 ∧ InXmm m .mm4 (reg m .r12) q.q13 ∧ InXmm m .mm5 (reg m .r9) q.q0123
  model : RdModel a d i x base tw ts padsW pads sp pf

/-- The walk's elements: the quad's. -/
def swEl (q : Quad) (n : Nat) : F192 := toF ([q.f0, q.f1, q.q01, q.q02, q.q13, q.q0123].getD n 0)

end

public section

section
variable [Kraken.Labels] {c : LCall} {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {el : Nat → F192} {at_ : List (Sym × List Nat)}

theorem isX_sound {env : Env} (ha : AtOk env el at_) {p : List Nat} {s : Sym} (h : isX at_ p s = true) : s.eval env = xorN (limbN el) p := by
  unfold isX at h
  split at h
  · rename_i l hl
    rw [nfA_sound (leavesE_sound ha) hl, eq_of_addT (of_decide_eq_true h), den_plainT]
  · cases h

theorem eltIs_get {x lo hi : Nat} (h : eltIs S at_ x lo hi = true) (h1 : lo + 32 ≤ 74480) (h2 : hi + 24 ≤ 74480) (ha : AtOk (arE m c rs ret) el at_) (hm : Match (arE m c rs ret) S m') {y : E} (hy : el x = toF y) :
    SplitAt m'.dmem (lf c.m0 lo) (lf c.m0 hi) y := by
  simp only [eltIs, Bool.and_eq_true] at h
  obtain ⟨⟨w0, w1⟩, w2⟩ := h
  obtain ⟨v0, p0, w0⟩ := wordIs_get w0 (by omega) hm
  obtain ⟨v1, p1, w1⟩ := wordIs_get w1 (by omega) hm
  obtain ⟨v2, p2, w2⟩ := wordIs_get w2 (by omega) hm
  rw [isX_sound ha p0, xorN_one, show limbN el (3 * x) = _ from limbN_at el x 0 (by decide), hy] at w0
  rw [isX_sound ha p1, xorN_one, limbN_at el x 1 (by decide), hy] at w1
  rw [isX_sound ha p2, xorN_one, limbN_at el x 2 (by decide), hy] at w2
  exact ⟨w0, by rw [lf8]; exact w1, w2⟩

theorem karIs_get {xs : List Nat} {lo mid cr : Nat} (h : karIs S at_ xs lo mid cr = true) (h1 : lo + 32 ≤ 74480) (h2 : mid + 32 ≤ 74480) (h3 : cr + 32 ≤ 74480) (ha : AtOk (arE m c rs ret) el at_)
    (hm : Match (arE m c rs ret) S m') {y : E} (hy : (sumE el xs).toE = y) : KarAt m'.dmem (lf c.m0 lo) (lf c.m0 mid) (lf c.m0 cr) y := by
  have hz : toF y = sumE el xs := by rw [← hy, toF_toE]
  simp only [karIs, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩ := h
  have l0 : xorN (limbN el) (limbs xs 0) = (toF y).c0 := (xorN_limbs (by decide) xs).trans (by rw [hz]; rfl)
  have l1 : xorN (limbN el) (limbs xs 1) = (toF y).c1 := (xorN_limbs (by decide) xs).trans (by rw [hz]; rfl)
  have l2 : xorN (limbN el) (limbs xs 2) = (toF y).c2 := (xorN_limbs (by decide) xs).trans (by rw [hz]; rfl)
  obtain ⟨v0, p0, w0⟩ := wordIs_get w0 (by omega) hm
  obtain ⟨v1, p1, w1⟩ := wordIs_get w1 (by omega) hm
  obtain ⟨v2, p2, w2⟩ := wordIs_get w2 (by omega) hm
  obtain ⟨v3, p3, w3⟩ := wordIs_get w3 (by omega) hm
  obtain ⟨v4, p4, w4⟩ := wordIs_get w4 (by omega) hm
  obtain ⟨v5, p5, w5⟩ := wordIs_get w5 (by omega) hm
  rw [isX_sound ha p0, l0] at w0
  rw [isX_sound ha p1, l1] at w1
  rw [isX_sound ha p2, l2] at w2
  rw [isX_sound ha p3, xorN_append, l0, l1] at w3
  rw [isX_sound ha p4, xorN_append, l0, l2] at w4
  rw [isX_sound ha p5, xorN_append, l1, l2] at w5
  exact ⟨w0, by rw [lf8]; exact w1, w2, by rw [lf8]; exact w3, w4, by rw [lf8]; exact w5⟩

end

/-- The new table's rows are in the scratch's first block. -/
theorem NewTab.half_sub {a : LayerArgs} {m0 m : MachineData} {h : Bool} {tw : TailStateW} {padsW : Array WRow} (H : NewTab a m0 h tw padsW m) (hz : a.table.2 = 7200 * nRows a) {q : BitVec 64}
    (hq : InRange (half a h).1 (38400 * tw.layout.len) q) : InRange a.table.1 (8 * a.table.2) q := by
  have h1 := H.room
  have h2 : tw.layout.len ≤ tw.layout.m * tw.layout.segments := by
    rw [show tw.layout.len = tw.layout.segments * tw.layout.live from rfl, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ H.live
  obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hq
  cases h
  · simp only [half] at h1 ⊢
    exact inRange_at (by omega)
  · simp only [half] at h1 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_at (by omega)

variable [Host] {rt : Runtime} {S : Nat} {a : LayerArgs} {d i k : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {base : PackState}
  {tw : TailStateW} {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}

/-- **The halves change places, and the quad is kept for a round.** -/
theorem SwapCut.step (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {st : MachineState} (H : SwapCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st.data)
    (hpc : st.pc = Host.addrOf (k + 6060)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6363) ∧ HeadCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st'.data) st := by
  refine H.pt.walkF hp he hpc 0 (rs := []) swRun rfl (by decide) trivial (by simp) trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  obtain ⟨s, hm, hl⟩ := W.raw
  simp only [toSW, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := hl
  have S1 : Same (FrB m0 (restR ++ [(704, 705), (192, 208), (256, 272), (352, 360), (512, 520), (800, 808), (288, 296), (456, 464), (64, 72), (160, 168), (1408, 1416)])) st.data.dmem s1.data.dmem :=
    L1.sameFr (c := a.call rt S m0) rfl (by decide)
  have sub : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ restR ++ [(704, 705), (192, 208), (256, 272), (352, 360), (512, 520), (800, 808), (288, 296), (456, 464), (64, 72), (160, 168), (1408, 1416)]) →
    Same (FrB m0 R) st.data.dmem s1.data.dmem := fun h q hq ↦ S1 q (hq.mem h)
  have hrest := H.rest.to (sub fun _ h ↦ List.mem_append_left _ h) fun q ⟨b, hb, hq⟩ ↦ (L1.keep q (H.pt.run.blk_keep he hb hq)).1
  have hz := H.rest.sizes
  have scr : ∀ {q}, InRange a.table.1 (8 * a.table.2) q ∨ InRange a.pads.1 76800 q → s1.data.dmem.get? q = st.data.dmem.get? q := fun {q} hq ↦ (L1.keep q (H.pt.run.scratch_keep he (by
    rcases hq with hq | hq
    · exact ⟨_, List.mem_cons_self .., hq⟩
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
      show InRange a.pads.1 (8 * a.pads.2) q
      rw [hz.2]
      exact hq))).1
  have w0 := fw_of (c := a.call rt S m0) (W.words (0, 1000, fL 656) (by simp [toSW]))
  have w1 := fw_of (c := a.call rt S m0) (W.words (0, 600, fL 848) (by simp [toSW]))
  have w2 := fw_of (c := a.call rt S m0) (W.words (0, 672, .reg .rax) (by simp [toSW]))
  have w3 := fw_of (c := a.call rt S m0) (W.words (0, 864, .reg .rcx) (by simp [toSW]))
  have w4 := fw_of (c := a.call rt S m0) (W.words (0, 48, .bin .shr .W64 (.reg .r11) (.lit 1)) (by simp [toSW]))
  have hhalf : (half a h).2 < 2 ^ 64 := by
    have h1 : a.table.1.toNat + 8 * a.table.2 ≤ 2 ^ 64 := (he.rsOk (a.table.1, 8 * a.table.2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_self ..)))))).1
    have h2 := hz.1
    cases h <;> simp only [half] <;> omega
  have hmlt := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 H.table.layout.1
  have e0 : (Sym.eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) (fL 656)).toNat = (half a (!h)).2 := by
    rw [fL_eval' (c := a.call rt S m0) H.old.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 H.old.2)]
  have e2 : (Sym.eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) (.reg .rax)).toNat = (half a h).2 := by
    show (reg st.data .rax).toNat = _
    rw [H.rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhalf]
  have e3 : Sym.eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) (.reg .rcx) = (half a h).1 := H.rcx
  have e4 : (Sym.eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) (.bin .shr .W64 (.reg .r11) (.lit 1))).toNat = tw.layout.m / 2 := by
    show (BinOp.apply .shr .W64 (reg st.data .r11) (BitVec.ofNat 64 1)).toNat = _
    rw [H.r11]
    simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt,
      show NativeRustcX64.Sym.shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl, Nat.shiftRight_eq_div_pow, pow_one]
  rw [e0] at w0
  rw [fL_eval (c := a.call rt S m0) H.old.1] at w1
  rw [e2] at w2
  rw [e3] at w3
  rw [e4] at w4
  have hT : TableOk a m0 h tw padsW s1.data := ⟨⟨w3, w2⟩, ⟨w1, w0⟩, H.table.room, H.table.live,
    ⟨fwSame S1 (by decide) H.table.layout.1, fwSame S1 (by decide) H.table.layout.2.1, fwSame S1 (by decide) H.table.layout.2.2, w4⟩,
    rowsSame (X := InRange (half a h).1 (38400 * tw.layout.len)) (fun q hq ↦ scr (.inl (H.table.half_sub hz.1 hq))) H.table.rows fun _ hi ↦ inRange_at hi,
    ⟨fwSame S1 (by decide) H.table.padWords.1, fwSame S1 (by decide) H.table.padWords.2.1, fwSame S1 (by decide) H.table.padWords.2.2⟩,
    rowsSame (X := InRange a.pads.1 76800) (fun q hq ↦ scr (.inr hq)) H.table.padRows fun _ hi ↦ inRange_at hi⟩
  refine .done _ ⟨W.stop, p1, H.range, ⟨hrest, hT⟩, ⟨fwSame S1 (by decide) H.flag, fun q hq ↦ ?_⟩, H.v0.congr S1 (by decide) (by decide) (by decide), H.v1.congr S1 (by decide) (by decide) (by decide),
    ⟨?_, fun q hq ↦ (W.kept (by simp [toSW])).trans (H.quad q hq).2.2.2.1.2.2, (W.regs (.r14, .reg .rsi) (by simp [toSW])).trans H.rsi, (W.kept (by simp [toSW])).trans H.r15⟩,
    ⟨lane_eq hm (by decide) q6 rfl, lane_eq hm (by decide) q7 rfl⟩, H.model⟩
  · obtain ⟨⟨a0, a1, a2⟩, ⟨w, hw, b0, b1, b2⟩, ⟨w', hw', c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨f0, f1, f2⟩, ⟨g0, g1, g2⟩⟩ := H.quad q hq
    have one : ∀ {s : Sym} {n j : Nat} (hj : j < 3) {v : BitVec 64}, s.eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) = v → v = limb (swEl q n) j →
      s.eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) = xorN (limbN (swEl q)) [3 * n + j] := fun hj _ e1 e2 ↦ by rw [xorN_one, limbN_at _ _ _ hj, e1, e2]
    have hat : AtOk (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) (swEl q) swL :=
      .cons (one (n := 0) (j := 0) (by decide) a0 rfl) (.cons (one (n := 0) (j := 1) (by decide) a1 rfl) (.cons (one (n := 0) (j := 2) (by decide) a2 rfl)
      (.cons (one (n := 1) (j := 0) (by decide) b0 rfl) (.cons (one (n := 1) (j := 1) (by decide) b1 rfl) (.cons (one (n := 1) (j := 2) (by decide) (fL_eval (c := a.call rt S m0) hw) b2)
      (.cons (one (n := 2) (j := 0) (by decide) c0 rfl) (.cons (one (n := 2) (j := 1) (by decide) c1 rfl) (.cons (one (n := 2) (j := 2) (by decide) (fL_eval (c := a.call rt S m0) hw') c2)
      (.cons (one (n := 3) (j := 0) (by decide) d0 rfl) (.cons (one (n := 3) (j := 1) (by decide) d1 rfl) (.cons (one (n := 3) (j := 2) (by decide) d2 rfl)
      (.cons (one (n := 4) (j := 0) (by decide) f0 rfl) (.cons (one (n := 4) (j := 1) (by decide) f1 rfl) (.cons (one (n := 4) (j := 2) (by decide) f2 rfl)
      (.cons (one (n := 5) (j := 0) (by decide) g0 rfl) (.cons (one (n := 5) (j := 1) (by decide) g1 rfl) (.cons (one (n := 5) (j := 2) (by decide) g2 rfl) .nil)))))))))))))))))
    have z : (⟨0, 0, 0⟩ : F192).toE = 0 := toE_zero
    refine ⟨eltIs_get q0 (by decide) (by decide) hat hm rfl, eltIs_get q1 (by decide) (by decide) hat hm rfl, karIs_get q2 (by decide) (by decide) (by decide) hat hm ?_, karIs_get q3 (by decide) (by decide) (by decide) hat hm ?_,
      karIs_get q4 (by decide) (by decide) (by decide) hat hm ?_, karIs_get q5 (by decide) (by decide) (by decide) hat hm ?_⟩ <;>
    · simp only [RowsSums.sumE, List.foldr_cons, List.foldr_nil, toE_add, z, add_zero, swEl, toE_toF, List.getD_cons_zero, List.getD_cons_succ, ← add_assoc]
  · refine (W.regs (.r12, .ptr 0 (.ofNat 1696)) (by simp [toSW])).trans ?_
    rw [show lf m0 1680 = (a.call rt S m0).l + BitVec.ofNat 64 1696 from lf_eq (a.call rt S m0) 1680]
    exact ev_ptr0 1696

end

#guard_axioms SwapCut.step

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
