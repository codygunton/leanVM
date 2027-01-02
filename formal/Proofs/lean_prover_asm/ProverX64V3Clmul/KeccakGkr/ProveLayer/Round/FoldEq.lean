module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroEnd
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PassModel
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Vars
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Alloc
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# A fold of the table, its weights (x86-64)

- `FoldKeep`: the facts that the steps of a fold keep, and its numbers in the frame: the next point, the new layout, the old one;
- `TurnCut.weights`: from `.L603` (`6735`) over the numbers and the call of `eq_table` on the challenges that the table does not have, to `FoldA` (`6817`), or to a refused allocation;
- `FoldA.poly`: the weights go to the power basis, in a block of their own, and `eq_table`'s block is freed, to `FoldB` (`6888`), or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt drive)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **What the steps of a fold keep**, after the challenge `ch` of round `i`: the table is still the old one, and the frame has the fold's numbers. -/
structure FoldKeep [Host] (a : LayerArgs) (i : Nat) (m0 : MachineData) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (m : MachineData) : Prop where
  held : RdHeld a m0 P h (nextSt x ch) (tw.bound ++ [ch]) tw padsW m
  next : FW m0 m 1504 (nextL tw.layout (tw.bound ++ [ch])).m ∧ FW m0 m 1512 (nextL tw.layout (tw.bound ++ [ch])).live ∧ FW m0 m 1520 (nextL tw.layout (tw.bound ++ [ch])).segments
  old : FW m0 m 1736 tw.layout.m ∧ FW m0 m 1744 tw.layout.live ∧ FW m0 m 1752 tw.layout.segments
  round : FW m0 m 384 (i + 2) ∧ FW m0 m 736 (i + 1)
  /-- The point after the next round, and where it is. -/
  point : FW m0 m 96 (a.claim.point.length - (i + 2)) ∧ (i + 2 ≤ a.claim.point.length → FW m0 m 256 (a.pb.1 + BitVec.ofNat 64 (24 * (i + 2))).toNat)

/-- The frame's ranges that it speaks of. -/
abbrev fdR : List (Nat × Nat) := heldR ++ [(1504, 1528), (1736, 1760), (384, 392), (736, 744), (96, 104), (256, 264)]

/-- **The weights of the challenges** (`6817`): `eq_table`'s block `buf`, its `Vec` at `49856`. Conditions not shown together. -/
structure FoldA [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (buf : BitVec 64) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines ((buf, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length) sp pf pv σ 16 m
  keep : FoldKeep a i m0 P h x ch tw padsW m
  vec : FW m0 m 49856 (2 ^ (tw.bound.length + 1)) ∧ FW m0 m 49864 buf.toNat ∧ FW m0 m 49872 (2 ^ (tw.bound.length + 1))
  eqs : ∀ b < 2 ^ (tw.bound.length + 1), ElemAt m.dmem (buf + BitVec.ofNat 64 (24 * b)) ((eqTable (tw.bound ++ [ch])).getD b 0)

/-- **The weights in the power basis** (`6888`): the block `pw`, its `Vec` at `1528`. Conditions not shown together. -/
structure FoldB [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw : BitVec 64) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines ((pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length) sp pf pv σ 16 m
  keep : FoldKeep a i m0 P h x ch tw padsW m
  vec : FW m0 m 1528 (2 ^ (tw.bound.length + 1)) ∧ FW m0 m 1536 pw.toNat ∧ FW m0 m 1544 (2 ^ (tw.bound.length + 1))
  eqw : ∀ b < 2 ^ (tw.bound.length + 1), ∀ k < 3, WordAt m.dmem (pw + BitVec.ofNat 64 (24 * b + 8 * k)) 8 (toPolyWords (basisAt x.s) ((eqTable (tw.bound ++ [ch])).getD b 0) k)
  r13 : reg m .r13 = lf m0 1552

end

public section

/-! ## The calls -/

theorem fold_eq_site : (6816, some Field.MultilinearEqTable.entryLabel) ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem fold_malloc_site : (6825, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem fold_malloc_null : ∃ lv, run Rows.layerCode jumpTargets [] 6826 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10626 8].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

/-- The word of a `usize`. -/
theorem word_usize {d : DataMem} {p : BitVec 64} {v : Nat} (h : ProverAsm.Statement.Commit.UsizeAt d p v) : WordAt d p 8 v := by
  obtain ⟨hv, hb⟩ := h
  rw [show v.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 v) from rfl, NativeRustcX64.Hasher.wordBytes_ofBitVec] at hb
  have : KeccakF.WordAt d p (BitVec.ofNat 64 v) := fun i hi ↦ by
    have hi : i < 8 := by simpa using hi
    have := hb i (by simpa using hi)
    rw [List.getElem_map, List.getElem_range] at this
    exact this.trans (by simp)
  have := wordAt_of_kw this
  rwa [nat64 hv] at this

/-! ## The numbers -/

section
variable [Kraken.Labels] {env : Env}

/-- A step to the next layout, as the code computes it. -/
theorem nx_eval {M V G : Sym} {m v g : Nat} (hM : M.eval env = BitVec.ofNat 64 m) (hV : V.eval env = BitVec.ofNat 64 v) (hG : G.eval env = BitVec.ofNat 64 g) (h1 : m < 2 ^ 64) (h2 : v < 2 ^ 64) :
    let L := (⟨m, v, g⟩ : ProverAsm.Model.KeccakGkr.Layer.Rows).next
    (nxM M G).eval env = BitVec.ofNat 64 L.m ∧ (nxV M V G).eval env = BitVec.ofNat 64 L.live ∧ (nxS M G).eval env = BitVec.ofNat 64 L.segments := by
  have hc : decide (M.eval env = BitVec.ofNat 64 2) = decide (m = 2) := by
    rw [hM]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [nat64 h1, nat64 (by decide)] at this
  have hs : ∀ n < 2 ^ 64, BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n / 2) := fun n hn ↦ by
    simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, show NativeRustcX64.Sym.shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [nat64 (by omega)]
    show ((BitVec.ofNat 64 n) >>> 1).toNat = _
    rw [BitVec.toNat_ushiftRight, nat64 hn, Nat.shiftRight_eq_div_pow, pow_one]
  have e1 : (nxM M G).eval env = if decide (M.eval env = BitVec.ofNat 64 2) = true then G.eval env else BinOp.apply .shr .W64 (M.eval env) (BitVec.ofNat 64 1) := rfl
  have e2 : (nxV M V G).eval env = if decide (M.eval env = BitVec.ofNat 64 2) = true then G.eval env else V.eval env - BinOp.apply .shr .W64 (V.eval env) (BitVec.ofNat 64 1) := rfl
  have e3 : (nxS M G).eval env = if decide (M.eval env = BitVec.ofNat 64 2) = true then BitVec.ofNat 64 1 else G.eval env := rfl
  rw [e1, e2, e3, hc, hM, hV, hG, hs m h1, hs v h2]
  unfold ProverAsm.Model.KeccakGkr.Layer.Rows.next
  by_cases h : m = 2
  · subst h; exact ⟨rfl, rfl, rfl⟩
  · rw [decide_eq_false h, ite_eq_right h]
    refine ⟨rfl, ?_, rfl⟩
    show BitVec.ofNat 64 v - BitVec.ofNat 64 (v / 2) = BitVec.ofNat 64 ((v + 1) / 2)
    apply BitVec.eq_of_toNat_eq
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [nat64 h2, nat64 (by omega)]; omega), nat64 h2, nat64 (by omega), nat64 (by omega)]
    omega

end

section
variable [Host] {k S Sl : Nat} {rt : Runtime} {a : LayerArgs} {d i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {buf : BitVec 64} {st : MachineState} {m m' : MachineData}

theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.RdHeld.eff {bd : List E} {x : LayerState} (H : RdHeld a m0 P h x bd tw padsW m) {W : List (Nat × Nat)} (E : Eff (a.call rt S m0) (allK a P) W m.dmem m'.dmem) (hW : offR heldR W = true) :
    RdHeld a m0 P h x bd tw padsW m' := by
  refine H.to (E.fr hW) fun q hq ↦ ?_
  rcases hq with hq | hq | hq
  · exact E.bls (fun b hb ↦ List.mem_append_left _ hb) q hq
  · exact E.blk (b := (a.table.1, 8 * a.table.2)) (by simp [allK]) q (H.half_sub hq)
  · refine E.blk (b := (a.pads.1, 8 * a.pads.2)) (by simp [allK]) q ?_
    show InRange a.pads.1 (8 * a.pads.2) q
    rw [H.sizes.2]
    exact hq

theorem FoldKeep.eff (H : FoldKeep a i m0 P h x ch tw padsW m) {W : List (Nat × Nat)} (E : Eff (a.call rt S m0) (allK a P) W m.dmem m'.dmem) (hW : offR fdR W = true) : FoldKeep a i m0 P h x ch tw padsW m' := by
  have hd : Same (FrB m0 fdR) m.dmem m'.dmem := E.fr hW
  exact ⟨H.held.eff E (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)), ⟨fwSame hd (by decide) H.next.1, fwSame hd (by decide) H.next.2.1, fwSame hd (by decide) H.next.2.2⟩,
    ⟨fwSame hd (by decide) H.old.1, fwSame hd (by decide) H.old.2.1, fwSame hd (by decide) H.old.2.2⟩, ⟨fwSame hd (by decide) H.round.1, fwSame hd (by decide) H.round.2⟩,
    ⟨fwSame hd (by decide) H.point.1, fun hi ↦ fwSame hd (by decide) (H.point.2 hi)⟩⟩

/-- **The fold's numbers.** -/
theorem TurnCut.nums (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (H : TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 6735)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtCall k (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ Field.MultilinearEqTable.entryLabel 6817 st' ∧ FoldKeep a i m0 P h x ch tw padsW st'.data ∧
      reg st'.data .rdi = (a.call rt S m0).l + BitVec.ofNat 64 49872 ∧ reg st'.data .rsi = P.bound ∧ reg st'.data .rdx = BitVec.ofNat 64 (tw.bound.length + 1)) st := by
  have key : ∀ L, tw.bound.length = L → (∃ lv, run code jumpTargets [] 6735 (sS [] [] [] [(.rdx, .lit (L + 1)), (.rbx, .lit L)] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toFA L].any (·.ok lf)) = true) →
      (∀ env : Env, (fL 800).eval env = BitVec.ofNat 64 tw.layout.m → (fL 288).eval env = BitVec.ofNat 64 tw.layout.live → (fL 456).eval env = BitVec.ofNat 64 tw.layout.segments →
        (toL L).1.eval env = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).m ∧ (toL L).2.1.eval env = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).live ∧
          (toL L).2.2.eval env = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).segments ∧ (nextL tw.layout (tw.bound ++ [ch])).m < 2 ^ 64 ∧ (nextL tw.layout (tw.bound ++ [ch])).live < 2 ^ 64 ∧
          (nextL tw.layout (tw.bound ++ [ch])).segments < 2 ^ 64) → Eventually (step1 Host.exe) (fun st' ↦ AtCall k (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ Field.MultilinearEqTable.entryLabel 6817 st' ∧ FoldKeep a i m0 P h x ch tw padsW st'.data ∧
      reg st'.data .rdi = (a.call rt S m0).l + BitVec.ofNat 64 49872 ∧ reg st'.data .rsi = P.bound ∧ reg st'.data .rdx = BitVec.ofNat 64 (tw.bound.length + 1)) st := by
    intro L hL hrun hnx
    have hN := he.point_lt
    have hN : 24 * a.claim.point.length ≤ 2 ^ 64 := hN
    have hi := H.range.2
    refine H.pt.walkS hp he hpc 6817 (w := []) (r := []) hrun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
      (fun _ h ↦ absurd h List.not_mem_nil) ⟨H.rdx.trans (by rw [hL]; rfl), H.rbx.trans (by rw [hL]; rfl), trivial⟩ trivial trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
    obtain rfl := List.mem_singleton.mp hT
    set env := sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6817)).toBitVec with hEnv
    have E1 : Eff (a.call rt S m0) (allK a P) [(0, 16), (1520, 1544), (1752, 1776), (752, 760), (400, 408), (112, 120), (272, 280)] st.data.dmem s1.data.dmem :=
      walk_eff he H.pt.run L1 (allK_kept fun _ h ↦ h) fun _ h ↦ absurd h List.not_mem_nil
    have T0 := H.held.table
    have e1 : (fL 800).eval env = _ := fl_eval (c := a.call rt S m0) T0.layout.1
    have e2 : (fL 288).eval env = _ := fl_eval (c := a.call rt S m0) T0.layout.2.1
    have e3 : (fL 456).eval env = _ := fl_eval (c := a.call rt S m0) T0.layout.2.2.1
    have e4 : (fL 152).eval env = _ := fl_eval (c := a.call rt S m0) H.held.words1.nPoint
    have e5 : (fL 384).eval env = _ := fl_eval (c := a.call rt S m0) H.round.1
    have e6 : i2.eval env = BitVec.ofNat 64 (i + 2) := by
      show BitVec.ofNat 64 2 + (fL 384).eval env = _
      rw [e5, ← BitVec.ofNat_add, Nat.add_comm]
    have e7 : noC.eval env = decide (a.claim.point.length < i + 2) := by
      show decide ((fL 152).eval env < i2.eval env) = _
      rw [e4, e6]
      refine decide_eq_decide.mpr ?_
      rw [BitVec.lt_def, nat64 (by omega), nat64 (by omega)]
    obtain ⟨n1, n2, n3, b1, b2, b3⟩ := hnx env e1 e2 e3
    have w : ∀ {o : Nat} {v : Sym} {y : Nat}, (0, o + 16, v) ∈ (toFA L).words → v.eval env = BitVec.ofNat 64 y → y < 2 ^ 64 → FW m0 s1.data o y := fun {o v y} hv he hy ↦ by
      have := fw_of (c := a.call rt S m0) (W.wordS (r := 0) hv rfl he)
      rwa [nat64 hy] at this
    have lt : ∀ {o v : Nat}, FW m0 st.data o v → v < 2 ^ 64 := fun h ↦ ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 h
    refine .done _ ⟨⟨p1, W.stop.1, W.stop.2⟩, ⟨H.held.eff E1 (by decide), ⟨w (by simp [toFA]) n1 b1, w (by simp [toFA]) n2 b2, w (by simp [toFA]) n3 b3⟩,
      ⟨w (by simp [toFA]) e1 (lt T0.layout.1), w (by simp [toFA]) e2 (lt T0.layout.2.1), w (by simp [toFA]) e3 (lt T0.layout.2.2.1)⟩, ⟨w (by simp [toFA]) e6 (by omega), w (v := .reg .r14) (by simp [toFA]) H.regs.r14 (by omega)⟩, ?_, fun hi2 ↦ ?_⟩,
      (W.regs (.rdi, .ptr 0 49872) (by simp [toFA])).trans (ev_ptr0 49872), (W.regs (.rsi, .reg .rsi) (by simp [toFA])).trans H.rsi, (W.regs (.rdx, .lit (L + 1)) (by simp [toFA])).trans (by rw [hL]; rfl)⟩
    · refine w (v := .ite (.not noC) (.bin .sub .W64 (fL 152) i2) (.lit 0)) (by simp [toFA]) ?_ (by omega)
      show (if (!noC.eval env) = true then (fL 152).eval env - i2.eval env else BitVec.ofNat 64 0) = _
      rw [e7, e4, e6]
      by_cases hc : a.claim.point.length < i + 2
      · rw [decide_eq_true hc, show a.claim.point.length - (i + 2) = 0 by omega]; rfl
      · rw [decide_eq_false hc]
        show BitVec.ofNat 64 a.claim.point.length - BitVec.ofNat 64 (i + 2) = _
        apply BitVec.eq_of_toNat_eq
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [nat64 (by omega), nat64 (by omega)]; omega), nat64 (by omega), nat64 (by omega), nat64 (by omega)]
    · refine fw_of (c := a.call rt S m0) (o := 256) (W.wordS (r := 0) (o := 272) (v := .ite noC (.lit 8) (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .add .W64 i2 (.bin .mul .W64 i2 (.lit 2))) (.lit 8)))) (by simp [toFA]) rfl ?_)
      show (if noC.eval env = true then BitVec.ofNat 64 8 else reg st.data .r15 + (i2.eval env + i2.eval env * BitVec.ofNat 64 2) * BitVec.ofNat 64 8) = _
      rw [e7, decide_eq_false (by omega), e6, H.regs.r15]
      show _ + (BitVec.ofNat 64 (i + 2) + BitVec.ofNat 64 (i + 2) * 2#64) * 8#64 = _
      rw [Round.tri_toNat]
  have hlay := H.held.table.layout
  have lt : ∀ {o v : Nat}, FW m0 st.data o v → v < 2 ^ 64 := fun h ↦ ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 h
  have l1 := lt hlay.1; have l2 := lt hlay.2.1; have l3 := lt hlay.2.2.1
  have nl : ∀ {L : ProverAsm.Model.KeccakGkr.Layer.Rows}, L.m < 2 ^ 64 → L.live < 2 ^ 64 → L.segments < 2 ^ 64 → L.next.m < 2 ^ 64 ∧ L.next.live < 2 ^ 64 ∧ L.next.segments < 2 ^ 64 := fun {L} h1 h2 h3 ↦ by
    unfold ProverAsm.Model.KeccakGkr.Layer.Rows.next
    split <;> dsimp only <;> omega
  rcases hb : tw.bound with _ | ⟨c, bs⟩
  · have hn : ∀ L : ProverAsm.Model.KeccakGkr.Layer.Rows, nextL L (tw.bound ++ [ch]) = L.next := fun L ↦ by rw [hb]; rfl
    rw [← hb]
    refine key 0 (by rw [hb]; rfl) faRun0 fun env e1 e2 e3 ↦ ?_
    obtain ⟨g1, g2, g3⟩ := nx_eval e1 e2 e3 l1 l2
    rw [hn]
    exact ⟨g1, g2, g3, nl l1 l2 l3⟩
  · have hbs : bs = [] := by
      have := H.core.bound_le
      rw [hb, List.length_cons] at this
      exact List.length_eq_zero_iff.mp (by omega)
    have hn : ∀ L : ProverAsm.Model.KeccakGkr.Layer.Rows, nextL L (tw.bound ++ [ch]) = L.next.next := fun L ↦ by rw [hb, hbs]; rfl
    rw [← hb]
    refine key 1 (by rw [hb, hbs]; rfl) faRun1 fun env e1 e2 e3 ↦ ?_
    obtain ⟨g1, g2, g3⟩ := nx_eval e1 e2 e3 l1 l2
    obtain ⟨k1, k2, k3⟩ := nl l1 l2 l3
    obtain ⟨q1, q2, q3⟩ := nx_eval g1 g2 g3 k1 k2
    rw [hn]
    exact ⟨q1, q2, q3, nl k1 k2 k3⟩

/-- **The weights of the challenges.** -/
theorem TurnCut.weights {Sc : Nat} (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc) (hSe : ∀ j < 59, Fits (a.call rt S m0) (frameSize + stackFor j Sc)) (hp : NativeRustcX64.Placed ProverProveLayer.code k)
    (he : LEntry (a.call rt S m0)) (H : TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 6735)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6817) ∧ ∃ lines' σ' buf, FoldA rt S a i m0 lines' P h x ch tw padsW sp pf pv σ' buf st'.data) st := by
  refine bindR ((H.nums hp he hpc).mono fun _ h ↦ .inl h) fun s1 ⟨A1, K1, rdi, rsi, rdx⟩ _ ↦ ?_
  have hb : (P.bound, 48) ∈ P.blocks a.claim.point.length := by simp [Ptrs3.blocks]
  have hx : (tw.bound ++ [ch]).length = tw.bound.length + 1 := by rw [List.length_append]; rfl
  have hL := H.core.bound_le
  have hf := hSe (tw.bound.length + 1) (by omega)
  refine A1.eqTable heq hSc he (.refl _) (i := 6816) fold_eq_site (xs := tw.bound ++ [ch]) (by rw [hx]; omega) (by rw [hx]; exact hf) (o := 49872) rdi (by decide) (by decide) (a := P.bound) rsi (by rw [hx]; exact rdx)
    (by rw [hx]; exact A1.run.block_area he A1.rsp A1.df hf hb (show 24 * (tw.bound.length + 1) ≤ 48 by omega)) (.inl ?_) (fun j hj ↦ ?_) fun s2 σ2 l' buf A2 K2 w0 w8 w16 hE _ _ _ ↦ ?_
  · refine ProverX64V3Clmul.KeccakGkr.Prove.apart_of_bytes (by decide) (by rw [hx]; omega) fun j hj hin ↦ ?_
    obtain ⟨t, ht, e⟩ := eq_add_of_inRange hin
    rw [Prove.add_add_ofNat] at e
    refine (A1.run.block_off he hb (inRange_of_lt P.bound (show j < 48 by rw [hx] at hj; omega))).1 ?_
    rw [e]
    exact he.stk_ret (he.frameOk.1.frame_stack (o := 49872 + t) (show _ < 74480 by omega))
  · obtain ⟨e0, e1, e2⟩ := K1.held.bound.2 j hj
    dsimp only at e0 e1 e2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at e0 e1 e2
    exact ⟨wordAt_of_kw e0, wordAt_of_kw e1, wordAt_of_kw e2⟩
  rw [hx] at A2 w0 w16 hE
  have E2 : Eff (a.call rt S m0) (allK a P) [(0, 16), (49872, 49896)] s1.data.dmem s2.data.dmem := K2.lst.eff fun b hb q hq ↦ by
    have hk := allK_kept (m0 := m0) (rt := rt) (S := S) (fun _ h ↦ h) b hb
    have hsh : ¬(a.call rt S m0).X.Shared lines s1.data.dmem q := hk.elim (fun h ↦ (A1.run.blOff b h q hq).1) fun h ↦ A1.run.stackX q (.inr (.inr (.inr ⟨b, h, hq⟩)))
    exact ⟨hk.keep he A1.run hq, fun h ↦ hsh (.inl (.inr (.inr h))), fun h ↦ hsh (.inl (h.resolve_right id))⟩
  refine .done _ (.inl ⟨A2.pc, l', σ2, buf, A2.toBase, K1.eff E2 (by decide), ⟨fw_of (c := a.call rt S m0) w0, fw_of (c := a.call rt S m0) w8, fw_of (c := a.call rt S m0) w16⟩, fun j hj ↦ ?_⟩)
  obtain ⟨b0, b1, b2⟩ := hE j hj
  rw [ProverAsm.Mle.eqTable_getD _ (by rw [hx]; exact hj)]
  exact ⟨word_kw b0, word_kw b1, word_kw b2⟩

/-! ## The power basis -/

end

section
variable [Kraken.Labels] {env : Env} {f : ProverAsm.FieldE.F192} {e : Nat} {tb : ℕ → ℕ → Limbs}

theorem yZ_val (hv : ∀ t < 3, env.load 2 (24 * e + 8 * t) 8 = toLimbs f t) {j : Nat} (hj : j < 24) : ((yZ e j).eval env).toNat = (toLimbs f (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff := by
  show ((UnOp.zext .W8).apply .W32 (BinOp.apply .shr .W64 (env.load 2 (24 * e + 8 * (j / 8)) 8) _)).toNat = _
  rw [zext8_toNat, hv _ (by omega), show (Sym.lit (256 * (j / 32) + 8 * (j % 8))).eval env = BitVec.ofNat 64 _ from rfl, shr_lit72 _ (by omega)]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm

theorem yI_lt (hv : ∀ t < 3, env.load 2 (24 * e + 8 * t) 8 = toLimbs f t) {j : Nat} (hj : j < 24) : ((yI e j).eval env).toNat < 766 := by
  have hz := yZ_val hv hj
  have hb : (toLimbs f (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have := (ProveLayer.tri_toNat (a := (yZ e j).eval env) (by rw [hz]; exact hb)).1
  show (BinOp.apply .add .W64 ((yZ e j).eval env) (BinOp.apply .mul .W64 ((yZ e j).eval env) (BitVec.ofNat 64 2))).toNat < 766
  rw [this, hz]; omega

/-- **The code's `24` lookups** are `to_poly`'s. -/
theorem yS_val (hv : ∀ t < 3, env.load 2 (24 * e + 8 * t) 8 = toLimbs f t)
    (ht : Layer.RoundAdd.WordsAt env.mem0 (env.base 3) (3 * 256 * 24) fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat) {t : Nat} (h3 : t < 3) : ∀ n ≤ 24, (yS e t n).eval env = (List.range n).foldl (fun p k ↦
      xorL p (tb k (((toLimbs f (k / 8)) >>> (8 * (k % 8))).toNat &&& 0xff))) (fun _ ↦ 0#64) t := by
  intro n
  induction n with
  | zero => exact fun _ ↦ rfl
  | succ n ih =>
    intro hn
    have hz := yZ_val hv (j := n) (by omega)
    set b := (toLimbs f (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff with hb
    have hb256 : b < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
    have hidx : ((Sym.bin .mul .W64 (yI e n) (.lit 8)).eval env).toNat = 24 * b := by
      rw [← hz]; exact (ProveLayer.tri_toNat (by rw [hz]; exact hb256)).2
    have hw := ht.2 (768 * n + 3 * b + t) (by omega)
    dsimp only at hw
    rw [show (768 * n + 3 * b + t) / 768 = n by omega, show (768 * n + 3 * b + t) % 768 / 3 = b by omega, show (768 * n + 3 * b + t) % 3 = t by omega, show 8 * (768 * n + 3 * b + t) = 6144 * n + 24 * b + 8 * t by omega] at hw
    have hl : (yL e t n).eval env = tb n b t := by
      show env.load 3 (6144 * n + 8 * t + ((Sym.bin .mul .W64 (yI e n) (.lit 8)).eval env).toNat) 8 = _
      rw [hidx, show 6144 * n + 8 * t + 24 * b = 6144 * n + 24 * b + 8 * t by omega]
      exact KeccakF.load_of_wordAt (word_kw hw)
    show (yS e t n).eval env ^^^ (yL e t n).eval env = _
    rw [ih (by omega), hl, List.range_succ, List.foldl_append]
    rfl

end

section
variable [Host] {k S Sl : Nat} {rt : Runtime} {a : LayerArgs} {d i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {buf : BitVec 64} {st : MachineState} {m m' : MachineData}

/-- **The weights in the power basis.** -/
theorem FoldA.poly (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hL : tw.bound.length ≤ 1) (H : FoldA rt S a i m0 lines P h x ch tw padsW sp pf pv σ buf st.data)
    (hpc : st.pc = Host.addrOf (k + 6817)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6888) ∧ ∃ σ' pw, FoldB rt S a i m0 lines P h x ch tw padsW sp pf pv σ' pw st'.data) st := by
  obtain ⟨N, hN, h24, fb, fc⟩ : ∃ N, 2 ^ (tw.bound.length + 1) = N ∧ (N = 2 ∨ N = 4) ∧
      (∃ lv, run code jumpTargets [] 6817 (sS [.got "malloc"] [] [] [] [] [] [] [⟨0, 49888, 8, .lit N⟩] []) = some lv ∧ lv.all (fun lf ↦ [toFB N].any (·.ok lf)) = true) ∧
      (∃ lv, run code jumpTargets [6883, 10623] 6826 (fcS N) = some lv ∧ lv.all (fun lf ↦ (toFC N).any (·.ok lf)) = true) := by
    rcases Nat.lt_or_ge tw.bound.length 1 with h1 | h1
    · exact ⟨2, by rw [show tw.bound.length = 0 by omega]; rfl, .inl rfl, fbRun0, fcRun0⟩
    · exact ⟨4, by rw [show tw.bound.length = 1 by omega]; rfl, .inr rfl, fbRun1, fcRun1⟩
  have hN64 : (BitVec.ofNat 64 N).toNat = N := nat64 (by omega)
  obtain ⟨pt, K0, ⟨v1, v2, v3⟩, hE⟩ := H
  rw [hN] at pt v1 v3 hE
  refine pt.walkS hp he hpc 6826 (fx := [.got "malloc"]) (w := []) (r := []) fb rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial ⟨kn_fr (c := a.call rt S m0) (o := 49872) (v := BitVec.ofNat 64 N) (by rw [hN64]; exact v3), trivial⟩ trivial fun T hT s1 W1 p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have hkb : ∀ b ∈ (buf, 24 * N) :: allK a P, KeptB (a.call rt S m0) ((buf, 24 * N) :: P.blocks a.claim.point.length) b := zK_kept
  have E1 : Eff (a.call rt S m0) ((buf, 24 * N) :: allK a P) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he pt.run L1 hkb fun _ h ↦ absurd h List.not_mem_nil
  have A1 : AtCall k (a.call rt S m0) lines _ sp pf pv σ "malloc" 6826 s1 := ⟨p1, W1.stop.1, W1.stop.2⟩
  have r12 : reg s1.data .r12 = BitVec.ofNat 64 N := W1.regs (.r12, .lit N) (by simp [toFB])
  have r13 : reg s1.data .r13 = lf m0 1552 := (W1.regs (.r13, fL 1208) (by simp [toFB])).trans (fl_eval64 (c := a.call rt S m0) K0.held.roundOk.field)
  have r15 : reg s1.data .r15 = buf := (W1.regs (.r15, fL 49864) (by simp [toFB])).trans (fl_eval64 (c := a.call rt S m0) v2)
  refine A1.malloc L hp he W1.reach (i := 6825) (n := 24 * N) (by rw [show reg s1.data .rdi = BitVec.ofNat 64 (24 * N) from W1.regs (.rdi, .lit (24 * N)) (by simp [toFB])]; exact nat64 (by omega)) (by omega) fold_malloc_site (e := 10626) (v := 8) (by decide)
    fold_malloc_null fun s2 σ2 A2 hne K2 _ _ re2 ↦ ?_
  set pw := reg s2.data .rax with hpw
  have E2 : Eff (a.call rt S m0) ((buf, 24 * N) :: allK a P) [(0, 16)] st.data.dmem s2.data.dmem := E1.trans (K2.lst.eff fun b hb q hq ↦ ⟨(hkb b hb).keep he p1.run hq, id, id⟩)
  have hEff : ∀ {d1 d2 : DataMem} {W : List (Nat × Nat)}, Eff (a.call rt S m0) ((buf, 24 * N) :: allK a P) W d1 d2 → Eff (a.call rt S m0) (allK a P) W d1 d2 := fun E q hq ↦ E q (hq.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩)
  have K2' := K0.eff (hEff E2) (by decide)
  have hE2 : ∀ b < N, ElemAt s2.data.dmem (buf + BitVec.ofNat 64 (24 * b)) ((eqTable (tw.bound ++ [ch])).getD b 0) := fun b hb ↦ elemSame (E2.blk (b := (buf, 24 * N)) (List.mem_cons_self ..)) (hE b hb) fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_of_lt _ (show _ < 24 * N by omega)
  have cs : ∀ r ∈ [Reg64.r12, .r13, .r15], reg s2.data r = reg s1.data r := fun r hr ↦ K2.regs r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rfl)
  -- The regions of the walk.
  have bw : (pw, 24 * N) ∈ (pw, 24 * N) :: (buf, 24 * N) :: P.blocks a.claim.point.length := List.mem_cons_self ..
  have be : (buf, 24 * N) ∈ (pw, 24 * N) :: (buf, 24 * N) :: P.blocks a.claim.point.length := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hb0 : (P.basis, 147456) ∈ P.blocks a.claim.point.length := by simp [Ptrs3.blocks, Ptrs2.blocks]
  have bb : (P.basis, 147456) ∈ (pw, 24 * N) :: (buf, 24 * N) :: P.blocks a.claim.point.length := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb0)
  have hap := List.pairwise_cons.mp A2.run.blApart
  set env := sE s2.data (a.call rt S m0) [] [(pw, 24 * N)] [(buf, 24 * N), (P.basis, 147456)] (Host.addrOf (k + 0)).toBitVec with hEnv
  have g1 : env.base 1 = pw := Env.base_eq (n := 24 * N) rfl
  have g2 : env.base 2 = buf := Env.base_eq (n := 24 * N) rfl
  have g3 : env.base 3 = P.basis := Env.base_eq (n := 147456) rfl
  have hv : ∀ e < N, ∀ t < 3, env.load 2 (24 * e + 8 * t) 8 = toLimbs (toF ((eqTable (tw.bound ++ [ch])).getD e 0)) t := fun e hj t ht ↦ by
    obtain ⟨a0, a1, a2⟩ := hE2 e hj
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat] at a1
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat] at a2
    interval_cases t
    · exact KeccakF.load_of_wordAt (by rw [g2]; exact a0)
    · exact KeccakF.load_of_wordAt (by rw [g2]; exact a1)
    · exact KeccakF.load_of_wordAt (by rw [g2]; exact a2)
  have htb : Layer.RoundAdd.WordsAt env.mem0 (env.base 3) (3 * 256 * 24) fun n ↦ (basisAt x.s (n / 768) (n % 768 / 3) (n % 3)).toNat := by rw [g3]; exact K2'.held.field.field.2.2.2.2.1
  refine A2.toBase.walkS hp he A2.pc 0 (w := [(pw, 24 * N)]) (r := [(buf, 24 * N), (P.basis, 147456)]) fc rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, trivial⟩
    (fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; exact ⟨A2.run.block_reg he bw, fun q hq ↦ .inr ⟨_, bw, hq⟩⟩) (fun b hb ↦ ?_) (List.pairwise_singleton ..) (fun b1 h1 b2 h2 ↦ ?_)
    ⟨(cs _ (by simp)).trans r12, ((cs _ (by simp)).trans r15).trans ((BitVec.add_zero _).trans g2).symm, ((BitVec.add_zero _).trans g1).symm, ((cs _ (by simp)).trans r13).trans ((ev_ptr0 (c := a.call rt S m0) 1568).trans (lf_eq (a.call rt S m0) 1552).symm).symm, trivial⟩
    trivial trivial ⟨kn_fr (c := a.call rt S m0) (o := 1560) (v := (Sym.ptr 3 0).eval env) (by rw [show (Sym.ptr 3 0).eval env = P.basis from (BitVec.add_zero _).trans g3]; exact K2'.held.words3.basis.2), kn_fr (c := a.call rt S m0) (o := 1568) (v := 24#64) ?_, trivial⟩
    (Cfg.allOf_of_forall fun p hp ↦ ?_) fun T hT s3 W3 p3 L3 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact A2.run.block_reg he be
    · exact A2.run.block_reg he bb
  · obtain rfl := List.mem_singleton.mp h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact hap.1 _ (List.mem_cons_self ..)
    · exact hap.1 _ (List.mem_cons_of_mem _ hb0)
  · have := word_usize K2'.held.field.field.2.1
    rw [show lf m0 1552 + 16#64 = lf m0 1568 from lf_add m0 1552 16] at this
    exact this
  · obtain ⟨e, he', hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact yI_lt (hv e (List.mem_range.mp he')) (List.mem_range.mp hj)
  simp only [toFC, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · have hc : decide ((Sym.ptr 1 0).eval env &&& (Sym.ptr 1 0).eval env = 0#64) = true := W3.conds (.cmp .eq .W64 (.bin .and .W64 (.ptr 1 0) (.ptr 1 0)) (.lit 0), true) (by simp)
    rw [BitVec.and_self, decide_eq_true_eq, show (Sym.ptr 1 0).eval env = pw from (BitVec.add_zero _).trans g1] at hc
    exact absurd hc hne
  have hkb3 : ∀ b ∈ (buf, 24 * N) :: allK a P, KeptB (a.call rt S m0) ((pw, 24 * N) :: (buf, 24 * N) :: P.blocks a.claim.point.length) b := fun b hb ↦ (hkb b hb).imp_left (List.mem_cons_of_mem _)
  have hnot : (pw, 24 * N) ∉ (buf, 24 * N) :: P.blocks a.claim.point.length := (List.nodup_cons.mp (run_nodup A2.run)).1
  have hnotK : (pw, 24 * N) ∉ (buf, 24 * N) :: allK a P := fun hb ↦ (hkb _ hb).elim hnot fun hrs ↦ (A2.run.block_off he bw (inRange_of_lt pw (show 0 < 24 * N by omega))).2.2 ⟨_, hrs, inRange_of_lt pw (show 0 < 24 * N by omega)⟩
  have E3 : Eff (a.call rt S m0) ((buf, 24 * N) :: allK a P) [(0, 16), (1544, 1568), (11472, 11496)] st.data.dmem s3.data.dmem :=
    (E2.mono (fun _ h ↦ h) (by decide)).trans ((walk_eff he A2.run L3 hkb3 fun y hy ↦ ⟨(pw, 24 * N), .inl bw, hnotK, by rw [List.mem_singleton.mp hy]; exact fun _ h ↦ h⟩))
  have w3 : ∀ {o : Nat}, (0, o + 16, Sym.lit N) ∈ (((0, 1544, Sym.lit N) : Nat × Nat × Sym) :: [(0, 1552, .ptr 1 0), (0, 1560, .lit N)]) ++ (List.range N).flatMap (fun e ↦ (List.range 3).map fun t ↦ (1, 24 * e + 8 * t, yS e t 24)) → FW m0 s3.data o N := fun {o} ho ↦ by
    have := fw_of (c := a.call rt S m0) (W3.wordS (r := 0) ho rfl (y := BitVec.ofNat 64 N) rfl)
    rwa [hN64] at this
  have q1 : FW m0 s3.data 1528 N := w3 (by simp)
  have q3 : FW m0 s3.data 1544 N := w3 (by simp)
  have q2 : FW m0 s3.data 1536 pw.toNat := fw_of (c := a.call rt S m0) (W3.wordS (r := 0) (o := 1552) (v := .ptr 1 0) (by simp) rfl ((BitVec.add_zero _).trans g1))
  have hW3 : ∀ b < N, ∀ t < 3, WordAt s3.data.dmem (pw + BitVec.ofNat 64 (24 * b + 8 * t)) 8 (toPolyWords (basisAt x.s) ((eqTable (tw.bound ++ [ch])).getD b 0) t) := fun b hb t ht ↦
    W3.wordS (r := 1) (o := 24 * b + 8 * t) (v := yS b t 24) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩)) g1 (yS_val (hv b hb) htb ht 24 (Nat.le_refl _))
  have r133 : reg s3.data .r13 = lf m0 1552 := (W3.regs (.r13, .ptr 0 1568) (by simp)).trans ((ev_ptr0 (c := a.call rt S m0) 1568).trans (lf_eq (a.call rt S m0) 1552).symm)
  have r153 : reg s3.data .r15 = buf := (W3.regs (.r15, .ptr 2 0) (by simp)).trans ((BitVec.add_zero _).trans g2)
  have S3 := (E3.fr (c := a.call rt S m0) (R := [(49856, 49864)]) (by decide) : Same (FrB m0 [(49856, 49864)]) _ _)
  have v1' := fwSame S3 (by decide) v1
  -- `eq_table`'s block is freed.
  refine p3.walkS hp he W3.stop 6888 (fx := [.got "free"]) (w := []) (r := []) fdRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT s4 W4 p4 L4 ↦ ?_
  simp only [toFD, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · have hc : decide ((fL 49856).eval (sE s3.data (a.call rt S m0) [.got "free"] [] [] (Host.addrOf (k + 6888)).toBitVec) = 0#64) = true := W4.conds (.cmp .eq .W64 (fL 49856) (.lit 0), true) (by simp)
    rw [show (fL 49856).eval (sE s3.data (a.call rt S m0) [.got "free"] [] [] (Host.addrOf (k + 6888)).toBitVec) = BitVec.ofNat 64 N from fl_eval (c := a.call rt S m0) v1', decide_eq_true_eq] at hc
    have := congrArg BitVec.toNat hc
    rw [hN64] at this
    exact absurd this (show N ≠ 0 by omega)
  have hkb4 : ∀ b ∈ (pw, 24 * N) :: allK a P, KeptB (a.call rt S m0) ((pw, 24 * N) :: (buf, 24 * N) :: P.blocks a.claim.point.length) b := fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl bw
    · exact hkb3 b (List.mem_cons_of_mem _ hb)
  have E4 : Eff (a.call rt S m0) ((pw, 24 * N) :: allK a P) [(0, 16)] s3.data.dmem s4.data.dmem := walk_eff he p3.run L4 hkb4 fun _ h ↦ absurd h List.not_mem_nil
  have A4 : AtCall k (a.call rt S m0) lines _ sp pf pv σ2 "free" 6888 s4 := ⟨p4, W4.stop.1, W4.stop.2⟩
  have hnb : (buf, 24 * N) ∉ (pw, 24 * N) :: P.blocks a.claim.point.length := by
    have := run_nodup A2.run
    simp only [List.nodup_cons, List.mem_cons, not_or] at this ⊢
    exact ⟨fun e ↦ this.1.1 e.symm, this.2.1⟩
  refine A4.free L he (re2.trans (W3.reach.trans W4.reach)) (b := (buf, 24 * N)) ((W4.regs (.rdi, .reg .r15) (by simp)).trans r153) be (.cons_cons _ (List.sublist_cons_self ..)) hnb fun s5 σ5 A5 K5 _ _ ↦ ?_
  have E5 : Eff (a.call rt S m0) ((pw, 24 * N) :: allK a P) [(0, 16)] s3.data.dmem s5.data.dmem := E4.trans (K5.lst.eff fun b hb q hq ↦ by
    refine ⟨(hkb4 b hb).keep he p4.run hq, (hkb4 b hb).apart he p4.run (.inl be) (fun e ↦ ?_) hq, id⟩
    subst e
    rcases List.mem_cons.mp hb with e | hb
    · exact hnb (e ▸ List.mem_cons_self ..)
    · exact (allK_kept (m0 := m0) (rt := rt) (S := S) (fun _ h ↦ h) _ hb).elim (fun h ↦ hnb (List.mem_cons_of_mem _ h)) fun hrs ↦ (p4.run.block_off he be hq).2.2 ⟨_, hrs, hq⟩)
  have S5 := (E5.fr (c := a.call rt S m0) (R := [(1528, 1552)]) (by decide) : Same (FrB m0 [(1528, 1552)]) _ _)
  have K5' := (K0.eff (hEff E3) (by decide)).eff (rt := rt) (S := S) (fun q hq ↦ E5 q (hq.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩)) (by decide)
  refine .done _ (.inl ⟨A5.pc, σ5, pw, by rw [hN]; exact A5.toBase, K5', by rw [hN]; exact ⟨fwSame S5 (by decide) q1, fwSame S5 (by decide) q2, fwSame S5 (by decide) q3⟩, by
    rw [hN]
    exact fun b hb t ht ↦ wordSame (E5.blk (b := (pw, 24 * N)) (List.mem_cons_self ..)) (hW3 b hb t ht) fun j hj ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (show _ < 24 * N by omega),
    (K5.regs .r13 rfl).trans ((W4.regs (.r13, .reg .r13) (by simp)).trans r133)⟩)

end

end

#guard_axioms TurnCut.nums
#guard_axioms TurnCut.weights
#guard_axioms FoldA.poly

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
