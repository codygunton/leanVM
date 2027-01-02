module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstEval
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstProdWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldEnd
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# From the first table's sums to round `4` (x86-64)

- `firstV`: the pass's values and its quad, by the eight sums; `firstTW_vals`: they are the model's;
- `FirstEvd.vals`: from `5878` over the two products by the coordinate and the free of the tasks' weights;
- `FirstA.list`: the powers are freed, and the list of the challenges that the table does not have is allocated;
- `LRun.scrWord`: the scratch's object is as at the entry;
- `FirstEvd.fin`: to `SwapCut 4` (`6060`), or to the refused allocation of the list.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Layer (Quad interp TailState)
open ToRound
open ProverX64V3Clmul.KeccakGkr.RowsSums hiding interp
open ProverX64V3Clmul.Runtime (wroteAt)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt not_unm_of_isSome scratchBlocks claimBlocks)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **The values at `0` and infinity of round `4`, and the quad** where a task has four rows. -/
def firstV (a : LayerArgs) (d : Nat) (x : LayerState) (padsW : Array WRow) : (E × E) × Option Quad :=
  let v := firstVal a d x padsW
  let r := a.claim.point.getD 5 0
  if min (firstL a).m 4 < 4 then ((v 0, v 1), none) else ((interp (v 0) (v 2) r, interp (v 1) (v 3) r), some ⟨v 0, v 4, v 1, v 5, v 6, v 7⟩)

/-- The blocks that are left after the two frees, and the objects that the facts speak of then. -/
abbrev restBl (a : LayerArgs) (P : Ptrs3) : List Region := P.toPtrs2.blocks a.claim.point.length ++ [(P.eval, 442368), (P.split, 115200), (P.consts, 38400)]
abbrev restK (a : LayerArgs) (P : Ptrs3) : List Region := restBl a P ++ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)]

/-- **The tasks' weights are freed**, or later: the blocks `bl` are the run's. Conditions not shown together. -/
structure FirstA [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (x : LayerState) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (cw eb : BitVec 64) (bl : List Region) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines bl sp pf pv σ 16 m
  keep : FirstR a m0 P x padsW cw eb m
  rows : RowsAt m.dmem (half a false).1 (firstRows a d x) (firstL a).len
  vals : ValOk (firstV a d x padsW) 32 40 m0 m
  rbx : reg m .rbx = (toF (firstVal a d x padsW 0)).c2
  r15 : reg m .r15 = a.pb.1

end

public section

theorem first_malloc_site : (6029, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem first_malloc_null : ∃ lv, run Rows.layerCode jumpTargets [] 6030 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10621 8].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

theorem firstTW_vals {a : LayerArgs} {d : Nat} {x : LayerState} {padsW : Array WRow} : (firstTW a d x padsW).values = (firstV a d x padsW).1 ∧ TailStateW.quad (firstTW a d x padsW) = (firstV a d x padsW).2 := by
  have hr : (a.claim.point.drop 5).headD 0 = a.claim.point.getD 5 0 := by rw [List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD]
  have e : ((firstTW a d x padsW).values, TailStateW.quad (firstTW a d x padsW)) = (passW (basisAt x.s) x.s (roundData a x.s) (firstL a) padsW (a.claim.point.drop 5) (firstWrite a d x)).2 := rfl
  have e2 : (passW (basisAt x.s) x.s (roundData a x.s) (firstL a) padsW (a.claim.point.drop 5) (firstWrite a d x)).2 = firstV a d x padsW := by
    unfold passW firstV
    dsimp only
    rw [hr]
    split <;> rfl
  rw [e2] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-! ## The scratch's object -/

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} {q : BitVec 64}

omit [Kraken.Labels] in
/-- The scratch's object is one of the call's. -/
theorem scr_rs (hq : InRange c.scr 48 q) : InRegions c.rs q := ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq⟩

/-- The scratch's object is none that the run writes or hands out. -/
theorem LEntry.scr_off (he : LEntry c) (hq : InRange c.scr 48 q) : ¬Wr c q ∧ ¬Prov c q := by
  have hr := scr_rs hq
  obtain ⟨h1, -, h3, h4, h5, -⟩ := he.rsOff q hr
  have hs := he.shared q (.inr (.inr (.inr (.inl hr))))
  have hsc : NoWrap c.scr 48 := (he.rsOk (c.scr, 48) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hap := he.rsApart
    have h0 := List.pairwise_cons.mp hap
    have h2 := List.pairwise_cons.mp h0.2
    rcases h with h | h | ⟨b, hb, h⟩ | h | h
    · exact h1 (scratch_ret h)
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (h0.1 (c.scr, 48) (List.mem_cons_self ..)) (he.rsOk (c.out, 456) (List.mem_cons_self ..)).1 hsc hq h
    · have hb' : b ∈ (c.ca, 456) :: (scratchBlocks c.tb c.pdb ++ claimBlocks c.pb c.wb) := List.mem_cons_of_mem _ (List.mem_append_left _ hb)
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (h2.1 b hb') hsc (he.rsOk b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'))).1 h hq
    · exact h3 h
    · exact hs (.inl h)
  · rcases h with h | h | h | h
    · exact h5 h
    · exact not_unm_of_isSome (he.rs_mapped hr) h
    · exact hs (oldLine_shared h)
    · exact h4 (block_blocks h)

/-- **A word of the scratch's object** is as at the entry. -/
theorem LRun.scrWord (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) {o v : Nat} (ho : o + 8 ≤ 48) (hw : WordAt c.m0.dmem (c.scr + BitVec.ofNat 64 o) 8 v) : WordAt m.dmem (c.scr + BitVec.ofNat 64 o) 8 v :=
  wordSame (X := InRange c.scr 48) (fun q hq ↦ (h.same_of_off (he.rs_mapped (scr_rs hq)) (LEntry.scr_off he hq).1 (LEntry.scr_off he hq).2).1) hw fun i hi ↦ by
    rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)

end

section
variable [Host] {k S Sl d : Nat} {rt : Runtime} {a : LayerArgs} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {ts : TailState} {padsW : Array WRow}
  {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {cw eb : BitVec 64} {st : MachineState}

/-- At the free of the tasks' weights. -/
private def AtV (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (x : LayerState) (padsW : Array WRow) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState)
    (cw eb : BitVec 64) (s : MachineState) : Prop :=
  AtCall k (a.call rt S m0) lines (firstBl a P cw eb) sp pf pv σ "free" 6022 s ∧ FirstR a m0 P x padsW cw eb s.data ∧ RowsAt s.data.dmem (half a false).1 (firstRows a d x) (firstL a).len ∧ ValOk (firstV a d x padsW) 32 40 m0 s.data ∧
    reg s.data .rbx = (toF (firstVal a d x padsW 0)).c2 ∧ reg s.data .r15 = a.pb.1 ∧ reg s.data .rdi = eb

/-- **Where a task has less than four rows.** -/
private theorem FirstEvd.valsN (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d) (hg : min (firstL a).m 4 = 2)
    (hN : 24 * 2 ^ (firstPt a).length ≤ 2 ^ 64) (H : FirstEvd rt S a d m0 lines P x padsW sp pf pv σ cw eb 8 st.data) (hpc : st.pc = Host.addrOf (k + 5878)) :
    Eventually (step1 Host.exe) (AtV k rt S a d m0 lines P x padsW sp pf pv σ cw eb) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ firstK a P cw eb, KeptB (a.call rt S m0) (firstBl a P cw eb) b := firstK_kept fun _ h ↦ h
  refine H.pt.walkS hp he hpc 6022 (fx := [.got "free", .red]) (w := []) (r := []) vaRunN rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil
    (fun _ h ↦ no h) trivial trivial trivial ⟨kn_fr (c := a.call rt S m0) (o := 1120) (v := 2#64) (by have := H.keep.group; rw [hg] at this; exact this), trivial⟩ trivial fun T hT s1 W p1 L1 ↦ ?_
  simp only [toVN, List.mem_cons, List.not_mem_nil, or_false] at hT
  have hpos := Nat.two_pow_pos (firstPt a).length
  rcases hT with rfl | rfl
  · have hc : decide ((fL 1248).eval (sE st.data (a.call rt S m0) [.got "free", .red] [] [] (Host.addrOf (k + 6022)).toBitVec) = BitVec.ofNat 64 0) = true := W.conds (noE 1248, true) (by simp)
    rw [show (fL 1248).eval (sE st.data (a.call rt S m0) [.got "free", .red] [] [] (Host.addrOf (k + 6022)).toBitVec) = _ from fl_eval (c := a.call rt S m0) H.keep.eq.1, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  obtain ⟨S1, hm, hl⟩ := W.raw
  have E1 : Eff (a.call rt S m0) (firstK a P cw eb) ((0, 16) :: vaF) st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  have hV : firstV a d x padsW = ((firstVal a d x padsW 0, firstVal a d x padsW 1), none) := by unfold firstV; rw [ite_eq_left (by omega)]
  have f0 : FW m0 st.data 1216 (toF (firstVal a d x padsW 0)).c2.toNat := H.highs 0 (by decide)
  have f1 : FW m0 st.data 448 (toF (firstVal a d x padsW 1)).c2.toNat := H.highs 1 (by decide)
  refine .done _ ⟨⟨p1, W.stop.1, W.stop.2⟩, H.keep.eff E1 (by decide) firstK_r, first_rows H.keep.sizes.1 (first_room N) E1 H.rows, ?_, (W.regs (.rbx, fL 1216) (by simp)).trans (fl_eval64 (c := a.call rt S m0) f0),
    (W.keptS (by simp)).trans (H.r15 (by decide)), (W.regs (.rdi, fL 1256) (by simp)).trans (fl_eval64 (c := a.call rt S m0) H.keep.eq.2)⟩
  rw [hV]
  exact ⟨split_words (c := a.call rt S m0) W (lo := 192) (hi := 32) (r := .mm4) (s := fL 1216) (by simp) (by simp) (by simp) (H.lows 0 (by decide)) (fl_eval64 (c := a.call rt S m0) f0),
    split_words (c := a.call rt S m0) W (lo := 256) (hi := 40) (r := .mm5) (s := fL 448) (by simp) (by simp) (by simp) (H.lows 1 (by decide)) (fl_eval64 (c := a.call rt S m0) f1),
    flag_byte (c := a.call rt S m0) (.inl rfl) hm hl, fun q hq ↦ by cases hq⟩

/-- **Where a task has four rows**: two products by the coordinate. -/
private theorem FirstEvd.valsQ (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d) (hg : min (firstL a).m 4 = 4) (hi : 5 < a.claim.point.length)
    (hN : 24 * 2 ^ (firstPt a).length ≤ 2 ^ 64) (H : FirstEvd rt S a d m0 lines P x padsW sp pf pv σ cw eb 8 st.data) (hpc : st.pc = Host.addrOf (k + 5878)) :
    Eventually (step1 Host.exe) (AtV k rt S a d m0 lines P x padsW sp pf pv σ cw eb) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ firstK a P cw eb, KeptB (a.call rt S m0) (firstBl a P cw eb) b := firstK_kept fun _ h ↦ h
  obtain ⟨⟨r0, r1, r2⟩, hr⟩ := H.pt.run.pointAt he H.pt.rsp H.pt.df (i := 5) hi
  have hpl := he.point_lt
  have hpl : 24 * a.claim.point.length ≤ 2 ^ 64 := hpl
  set env := sE st.data (a.call rt S m0) [.got "free", .red] [] [(a.pb.1 + BitVec.ofNat 64 (24 * 5), 24)] (Host.addrOf (k + 6022)).toBitVec with henv
  refine H.pt.walkS hp he hpc 6022 (fx := [.got "free", .red]) (w := []) (r := [(a.pb.1 + BitVec.ofNat 64 (24 * 5), 24)]) vaRunQ (by decide) ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ no h) (fun b h ↦ List.mem_singleton.mp h ▸ hr) .nil
    (fun _ h ↦ no h) trivial ⟨?_, trivial⟩ trivial ⟨kn_fr (c := a.call rt S m0) (o := 1120) (v := 4#64) (by have := H.keep.group; rw [hg] at this; exact this), trivial⟩ trivial fun T hT s1 W p1 L1 ↦ ?_
  · show reg st.data .r15 = a.pb.1 + BitVec.ofNat 64 (24 * 5) + BitVec.ofInt 64 (-120)
    rw [H.r15 (by decide), BitVec.add_assoc, show BitVec.ofNat 64 (24 * 5) + BitVec.ofInt 64 (-120) = 0#64 by decide, BitVec.add_zero]
  have e1248 : (fL 1248).eval env = BitVec.ofNat 64 (2 ^ (firstPt a).length) := fl_eval (c := a.call rt S m0) H.keep.eq.1
  have e1056 : (fL 1056).eval env = BitVec.ofNat 64 (a.claim.point.length - 5) := fl_eval (c := a.call rt S m0) H.keep.nRest
  have hpos := Nat.two_pow_pos (firstPt a).length
  simp only [toVQ, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · have hc : decide ((fL 1056).eval env = BitVec.ofNat 64 0) = true := W.conds (noE 1056, true) (by simp)
    rw [e1056, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  · have hc : (!decide ((fL 1248).eval env = BitVec.ofNat 64 0)) = false := W.conds (.not (noE 1248), false) (by simp)
    rw [e1248, decNat (by omega) (by decide), Bool.not_eq_false', decide_eq_true_eq] at hc
    omega
  obtain ⟨S1, hm, hl⟩ := W.raw
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨hf, h0⟩, h1⟩ := hl
  have E1 : Eff (a.call rt S m0) (firstK a P cw eb) ((0, 16) :: (vaF ++ [(656, 672), (688, 696), (912, 928), (800, 816), (248, 256), (880, 896)])) st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  set v := firstVal a d x padsW with hvd
  set r := a.claim.point.getD 5 0 with hrd
  have hV : firstV a d x padsW = ((interp (v 0) (v 2) r, interp (v 1) (v 3) r), some ⟨v 0, v 4, v 1, v 5, v 6, v 7⟩) := by unfold firstV; rw [ite_eq_right (by omega)]
  have f0 : FW m0 st.data 1216 (toF (v 0)).c2.toNat := H.highs 0 (by decide)
  have f1 : FW m0 st.data 448 (toF (v 1)).c2.toNat := H.highs 1 (by decide)
  have f5 : FW m0 st.data 416 (toF (v 5)).c2.toNat := H.highs 5 (by decide)
  have hh : ∀ p < 8, (fvH 8 p).eval env = (toF (v p)).c2 := fun p hp' ↦ by
    have := H.highs p hp'
    unfold fvH
    split
    · rename_i h; rw [ite_eq_left h] at this; exact fl_eval64 (c := a.call rt S m0) this
    · rename_i h; rw [ite_eq_right h] at this; exact this
  set el : Nat → F192 := fun n ↦ toF (if n < 8 then v n else r) with hel
  have hat : AtOk env el vaL := by
    intro q hq
    simp only [vaL, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨p, hp', rfl | rfl | rfl⟩ | ⟨t, ht, rfl⟩
    · rw [xorN_one, show 3 * p = 3 * p + 0 from rfl, limbN_at _ _ _ (by decide), hel]; dsimp only; rw [ite_eq_left hp']; exact (H.lows p hp').1
    · rw [xorN_one, limbN_at _ _ _ (by decide), hel]; dsimp only; rw [ite_eq_left hp']; exact (H.lows p hp').2
    · rw [xorN_one, limbN_at _ _ _ (by decide), hel]; dsimp only; rw [ite_eq_left hp']; exact hh p hp'
    · rw [xorN_one, show 24 + t = 3 * 8 + t from rfl, limbN_at _ _ _ ht, hel]; dsimp only; rw [ite_eq_right (by decide)]
      interval_cases t
      · refine eval_load64 (r := 3) (off := 0) ?_
        exact (BitVec.add_zero (a.pb.1 + BitVec.ofNat 64 (24 * 5))).symm ▸ wordAt_of_kw r0
      · exact eval_load64 (r := 3) (off := 8) (wordAt_of_kw r1)
      · exact eval_load64 (r := 3) (off := 16) (wordAt_of_kw r2)
  have hz : (⟨0, 0, 0⟩ : F192).toE = 0 := toE_zero
  refine .done _ ⟨⟨p1, W.stop.1, W.stop.2⟩, H.keep.eff E1 (by decide) firstK_r, first_rows H.keep.sizes.1 (first_room N) E1 H.rows, ?_, (W.regs (.rbx, fL 1216) (by simp)).trans (fl_eval64 (c := a.call rt S m0) f0),
    (W.keptS (by simp)).trans (H.r15 (by decide)), (W.regs (.rdi, fL 1256) (by simp)).trans (fl_eval64 (c := a.call rt S m0) H.keep.eq.2)⟩
  rw [hV]
  have w : ∀ {o : Nat} {s : Sym} {y : BitVec 64}, (0, o + 16, s) ∈ (toVQ.getD 2 {stop := .at 0}).words → s.eval env = y → FW m0 s1.data o y.toNat := fun h1 h2 ↦ fw_of (c := a.call rt S m0) (W.wordS (r := 0) h1 rfl h2)
  refine ⟨splIs_got (c := a.call rt S m0) h0 (by decide) (by decide) hat hm ?_, splIs_got (c := a.call rt S m0) h1 (by decide) (by decide) hat hm ?_, flag_byte (c := a.call rt S m0) (.inr rfl) hm hf, fun q hq ↦ ?_⟩
  · simp only [valE, It.val, sumE, List.foldr_cons, List.foldr_nil, toE_add, toE_mul, hz, add_zero, hel, toE_toF, interp]
    norm_num
  · simp only [valE, It.val, sumE, List.foldr_cons, List.foldr_nil, toE_add, toE_mul, hz, add_zero, hel, toE_toF, interp]
    norm_num
  · cases hq
    have kp : ∀ {o v : Nat}, inR [(1216, 1224), (448, 456)] o 8 = true → FW m0 st.data o v → FW m0 s1.data o v := fun h1 h2 ↦ fwSame (E1.fr (R := [(1216, 1224), (448, 456)]) (by decide)) h1 h2
    have lo : ∀ {o : Nat} {r : RegMm} {e : E}, (0, o + 16, .vreg r 0) ∈ (toVQ.getD 2 {stop := .at 0}).words → (0, o + 24, .vreg r 1) ∈ (toVQ.getD 2 {stop := .at 0}).words →
        (lane64 (st.data.zmms.get512 r) 0 = (toF e).c0 ∧ lane64 (st.data.zmms.get512 r) 1 = (toF e).c1) → FW m0 s1.data o (toF e).c0.toNat ∧ WordAt s1.data.dmem (lf m0 o + 8#64) 8 (toF e).c1.toNat := fun {o r e} a1 a2 a3 ↦
      ⟨w a1 a3.1, by rw [lf8]; exact w (o := o + 8) (s := .vreg r 1) (by rw [show o + 8 + 16 = o + 24 by omega]; exact a2) a3.2⟩
    have l0 := lo (o := 608) (r := .mm4) (by simp [toVQ]) (by simp [toVQ]) (H.lows 0 (by decide))
    have l1 := lo (o := 928) (r := .mm5) (by simp [toVQ]) (by simp [toVQ]) (H.lows 1 (by decide))
    exact ⟨⟨l0.1, l0.2, kp (by decide) f0⟩,
      split_words (c := a.call rt S m0) W (lo := 640) (hi := 672) (r := .mm6) (s := .reg .r13) (by simp) (by simp) (by simp) (H.lows 4 (by decide)) (hh 4 (by decide)),
      ⟨l1.1, l1.2, kp (by decide) f1⟩,
      ⟨w (s := .vreg .mm7 0) (by simp [toVQ]) (H.lows 5 (by decide)).1, w (s := .vreg .mm7 1) (by simp [toVQ]) (H.lows 5 (by decide)).2, (W.regs (.r13, fL 416) (by simp)).trans (fl_eval64 (c := a.call rt S m0) f5)⟩,
      ⟨w (s := .vreg .mm8 0) (by simp [toVQ]) (H.lows 6 (by decide)).1, w (s := .vreg .mm8 1) (by simp [toVQ]) (H.lows 6 (by decide)).2, (W.keptS (by simp)).trans (hh 6 (by decide))⟩,
      split_words (c := a.call rt S m0) W (lo := 864) (hi := 232) (r := .mm9) (s := .reg .r11) (by simp) (by simp) (by simp) (H.lows 7 (by decide)) (hh 7 (by decide))⟩

/-- The two halves of the objects after the frees. -/
theorem restK_kept {bl : List Region} (hs : ∀ b ∈ restBl a P, b ∈ bl) : ∀ b ∈ restK a P, KeptB (a.call rt S m0) bl b := fun b hb ↦ (List.mem_append.mp hb).imp (hs b) scratch_rs

omit [Host] in
theorem restK_r : ∀ b ∈ P.toPtrs2.blocks a.claim.point.length ++ [(P.eval, 442368), (P.split, 115200), (P.consts, 38400), (a.pads.1, 8 * a.pads.2)], b ∈ restK a P := fun b hb ↦ by
  simp only [restK, restBl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
  tauto

/-- **The facts after a stretch.** -/
theorem FirstA.eff {bl bl' : List Region} {m m' : MachineData} {σ' : RtState} (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d) (H : FirstA rt S a d m0 lines P x padsW sp pf pv σ cw eb bl m) {W : List (Nat × Nat)}
    (E : Eff (a.call rt S m0) (restK a P) W m.dmem m'.dmem) (hW : offR (firstS ++ voR ++ [(32, 48)]) W = true) (hB : Base (a.call rt S m0) lines bl' sp pf pv σ' 16 m') (hr : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg m' r = reg m r) :
    FirstA rt S a d m0 lines P x padsW sp pf pv σ' cw eb bl' m' := by
  have sub : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ firstS ++ voR ++ [(32, 48)]) → offR R W = true := fun hR ↦ List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (hR ab hab)
  have h2 : Same (FrB m0 [(32, 48)]) m.dmem m'.dmem := E.fr (sub fun _ h ↦ List.mem_append_right _ h)
  refine ⟨hB, H.keep.eff E (sub fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)) restK_r,
    rowsSame (E.blk (b := (a.table.1, 8 * a.table.2)) (by simp [restK])) H.rows fun u hu ↦ inRange_of_lt _ (show u < 8 * a.table.2 by have := first_room N; rw [H.keep.sizes.1]; omega),
    H.vals.to (E.fr (sub fun _ h ↦ List.mem_append_left _ (List.mem_append_right _ h))) (fun _ h ↦ fwSame h2 (by decide) h) (fun _ h ↦ fwSame h2 (by decide) h) (hr _ (by simp)) (hr _ (by simp)), (hr _ (by simp)).trans H.rbx, (hr _ (by simp)).trans H.r15⟩

/-- **Round `4`'s values, and the two frees** (`5878` to `6026`). -/
theorem FirstEvd.freed (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d)
    (H : FirstEvd rt S a d m0 lines P x padsW sp pf pv σ cw eb 8 st.data) (hpc : st.pc = Host.addrOf (k + 5878)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6026) ∧ ∃ σ', FirstA rt S a d m0 lines P x padsW sp pf pv σ' cw eb (restBl a P) st'.data) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  obtain ⟨z1, z2, z3, z4, z5⟩ := first_sizes N.low N.written
  have hg0 : 0 < min (firstL a).m 4 := (tasks_le z2 z3).2.1
  have hN : 24 * 2 ^ (firstPt a).length ≤ 2 ^ 64 := by
    have h1 : eb.toNat + 24 * 2 ^ (firstPt a).length ≤ 2 ^ 64 := KeptB.ok he H.pt.run (b := (eb, 24 * 2 ^ (firstPt a).length)) (.inl (List.mem_cons_self ..))
    omega
  have hlen : 5 < a.claim.point.length := by have h1 : a.claim.point.length = _ + 1 := N.point; have := N.low; omega
  have vals : Eventually (step1 Host.exe) (AtV k rt S a d m0 lines P x padsW sp pf pv σ cw eb) st := by
    rcases Nat.lt_or_ge (min (firstL a).m 4) 4 with h | h
    · exact H.valsN hp he N (by omega) hN hpc
    · exact H.valsQ hp he N (by omega) hlen hN hpc
  have hK1 : ∀ b ∈ restK a P, KeptB (a.call rt S m0) ((cw, 384) :: restBl a P) b := restK_kept fun _ h ↦ List.mem_cons_of_mem _ h
  have hK2 : ∀ b ∈ restK a P, KeptB (a.call rt S m0) (restBl a P) b := restK_kept fun _ h ↦ h
  refine vals.bind fun s1 ⟨A1, K1, R1, V1, bx1, r1, di1⟩ ↦ ?_
  have A1' : AtCall k (a.call rt S m0) lines ([] ++ (eb, 24 * 2 ^ (firstPt a).length) :: ((cw, 384) :: restBl a P)) sp pf pv σ "free" 6022 s1 := A1
  refine A1'.freeMid L he (.refl _) di1 fun s2 σ2 A2 K2 _ ↦ ?_
  have E2 : Eff (a.call rt S m0) (restK a P) [(0, 16)] s1.data.dmem s2.data.dmem := K2.lst.eff fun b hb q hq ↦ by
    refine ⟨(restK_kept (a := a) (P := P) (bl := firstBl a P cw eb) (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) b hb).keep he A1.run hq, fun hin ↦ ?_, id⟩
    rcases hK1 b hb with h' | h'
    · exact A1.run.head_off he h' hq hin
    · exact (A1.run.block_off he (List.mem_cons_self ..) hin).2.2 ⟨b, h', hq⟩
  have h2 : Same (FrB m0 [(32, 48)]) s1.data.dmem s2.data.dmem := E2.fr (by decide)
  have B2 : FirstA rt S a d m0 lines P x padsW sp pf pv σ2 cw eb ((cw, 384) :: restBl a P) s2.data :=
    ⟨A2.toBase, K1.eff E2 (by decide) restK_r, rowsSame (E2.blk (b := (a.table.1, 8 * a.table.2)) (by simp [restK])) R1 fun u hu ↦ inRange_of_lt _ (show u < 8 * a.table.2 by have := first_room N; rw [K1.sizes.1]; omega),
      V1.to (E2.fr (by decide)) (fun _ h ↦ fwSame h2 (by decide) h) (fun _ h ↦ fwSame h2 (by decide) h) (K2.regs .r12 rfl) (K2.regs .r13 rfl), (K2.regs .rbx rfl).trans bx1, (K2.regs .r15 rfl).trans r1⟩
  refine A2.toBase.walkS hp he A2.pc 6026 (fx := [.got "free"]) (w := []) (r := []) vbRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hT s3 W3 p3 L3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E3 : Eff (a.call rt S m0) (restK a P) [(0, 16)] s2.data.dmem s3.data.dmem := walk_eff he A2.run L3 hK1 fun _ h ↦ no h
  have A3 : AtCall k (a.call rt S m0) lines ([] ++ (cw, 384) :: restBl a P) sp pf pv σ2 "free" 6026 s3 := ⟨p3, W3.stop.1, W3.stop.2⟩
  refine A3.freeMid L he (.refl _) ((W3.regs (.rdi, fL 432) (by simp [toVB])).trans (fl_eval64 (c := a.call rt S m0) B2.keep.powers)) fun s4 σ4 A4 K4 _ ↦ ?_
  have E4 : Eff (a.call rt S m0) (restK a P) [(0, 16)] s3.data.dmem s4.data.dmem := K4.lst.eff fun b hb q hq ↦ by
    refine ⟨(hK1 b hb).keep he p3.run hq, fun hin ↦ ?_, id⟩
    rcases hK2 b hb with h' | h'
    · exact p3.run.head_off he h' hq hin
    · exact (p3.run.block_off he (List.mem_cons_self ..) hin).2.2 ⟨b, h', hq⟩
  refine .done _ ⟨A4.pc, σ4, B2.eff N (E3.trans E4) (by decide) A4.toBase fun r hr ↦ ?_⟩
  refine (K4.regs r ?_).trans (W3.keptS (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

/-- **The list of the challenges that the table does not have is allocated**, and the values go where the rounds have them (`6026` to `6060`), or the allocation is refused. -/
theorem FirstA.fin (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d)
    (hM : RdModel a d 4 x x.st (firstTW a d x padsW) ts padsW pads sp pf) (H : FirstA rt S a d m0 lines P x padsW sp pf pv σ cw eb (restBl a P) st.data) (hpc : st.pc = Host.addrOf (k + 6026)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6060) ∧ ∃ b σ', SwapCut rt S a d 4 m0 lines { P with bound := b } false x x.st (firstTW a d x padsW) ts padsW pads sp pf pv σ' st'.data) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  obtain ⟨z1, z2, z3, z4, z5⟩ := first_sizes N.low N.written
  have hK2 : ∀ b ∈ restK a P, KeptB (a.call rt S m0) (restBl a P) b := restK_kept fun _ h ↦ h
  refine H.pt.walkS hp he hpc 6030 (fx := [.got "malloc"]) (w := []) (r := []) vcRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hT s1 W1 p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E1 : Eff (a.call rt S m0) (restK a P) [(0, 16), (1800, 1808), (1832, 1840)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hK2 fun _ h ↦ no h
  have A1 : AtCall k (a.call rt S m0) lines (restBl a P) sp pf pv σ "malloc" (6029 + 1) s1 := ⟨p1, W1.stop.1, W1.stop.2⟩
  have sp1 : FW m0 s1.data 1784 2 := fw_of (c := a.call rt S m0) (o := 1784) (W1.wordS (r := 0) (o := 1800) (v := .lit 2) (y := 2#64) (by simp [toVC]) rfl rfl)
  refine A1.malloc L hp he W1.reach (i := 6029) (n := 48) (by rw [W1.regs (.rdi, .lit 48) (by simp [toVC])]; rfl) (by decide) first_malloc_site (e := 10621) (v := 8) (by decide)
    first_malloc_null fun s2 σ2 A2 hne K2 _ _ re2 ↦ ?_
  set b := reg s2.data .rax with hbd
  have hK3 : ∀ q ∈ restK a P, KeptB (a.call rt S m0) ((b, 48) :: restBl a P) q := restK_kept fun _ h ↦ List.mem_cons_of_mem _ h
  have E2 : Eff (a.call rt S m0) (restK a P) [(0, 16)] s1.data.dmem s2.data.dmem := K2.lst.eff fun b hb q hq ↦ ⟨(hK2 b hb).keep he p1.run hq, id, id⟩
  have B2 : FirstA rt S a d m0 lines P x padsW sp pf pv σ2 cw eb ((b, 48) :: restBl a P) s2.data := H.eff N (E1.trans (E2.mono (fun _ h ↦ h) (by decide))) (by decide) A2.toBase fun r hr ↦ by
    refine (K2.regs r ?_).trans (W1.keptS (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl
  have sp2 : FW m0 s2.data 1784 2 := fwSame (E2.fr (R := [(1784, 1792)]) (by decide)) (by decide) sp1
  have scA := he.scratchAt
  obtain ⟨-, -, -, -, sc4, sc5, -, -⟩ := scA
  have sc4 : WordAt s2.data.dmem ((a.call rt S m0).scr + BitVec.ofNat 64 32) 8 a.pads.1.toNat := LRun.scrWord he A2.run (by decide) sc4
  have sc5 : WordAt s2.data.dmem ((a.call rt S m0).scr + BitVec.ofNat 64 40) 8 a.pads.2 := LRun.scrWord he A2.run (by decide) sc5
  rw [H.keep.sizes.2] at sc5
  have hscr : Reg1 (a.call rt S m0).dc s2.data ((a.call rt S m0).scr, 48) := (A2.run.lst he A2.toBase.rsp A2.toBase.df).regX (by decide) (he.rsOk ((a.call rt S m0).scr, 48) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
    fun q hq ↦ rs_keep he A2.run (scr_rs hq)
  set env := sE s2.data (a.call rt S m0) [] [] [((a.call rt S m0).scr, 48)] (Host.addrOf (k + 0)).toBitVec with henv
  have hb1 : env.base 1 = (a.call rt S m0).scr := Env.base_eq (n := 48) rfl
  refine A2.toBase.walkS hp he A2.pc 0 (fx := []) (w := []) (r := [((a.call rt S m0).scr, 48)]) vdRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ no h) (fun b h ↦ List.mem_singleton.mp h ▸ hscr) .nil (fun _ h ↦ no h) trivial
    ⟨(fl_eval64 (c := a.call rt S m0) B2.keep.scratch).trans (by show _ = env.base 1 + BitVec.ofInt 64 0; rw [hb1]; exact (BitVec.add_zero _).symm), trivial⟩ trivial trivial trivial fun T hT s3 W3 p3 L3 ↦ ?_
  simp only [toVD, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · have hc : decide (reg s2.data .rax &&& reg s2.data .rax = BitVec.ofNat 64 0) = true := W3.conds _ (List.mem_singleton_self _)
    rw [BitVec.and_self, decide_eq_true_eq] at hc
    exact absurd hc hne
  have E3 : Eff (a.call rt S m0) (restK a P) [(0, 16), (984, 992), (368, 376), (528, 536), (1424, 1432), (176, 184), (80, 88), (696, 720)] s2.data.dmem s3.data.dmem := walk_eff he A2.run L3 hK3 fun _ h ↦ no h
  have ev : ∀ {o v : Nat}, FW m0 s2.data o v → (fL o).eval env = BitVec.ofNat 64 v := fun h ↦ fl_eval (c := a.call rt S m0) h
  have ev64 : ∀ {o : Nat} {v : BitVec 64}, FW m0 s2.data o v.toNat → (fL o).eval env = v := fun h ↦ fl_eval64 (c := a.call rt S m0) h
  have R3 : FirstR a m0 P x padsW cw eb s3.data := B2.keep.eff E3 (by decide) restK_r
  have w : ∀ {o v : Nat} {y : Sym}, (0, o + 16, y) ∈ (toVD.getD 1 {stop := .at 0}).words → y.eval env = BitVec.ofNat 64 v → v < 2 ^ 64 → FW m0 s3.data o v := fun {o v y} h1 h2 h3 ↦ by
    have := fw_of (c := a.call rt S m0) (W3.wordS (r := 0) h1 rfl h2)
    rwa [nat64 h3] at this
  have w64 : ∀ {o : Nat} {v : BitVec 64} {y : Sym}, (0, o + 16, y) ∈ (toVD.getD 1 {stop := .at 0}).words → y.eval env = v → FW m0 s3.data o v.toNat := fun {o v y} h1 h2 ↦ fw_of (c := a.call rt S m0) (W3.wordS (r := 0) h1 rfl h2)
  have e5 : (Sym.load 1 40 8).eval env = BitVec.ofNat 64 9600 := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 40) (by rw [hb1]; exact sc5)
  have e4 : (Sym.load 1 32 8).eval env = a.pads.1 := eval_load64 (r := 1) (off := 32) (by rw [hb1]; exact sc4)
  have e6 : (Sym.bin .shr .W64 (.bin .mulhi .W64 (.lit 7870610804782742023) (.load 1 40 8)) (.lit 11)).eval env = BitVec.ofNat 64 2 := by
    show BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 7870610804782742023) ((Sym.load 1 40 8).eval env)) (BitVec.ofNat 64 11) = _
    rw [e5]; decide +kernel
  have hlen : 4 < a.claim.point.length := by have h1 : a.claim.point.length = _ + 1 := N.point; have := N.low; omega
  obtain ⟨⟨w1, ⟨w2, w3⟩, ⟨w4, w5⟩, w6, w7⟩, ⟨⟨h1, h2⟩, h3, h4⟩⟩ := And.intro R3.words4 R3.halves
  have rest : RdRest a m0 { P with bound := b } x [] s3.data := {
    words0 := R3.words0, words1 := R3.words1, words3 := R3.words3
    words4 := ⟨w1, ⟨w (o := 680) (y := .lit 2) (by simp [toVD]) rfl (by decide), w64 (o := 688) (y := .reg .rax) (by simp [toVD]) rfl⟩, ⟨w2, w3⟩, ⟨w4, w5⟩, ⟨w6, w7⟩⟩
    span := fwSame (E3.fr (R := [(1784, 1792)]) (by decide)) (by decide) sp2
    field := R3.field, roundOk := ⟨R3.roundOk.lens, R3.roundOk.field, R3.roundOk.eval, R3.roundOk.split, R3.roundOk.consts⟩
    kappa := R3.kappa, value := R3.value
    bound := ⟨w (o := 696) (y := .lit 0) (by simp [toVD]) rfl (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    lenX := by have := R3.lenX; omega
    lenB := by decide
    sizes := R3.sizes }
  have tab : NewTab a m0 false (firstTW a d x padsW) padsW s3.data := by
    refine ⟨?_, z2, R3.layout, ?_, ⟨w64 (o := 64) (y := .load 1 32 8) (by simp [toVD]) e4, w (o := 160) (y := .load 1 40 8) (by simp [toVD]) e5 (by decide), w (o := 1408) (by simp [toVD]) e6 (by decide)⟩, R3.padRows⟩
    · show 4800 * ((firstL a).m * 2) ≤ 4800 * nRows a
      omega
    · rw [show (firstTW a d x padsW).src = firstRows a d x from firstPass_rows a d x padsW]
      exact rowsSame (E3.blk (b := (a.table.1, 8 * a.table.2)) (by simp [restK])) B2.rows fun u hu ↦ inRange_of_lt _ (show u < 8 * a.table.2 by have hu : u < 38400 * (firstL a).len := hu; have := first_room N; rw [R3.sizes.1]; omega)
  have V := B2.vals
  obtain ⟨hv, hqd⟩ := firstTW_vals (a := a) (d := d) (x := x) (padsW := padsW)
  have d2 : Same (FrB m0 [(192, 208), (256, 272), (704, 705), (672, 680), (448, 456)]) s2.data.dmem s3.data.dmem := E3.fr (by decide)
  have hB : Base (a.call rt S m0) lines (Ptrs3.blocks { P with bound := b } a.claim.point.length) sp pf pv σ2 16 s3.data :=
    ⟨p3.rsp, p3.rbp, p3.df, p3.saved, p3.run.perm (List.perm_middle (l₁ := P.toPtrs2.blocks a.claim.point.length) (l₂ := [(P.eval, 442368), (P.split, 115200), (P.consts, 38400)]) (a := (b, 48))).symm⟩
  obtain ⟨S1, hm, hl⟩ := W3.raw
  have hl : ([(RegMm.mm0, 608), (.mm1, 640), (.mm2, 928), (.mm3, 896), (.mm4, 784), (.mm5, 864)].all fun p ↦ laneIs S1 p.1 0 (· = fL p.2) && laneIs S1 p.1 1 (· = fL (p.2 + 8))) = true := hl
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hl
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩, ⟨e0, e1⟩, ⟨f0, f1⟩⟩ := hl
  have ln : ∀ {r : RegMm} {o : Nat} {y : BitVec 64} {j : Nat}, laneIs S1 r j (· = fL o) = true → j < 8 → FW m0 s2.data o y.toNat → lane64 (s3.data.zmms.get512 r) j = y := fun h1 h2 h3 ↦ lane_eq hm h2 h1 (ev64 h3)
  have s8 : ∀ {lo hi : Nat} {y : E}, SplitAt s2.data.dmem (lf m0 lo) (lf m0 hi) y → FW m0 s2.data lo (toF y).c0.toNat ∧ FW m0 s2.data (lo + 8) (toF y).c1.toNat ∧ FW m0 s2.data hi (toF y).c2.toNat := fun {lo hi y} h ↦ ⟨h.1, by have := h.2.1; rwa [lf8] at this, h.2.2⟩
  refine .done _ (.inl ⟨W3.stop, b, σ2, hB, ⟨Nat.le_refl _, hlen⟩, rest, tab, ⟨h3, h4⟩, (W3.regs (.rax, fL 816) (by simp)).trans (ev B2.keep.halves.1.2), (W3.regs (.rcx, fL 1040) (by simp)).trans (ev64 B2.keep.halves.1.1),
    (W3.regs (.r11, fL 800) (by simp)).trans (ev B2.keep.layout.1), W3.regs (.rsi, .lit 4) (by simp), (W3.keptS (by simp [keepRs])).trans B2.r15, ?_, ?_, ?_, fun q hq ↦ ?_, hM⟩)
  · rw [hqd]; exact fwSame d2 (by decide) V.flag
  · rw [hv]
    obtain ⟨v1, v2, v3⟩ := V.v0
    exact ⟨fwSame d2 (by decide) v1, wordSame8 d2 (by decide) v2, w64 (o := 512) (y := fL 32) (by simp [toVD]) (ev64 v3)⟩
  · rw [hv]
    obtain ⟨v1, v2, v3⟩ := V.v1
    exact ⟨fwSame d2 (by decide) v1, wordSame8 d2 (by decide) v2, w64 (o := 352) (y := fL 40) (by simp [toVD]) (ev64 v3)⟩
  · rw [hqd] at hq
    obtain ⟨q1, q2, q3, ⟨q4, q5, q6⟩, ⟨q7, q8, q9⟩, q10⟩ := V.quad q hq
    have hq0 : q.f0 = firstVal a d x padsW 0 := by
      unfold firstV at hq
      dsimp only at hq
      split at hq
      · cases hq
      · cases hq; rfl
    obtain ⟨x0, x1, x2⟩ := s8 q1; obtain ⟨y0, y1, y2⟩ := s8 q2; obtain ⟨z0, z1, z2⟩ := s8 q3; obtain ⟨t0, t1, t2⟩ := s8 q10
    exact ⟨⟨ln a0 (by decide) x0, ln a1 (by decide) x1, (W3.keptS (by simp [keepRs])).trans (B2.rbx.trans (by rw [hq0]))⟩, ⟨_, fwSame d2 (by decide) y2, ln b0 (by decide) y0, ln b1 (by decide) y1, rfl⟩,
      ⟨_, fwSame d2 (by decide) z2, ln c0 (by decide) z0, ln c1 (by decide) z1, rfl⟩, ⟨ln d0 (by decide) q4, ln d1 (by decide) q5, (W3.keptS (by simp [keepRs])).trans q6⟩,
      ⟨ln e0 (by decide) q7, ln e1 (by decide) q8, (W3.keptS (by simp [keepRs])).trans q9⟩, ⟨ln f0 (by decide) t0, ln f1 (by decide) t1, (W3.regs (.r9, fL 232) (by simp)).trans (ev64 t2)⟩⟩

end

end

#guard_axioms LRun.scrWord
#guard_axioms FirstEvd.freed
#guard_axioms FirstA.fin

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
