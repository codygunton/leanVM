module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroTurn
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Lookup
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The coefficient where the coordinate is zero (x86-64)

- `zS_val`: the code's `72` lookups are `PolyEval`'s value of a sum;
- `ZLoop.done`: from the loop's end (`6643`): the weights' block is freed, and the coefficient is written, to `CoefCut` (`6702`);
- `MidCut.zero`: from `6546` to there, or to a refused allocation of `eq_table`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.FieldE
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (WordsAt AddSpec roundAddLabel addFrame)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

public section

/-! ## Numbers -/

theorem shl3 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * n) := by
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, show NativeRustcX64.Sym.shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-! ## The lookups -/

theorem toF_add (x y : E) : toF (x + y) = (toF x).add (toF y) := by
  rw [← toF_toE ((toF x).add (toF y)), toE_add]
  rfl

theorem shr_lit72 (x : BitVec 64) {j : Nat} (hj : j < 72) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 (256 * (j / 32) + 8 * (j % 8))) = x >>> (8 * (j % 8)) := by
  have hc : NativeRustcX64.Sym.shiftCount .W64 (BitVec.ofNat 64 (256 * (j / 32) + 8 * (j % 8))) = 8 * (j % 8) :=
    (by decide : ∀ j < 72, NativeRustcX64.Sym.shiftCount .W64 (BitVec.ofNat 64 (256 * (j / 32) + 8 * (j % 8))) = 8 * (j % 8)) j hj
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, hc]
  rfl

section
variable [Kraken.Labels] {env : Env} {v : ℕ → BitVec 64} {s : E} {w : ℕ → Sym} {q N : ℕ}

/-- The byte `j` of the words `v`. -/
theorem zZ_val (hv : ∀ t, 8 * t < N → (w t).eval env = v t) (hN : N ≤ 72) {j : Nat} (hj : j < N) : ((zZ w j).eval env).toNat = (v (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff := by
  show ((UnOp.zext .W8).apply .W32 (BinOp.apply .shr .W64 ((w (j / 8)).eval env) _)).toNat = _
  rw [zext8_toNat, hv _ (by omega), show (Sym.lit (256 * (j / 32) + 8 * (j % 8))).eval env = BitVec.ofNat 64 _ from rfl, shr_lit72 _ (by omega)]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm

theorem zI_lt (hv : ∀ t, 8 * t < N → (w t).eval env = v t) (hN : N ≤ 72) {j : Nat} (hj : j < N) : ((zI w j).eval env).toNat < 766 := by
  have hz := zZ_val hv hN hj
  have hb : (v (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have := (ProveLayer.tri_toNat (a := (zZ w j).eval env) (by rw [hz]; exact hb)).1
  show (BinOp.apply .add .W64 ((zZ w j).eval env) (BinOp.apply .mul .W64 ((zZ w j).eval env) (BitVec.ofNat 64 2))).toNat < 766
  rw [this, hz]; omega

/-- **The sum of the first `n` entries** is the model's. -/
theorem zS_val (hv : ∀ t, 8 * t < N → (w t).eval env = v t) (hN : N ≤ 72) (ht : EvalAt env.mem0 (env.base q) s N) : ∀ n ≤ N, ∃ e : E, (zS q w 0 n).eval env = (toF e).c0 ∧ (zS q w 1 n).eval env = (toF e).c1 ∧
    (zS q w 2 n).eval env = (toF e).c2 ∧ e = (List.range n).foldl (fun acc k ↦ acc + PolyEval.new s N k ((v (k / 8) >>> (8 * (k % 8))).toNat &&& 0xff)) 0 := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨0, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨e, h0, h1, h2, he⟩ := ih (by omega)
    have hz := zZ_val hv hN (j := n) (by omega)
    set b := (v (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff with hb
    have hb256 : b < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
    have hidx : ((Sym.bin .mul .W64 (zI w n) (.lit 8)).eval env).toNat = 24 * b := by
      rw [← hz]; exact (ProveLayer.tri_toNat (by rw [hz]; exact hb256)).2
    obtain ⟨x0, x1, x2⟩ := ht (256 * n + b) (by omega)
    dsimp only at x0 x1 x2
    rw [show (256 * n + b) / 256 = n by omega, show (256 * n + b) % 256 = b by omega, show 24 * (256 * n + b) = 6144 * n + 24 * b by omega] at x0 x1 x2
    have hl : ∀ {t : Nat} {y : BitVec 64}, KeccakF.WordAt env.mem0 (env.base q + BitVec.ofNat 64 (6144 * n + 24 * b + 8 * t)) y → (zL q w t n).eval env = y := fun {t y} h ↦ by
      show env.load q (6144 * n + 8 * t + ((Sym.bin .mul .W64 (zI w n) (.lit 8)).eval env).toNat) 8 = y
      rw [hidx, show 6144 * n + 8 * t + 24 * b = 6144 * n + 24 * b + 8 * t by omega]
      exact KeccakF.load_of_wordAt h
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat] at x1
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat] at x2
    refine ⟨e + PolyEval.new s N n b, ?_, ?_, ?_, ?_⟩
    · show (zS q w 0 n).eval env ^^^ (zL q w 0 n).eval env = _
      rw [h0, hl (t := 0) x0, toF_add]; rfl
    · show (zS q w 1 n).eval env ^^^ (zL q w 1 n).eval env = _
      rw [h1, hl (t := 1) x1, toF_add]; rfl
    · show (zS q w 2 n).eval env ^^^ (zL q w 2 n).eval env = _
      rw [h2, hl (t := 2) x2, toF_add]; rfl
    · rw [he, List.range_succ, List.foldl_append]; rfl

end

section
variable [Host] {k S Si Sl : Nat} {rt : Runtime} {a : LayerArgs} {d i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {buf : BitVec 64} {H n : Nat} {st : MachineState}

/-- **The coefficient.** -/
theorem ZKeep.coef (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hr : 4 ≤ i ∧ i < a.claim.point.length) (h0 : a.claim.point.getD i 0 = 0) (hM : RdModel a d i x base tw ts padsW pads sp pf)
    (B : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 st.data) (K : ZKeep a i m0 P h x tw padsW st.data) {w : SumsW} (hw : evalSums x.s (w 0) = valueAtOneW (basisAt x.s) x.s (roundData a x.s) tw.src tw.layout padsW (a.claim.point.drop (i + 1)))
    (hs : WordsAt st.data.dmem (lf m0 11456) 72 fun j ↦ w ⟨j / 9 % 8, Nat.mod_lt _ (by decide)⟩ (j % 9)) (hpc : st.pc = Host.addrOf (k + 6649)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6702) ∧ CoefCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st'.data) st := by
  have hb : (P.eval, 442368) ∈ P.blocks a.claim.point.length := by simp [Ptrs3.blocks]
  set env := sE st.data (a.call rt S m0) [] [] [(P.eval, 442368)] (Host.addrOf (k + 0)).toBitVec with hEnv
  have hb1 : env.base 1 = P.eval := Env.base_eq (n := 442368) rfl
  have hv : ∀ t, 8 * t < 72 → (zW 11472 t).eval env = BitVec.ofNat 64 (w 0 t) := fun t ht ↦ by
    have ht : t < 9 := by omega
    show env.load 0 (11472 + 8 * t) 8 = _
    have := hs.2 t (by omega)
    dsimp only at this
    rw [lf_add, show (⟨t / 9 % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 from Fin.ext (by show t / 9 % 8 = 0; omega), Nat.mod_eq_of_lt ht] at this
    rw [show 11472 + 8 * t = (11456 + 8 * t) + 16 by omega]
    exact fl_eval (c := a.call rt S m0) this
  have hev : EvalAt env.mem0 (env.base 1) x.s 72 := by rw [hb1]; exact K.held.roundOk.eval
  refine B.walkS hp he hpc 0 (w := []) (r := [(P.eval, 442368)]) ziRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun b h ↦ List.mem_singleton.mp h ▸ B.run.block_reg he hb) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial ⟨kn_fr (c := a.call rt S m0) (o := 1152) (v := 72#64) K.held.roundOk.lens.1, kn_fr (c := a.call rt S m0) (o := 1144) (v := (Sym.ptr 1 0).eval env) (by
      rw [show (Sym.ptr 1 0).eval env = P.eval from (BitVec.add_zero _).trans hb1]; exact K.held.words4.eval.2), trivial⟩ (Cfg.allOf_of_forall fun p hp ↦ ?_) fun T hT s1 W p1 L1 ↦ ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact zI_lt (w := zW 11472) hv (Nat.le_refl _) (List.mem_range.mp hj)
  obtain rfl := List.mem_singleton.mp hT
  have E1 : Eff (a.call rt S m0) (allK a P) [(0, 16), (1352, 1376)] st.data.dmem s1.data.dmem := walk_eff he B.run L1 (allK_kept fun _ h ↦ h) fun _ h ↦ absurd h List.not_mem_nil
  have K1 := K.eff E1 (by decide)
  obtain ⟨e, z0, z1, z2, he'⟩ := zS_val (w := zW 11472) (q := 1) hv (Nat.le_refl _) hev 72 (Nat.le_refl _)
  have he' : e = evalSums x.s (w 0) := he'
  rw [hw] at he'
  obtain ⟨a0, a1, a2⟩ := K.v0
  obtain ⟨b0, b1, b2⟩ := K.v1
  rw [lf8] at a1 b1
  have fl : ∀ {o : Nat} {y : BitVec 64}, FW m0 st.data o y.toNat → (fL o).eval env = y := fun h ↦ fl_eval64 (c := a.call rt S m0) h
  have hsum : toF (tw.values.1 + tw.values.2 + e) = ((toF tw.values.1).add (toF e)).add (toF tw.values.2) := by rw [← toF_add, ← toF_add]; congr 1; ring
  have c1 : SplitAt s1.data.dmem (lf m0 1336) (lf m0 1352) (tw.values.1 + tw.values.2 + e) := by
    unfold SplitAt
    rw [hsum, lf8]
    refine ⟨?_, ?_, ?_⟩
    · refine fw_of (c := a.call rt S m0) (o := 1336) (W.wordS (r := 0) (o := 1352) (v := .bin .xor .W64 (.bin .xor .W64 (fL 192) (zS 1 (zW 11472) 0 72)) (fL 256)) (by simp [toZI]) rfl ?_)
      show (fL 192).eval env ^^^ (zS 1 (zW 11472) 0 72).eval env ^^^ (fL 256).eval env = _
      rw [fl a0, z0, fl b0]; rfl
    · refine fw_of (c := a.call rt S m0) (o := 1344) (W.wordS (r := 0) (o := 1360) (v := .bin .xor .W64 (.bin .xor .W64 (fL 200) (zS 1 (zW 11472) 1 72)) (fL 264)) (by simp [toZI]) rfl ?_)
      show (fL 200).eval env ^^^ (zS 1 (zW 11472) 1 72).eval env ^^^ (fL 264).eval env = _
      rw [fl a1, z1, fl b1]; rfl
    · refine fw_of (c := a.call rt S m0) (o := 1352) (W.wordS (r := 0) (o := 1368) (v := .bin .xor .W64 (.bin .xor .W64 (fL 512) (zS 1 (zW 11472) 2 72)) (fL 352)) (by simp [toZI]) rfl ?_)
      show (fL 512).eval env ^^^ (zS 1 (zW 11472) 2 72).eval env ^^^ (fL 352).eval env = _
      rw [fl a2, z2, fl b2]; rfl
  refine .done _ ⟨W.stop, p1, hr, K1.held, K1.quad, ⟨?_, fun q hq ↦ ?_, ?_, ?_⟩, K1.round, ?_, hM⟩
  · refine (W.regs (.r12, .ptr 0 1696) (by simp [toZI])).trans ?_
    rw [show lf m0 1680 = (a.call rt S m0).l + BitVec.ofNat 64 1696 from lf_eq (a.call rt S m0) 1680]
    exact ev_ptr0 1696
  · exact (W.regs (.r13, fL 416) (by simp [toZI])).trans (fl (K.quad.some q hq).2.1.2.2)
  · refine (W.regs (.r14, .bin .add .W64 (fL 384) (.lit 1)) (by simp [toZI])).trans ?_
    show (fL 384).eval env + BitVec.ofNat 64 1 = _
    rw [show (fL 384).eval env = BitVec.ofNat 64 i from fl_eval (c := a.call rt S m0) K.round.1, ← BitVec.ofNat_add]
  · exact (W.regs (.r15, fL 560) (by simp [toZI])).trans (fl K.held.words1.point)
  · intro j hj
    unfold coefsW
    dsimp only
    rw [ite_eq_left h0, lf_add]
    interval_cases j
    · exact elem_of_split K1.c0
    · rw [← he']; exact elem_of_split c1
    · exact elem_of_split K1.c2

/-- **The loop's end**: the weights' block is freed, and the coefficient is written. -/
theorem ZLoop.done (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hr : 4 ≤ i ∧ i < a.claim.point.length) (h0 : a.claim.point.getD i 0 = 0) (hM : RdModel a d i x base tw ts padsW pads sp pf)
    (hn : n = 2 ^ (a.claim.point.length - (i + 1))) (Z : ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n n st.data) (hpc : st.pc = Host.addrOf (k + 6643)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6702) ∧ ∃ σ', CoefCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ' st'.data) st := by
  obtain ⟨hnl, -⟩ := Z.lt he
  have hpos : 0 < n := by rw [hn]; exact Nat.two_pow_pos _
  refine Z.pt.walkS hp he hpc 6649 (fx := [.got "free"]) (w := []) (r := []) zhRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  simp only [toZH, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · have hc : decide ((fL 3008).eval (sE st.data (a.call rt S m0) [.got "free"] [] [] (Host.addrOf (k + 6649)).toBitVec) = 0#64) = true := W.conds (.cmp .eq .W64 (fL 3008) (.lit 0), true) (by simp)
    rw [show (fL 3008).eval (sE st.data (a.call rt S m0) [.got "free"] [] [] (Host.addrOf (k + 6649)).toBitVec) = BitVec.ofNat 64 n from fl_eval (c := a.call rt S m0) Z.vec, decide_eq_true_eq] at hc
    have := congrArg BitVec.toNat hc
    rw [nat64 (by omega)] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp hpos)
  have E1 : Eff (a.call rt S m0) ((buf, 24 * n) :: allK a P) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he Z.pt.run L1 zK_kept fun _ h ↦ absurd h List.not_mem_nil
  have A1 : AtCall k (a.call rt S m0) lines _ sp pf pv σ "free" 6649 s1 := ⟨p1, W.stop.1, W.stop.2⟩
  have hnot : (buf, 24 * n) ∉ P.blocks a.claim.point.length := (List.nodup_cons.mp (run_nodup Z.pt.run)).1
  refine A1.free L he (.refl _) (b := (buf, 24 * n)) ((W.regs (.rdi, .reg .r15) (List.mem_singleton_self _)).trans Z.r15) (List.mem_cons_self ..) (List.sublist_cons_self ..) hnot fun s2 σ2 A2 K2 _ _ ↦ ?_
  have E2 : Eff (a.call rt S m0) (allK a P) [(0, 16)] st.data.dmem s2.data.dmem := by
    refine Eff.trans (fun q hq ↦ E1 q (hq.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩)) (K2.lst.eff fun b hb q hq ↦ ?_)
    have hk : KeptB (a.call rt S m0) ((buf, 24 * n) :: P.blocks a.claim.point.length) b := zK_kept b (List.mem_cons_of_mem _ hb)
    refine ⟨hk.keep he p1.run hq, hk.apart he p1.run (.inl (List.mem_cons_self ..)) (fun e ↦ ?_) hq, id⟩
    subst e
    exact ((allK_kept (bl := P.blocks a.claim.point.length) (fun _ h ↦ h) _ hb).elim hnot fun hrs ↦ (Z.pt.run.block_off he (List.mem_cons_self ..) hq).2.2 ⟨_, hrs, hq⟩)
  have S2 := (E2.fr (c := a.call rt S m0) (R := [(11456, 12032)]) (by decide) : Same (FrB m0 [(11456, 12032)]) _ _)
  refine ((Z.keep.eff E2 (by decide)).coef hp he hr h0 hM A2.toBase (w := zSum a i x.s tw padsW H n) (by rw [hn]; exact (valueAtOneW_eq x.s Z.lay.m).symm)
    (wordsSame S2 Z.sums fun j hj ↦ by rw [lf_add]; exact ⟨(11456, 12032), by simp, 11456 + j, by omega, by simp only; omega, rfl⟩) A2.pc).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, _, h2⟩

omit [Host] in
theorem eq_site : (6558, some Field.MultilinearEqTable.entryLabel) ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide

/-- **The sums' buffer is clear.** -/
theorem MidCut.clear (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (M : MidCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st.data)
    (hpc : st.pc = Host.addrOf (k + 6546)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6555) ∧ Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 st'.data ∧ ZKeep a i m0 P h x tw padsW st'.data ∧
      WordsAt st'.data.dmem (lf m0 11456) 72 (fun _ ↦ 0) ∧ reg st'.data .rbx = BitVec.ofNat 64 (a.claim.point.length - (i + 1)) ∧ reg st'.data .r15 = a.pb.1 + BitVec.ofNat 64 (24 * (i + 1))) st := by
  have K0 : ZKeep a i m0 P h x tw padsW st.data := ⟨M.keep.held, M.keep.quad, M.keep.v0, M.keep.v1, M.round, M.c0, M.c2⟩
  have hN := he.point_lt
  have hN : 24 * a.claim.point.length ≤ 2 ^ 64 := hN
  have hi := M.range.2
  refine M.pt.walkS hp he hpc 6555 (fx := [.got "memset"]) (w := []) (r := []) zaRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E1 : Eff (a.call rt S m0) (allK a P) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he M.pt.run L1 (allK_kept fun _ h ↦ h) fun _ h ↦ absurd h List.not_mem_nil
  have hfr := he.frameOk.1
  have hb : ((a.call rt S m0).l + BitVec.ofNat 64 11472).toNat = (a.call rt S m0).l.toNat + 11472 := hfr.base_add (o := 11472) (by show 11472 < 74480; decide)
  have hcl : (a.call rt S m0).l.toNat + 74480 ≤ 2 ^ 64 := hfr.frame_nw
  have rbx : reg s1.data .rbx = BitVec.ofNat 64 (a.claim.point.length - (i + 1)) := by
    refine (W.regs (.rbx, .bin .sub .W64 (fL 152) (.reg .r14)) (by simp [toZA])).trans ?_
    show (fL 152).eval _ - reg st.data .r14 = _
    rw [show (fL 152).eval (sE st.data (a.call rt S m0) [.got "memset"] [] [] (Host.addrOf (k + 6555)).toBitVec) = _ from fl_eval (c := a.call rt S m0) M.keep.held.words1.nPoint, M.r14]
    apply BitVec.eq_of_toNat_eq
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [nat64 (by omega), nat64 (by omega)]; omega), nat64 (by omega), nat64 (by omega), nat64 (by omega)]
  have r15 : reg s1.data .r15 = a.pb.1 + BitVec.ofNat 64 (24 * (i + 1)) := by
    refine (W.regs (.r15, .bin .add .W64 (fL 560) (.bin .mul .W64 (fL 96) (.lit 8))) (by simp [toZA])).trans ?_
    show (fL 560).eval _ + (fL 96).eval _ * BitVec.ofNat 64 8 = _
    rw [show (fL 560).eval (sE st.data (a.call rt S m0) [.got "memset"] [] [] (Host.addrOf (k + 6555)).toBitVec) = _ from fl_eval64 (c := a.call rt S m0) M.keep.held.words1.point,
      show (fL 96).eval (sE st.data (a.call rt S m0) [.got "memset"] [] [] (Host.addrOf (k + 6555)).toBitVec) = _ from fl_eval (c := a.call rt S m0) M.round.2, ← BitVec.ofNat_mul, show 3 * (i + 1) * 8 = 24 * (i + 1) by omega]
  refine p1.run.memset L.memset L.fits he p1.rsp p1.df W.stop.1 (p := (a.call rt S m0).l + BitVec.ofNat 64 11472) (n := 576) ((W.regs (.rdi, .ptr 0 11472) (by simp [toZA])).trans (ev_ptr0 11472))
    (by rw [W.regs (.rdx, .lit 576) (by simp [toZA])]; rfl) (by decide) (by unfold NoWrap; omega) (dr := [(0, 16), (11472, 12048)]) (fun q hq ↦ ?_) (List.mem_cons_self ..) fun s2 h1 h2 h3 L2 h5 ↦ ?_
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact .inl ⟨(11472, 12048), by simp, 11472 + j, by omega, by omega, by simp, by simp only; omega, Prove.add_add_ofNat ..⟩
  have A1 : AtCall k (a.call rt S m0) lines _ sp pf pv σ "memset" 6555 s1 := ⟨p1, W.stop.1, W.stop.2⟩
  have stk : ∀ q, InRange ((a.call rt S m0).l + BitVec.ofNat 64 11472) 576 q → skipK.Stk (a.call rt S m0).dc q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [Prove.add_add_ofNat]
    exact hfr.frame_stack (o := 11472 + j) (show _ < 74480 by omega)
  have E2 : Eff (a.call rt S m0) (allK a P) [(0, 16), (11472, 12048)] st.data.dmem s2.data.dmem :=
    (E1.mono (fun _ h ↦ h) (by decide)).trans (L2.eff fun b hb q hq ↦ by
      have hk := (allK_kept (m0 := m0) (rt := rt) (S := S) (fun _ h ↦ h) b hb).keep he p1.run hq
      exact ⟨hk, id, fun h ↦ hk.2.2 (stk q h)⟩)
  have A2 : AtL k (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 6555 s2 := ⟨⟨L2.rsp, (h2 .rbp rfl).trans p1.rbp, L2.df, saved_keep' he p1.run p1.saved L2 fun q hq ↦ hq.elim False.elim fun hq ↦ .inr ?_, h3⟩, h1.trans A1.ret⟩
  · refine .done _ ⟨A2.pc, A2.toBase, K0.eff E2 (by decide), ⟨?_, fun j hj ↦ ?_⟩, (h2 .rbx rfl).trans rbx, (h2 .r15 rfl).trans r15⟩
    · rw [show lf m0 11456 = (a.call rt S m0).l + BitVec.ofNat 64 11472 from lf_eq (a.call rt S m0) 11456]; unfold NoWrap; omega
    · rw [show lf m0 11456 = (a.call rt S m0).l + BitVec.ofNat 64 11472 from lf_eq (a.call rt S m0) 11456]
      rw [show reg s1.data .rsi = 0#64 from W.regs (.rsi, .lit 0) (by simp [toZA])] at h5
      exact wordAt_zero h5 (by omega)
  · exact sub_in (b := ((a.call rt S m0).l, 74480)) (o := 11472) (n := 576) (by show 11472 + 576 ≤ 74480; decide) hq

/-- **Where the coordinate is zero**: the coefficient between the two from the value at `1`, to `.L596` (`6702`), or a refused allocation of `eq_table`. -/
theorem MidCut.zero (L : Lib (a.call rt S m0) Sl) (hadd : AddSpec rt Si) (hSi : Fits (a.call rt S m0) (Si + addFrame)) {Sc : Nat} (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc)
    (hSe : ∀ j < 59, Fits (a.call rt S m0) (frameSize + stackFor j Sc)) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0))
    (M : MidCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st.data) (h0 : a.claim.point.getD i 0 = 0) (hpc : st.pc = Host.addrOf (k + 6546)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6702) ∧ ∃ lines' σ', CoefCut rt S a d i m0 lines' P h x base tw ts padsW pads sp pf pv σ' st'.data) st := by
  have hM := M.model
  have hi := M.range.2
  obtain ⟨H, l1, l2, l3, l4⟩ := hM.zeroLay hi h0
  refine bindR ((M.clear L hp he hpc).mono fun _ h ↦ .inl h) fun s1 ⟨g1, B1, K1, z1, rbx, r15⟩ _ ↦ ?_
  have hroom := (K1.held.room_lt he).1
  set e := a.claim.point.length - (i + 1) with hedef
  have he48 : e < 59 := by
    by_contra hc
    have h1 : 2 ^ 59 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : tw.layout.m * tw.layout.segments = 2 * (H * tw.layout.segments) := by rw [l1, Nat.mul_assoc]
    rw [h2, l3] at hroom
    omega
  refine B1.walkS hp he g1 6559 (w := []) (r := []) zbRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT s2 W p2 L2 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E2 : Eff (a.call rt S m0) (allK a P) [(0, 16)] s1.data.dmem s2.data.dmem := walk_eff he B1.run L2 (allK_kept fun _ h ↦ h) fun _ h ↦ absurd h List.not_mem_nil
  have A2 : AtCall k (a.call rt S m0) lines _ sp pf pv σ Field.MultilinearEqTable.entryLabel 6559 s2 := ⟨p2, W.stop.1, W.stop.2⟩
  obtain ⟨-, c2, c3, c4⟩ := p2.run.claim_vec he (b := a.pb) (xs := a.claim.point) (.inl ⟨rfl, rfl⟩)
  have c2' : a.pb.1.toNat + 24 * a.claim.point.length ≤ 2 ^ 64 := c2
  have hx : (a.claim.point.drop (i + 1)).length = e := List.length_drop ..
  have hsub : ∀ q, InRange (a.pb.1 + BitVec.ofNat 64 (24 * (i + 1))) (24 * (a.claim.point.drop (i + 1)).length) q → ClB (a.call rt S m0) q := fun q hq ↦
    c4 q (sub_in (b := (a.pb.1, 24 * a.claim.point.length)) (show _ ≤ 24 * a.claim.point.length by rw [hx]; omega) hq)
  have hw : NoWrap (a.pb.1 + BitVec.ofNat 64 (24 * (i + 1))) (24 * (a.claim.point.drop (i + 1)).length) := by
    have h1 := (BitVec.toNat_add a.pb.1 (BitVec.ofNat 64 (24 * (i + 1)))).le.trans (Nat.mod_le _ _)
    have h2 : (BitVec.ofNat 64 (24 * (i + 1))).toNat ≤ 24 * (i + 1) := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    unfold NoWrap; rw [hx]; omega
  refine A2.eqTable heq hSc he W.reach (i := 6558) eq_site (xs := a.claim.point.drop (i + 1)) (by rw [hx]; exact he48) (by rw [hx]; exact hSe e he48) (o := 3024)
    ((W.regs (.rdi, .ptr 0 3024) (by simp [toZB])).trans (ev_ptr0 3024)) (by decide) (by decide) (a := a.pb.1 + BitVec.ofNat 64 (24 * (i + 1))) ((W.regs (.rsi, .reg .r15) (by simp [toZB])).trans r15)
    (by rw [hx]; exact (W.regs (.rdx, .reg .rbx) (by simp [toZB])).trans rbx) (p2.run.rs_area he p2.rsp p2.df (by rw [hx]; exact hSe e he48) hw fun q hq ↦ clb_rs (hsub q hq)) ((he.clb_frame (o := 3024) (m := 24) (by decide) (by decide) hsub).imp_right fun h ↦ by omega)
    (fun j hj ↦ ?_) fun s3 σ3 l' buf A3 K3 w0 w8 w16 hE _ hb3 re3 ↦ ?_
  · have hj' : i + 1 + j < a.claim.point.length := by rw [hx] at hj; omega
    have := c3 (i + 1 + j) hj'
    rw [List.getElem_drop, Prove.add_add_ofNat, show 24 * (i + 1) + 24 * j = 24 * (i + 1 + j) by omega]
    exact this
  rw [hx] at A3 w0 w16 hE
  have E3 : Eff (a.call rt S m0) (allK a P) [(0, 16), (3024, 3048)] s1.data.dmem s3.data.dmem := (E2.mono (fun _ h ↦ h) (by decide)).trans (K3.lst.eff fun b hb q hq ↦ by
    have hk := allK_kept (m0 := m0) (rt := rt) (S := S) (fun _ h ↦ h) b hb
    have hsh : ¬(a.call rt S m0).X.Shared lines s2.data.dmem q := hk.elim (fun h ↦ (p2.run.blOff b h q hq).1) fun h ↦ p2.run.stackX q (.inr (.inr (.inr ⟨b, h, hq⟩)))
    exact ⟨hk.keep he p2.run hq, fun h ↦ hsh (.inl (.inr (.inr h))), fun h ↦ hsh (.inl (h.resolve_right id))⟩)
  have K3' := K1.eff E3 (by decide)
  have S3 := (E3.fr (c := a.call rt S m0) (R := [(11456, 12032)]) (by decide) : Same (FrB m0 [(11456, 12032)]) _ _)
  have z3 := wordsSame S3 z1 fun j hj ↦ by rw [lf_add]; exact ⟨(11456, 12032), by simp, 11456 + j, by omega, by simp only; omega, rfl⟩
  have w0' : FW m0 s3.data 3008 (2 ^ e) := fw_of (c := a.call rt S m0) w0
  have w8' : FW m0 s3.data 3016 buf.toNat := fw_of (c := a.call rt S m0) w8
  have hpos := Nat.two_pow_pos e
  have hlt : 24 * 2 ^ e < 2 ^ 64 := by
    have : 2 ^ e ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hH : H ≤ 2 ^ e := by rw [← l3]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h ↦ by rw [h] at l3; omega)
  have w16' : FW m0 s3.data 3024 (2 ^ e) := fw_of (c := a.call rt S m0) w16
  have v1 : (fL 3024).eval (sE s3.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (2 ^ e) := fl_eval (c := a.call rt S m0) w16'
  have v2 : (fL 32).eval (sE s3.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 H := by
    have := K3'.held.table.layout.2.2.2
    rw [l1, Nat.mul_div_cancel_left _ (by decide)] at this
    exact fl_eval (c := a.call rt S m0) this
  have nz : ∀ {o v : Nat}, (fL o).eval (sE s3.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 v → 0 < v → v < 2 ^ 64 → (tzC o).eval (sE s3.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) ≠ true := fun {o v} h h1 h2 hc ↦ by
    have hc : decide ((fL o).eval (sE s3.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) &&& (fL o).eval (sE s3.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = 0#64) = true := hc
    rw [h, BitVec.and_self, decide_eq_true_eq] at hc
    have := congrArg BitVec.toNat hc
    rw [nat64 h2] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp h1)
  refine A3.toBase.walkS hp he A3.pc 0 (w := []) (r := []) zcRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT s4 W4 p4 L4 ↦ ?_
  simp only [toZC, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · exact absurd (W4.conds (tzC 3024, true) (by simp)) (nz v1 hpos (by omega))
  · exact absurd (W4.conds (tzC 32, true) (by simp)) (nz v2 l2 (by omega))
  have hkb : ∀ b ∈ (buf, 24 * 2 ^ e) :: allK a P, KeptB (a.call rt S m0) ((buf, 24 * 2 ^ e) :: P.blocks a.claim.point.length) b := zK_kept
  have E4 : Eff (a.call rt S m0) ((buf, 24 * 2 ^ e) :: allK a P) [(0, 16)] s3.data.dmem s4.data.dmem := walk_eff he A3.run L4 hkb fun _ h ↦ absurd h List.not_mem_nil
  have E4' : Eff (a.call rt S m0) (allK a P) [(0, 16)] s3.data.dmem s4.data.dmem := fun q hq ↦ E4 q (hq.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩)
  have S4 := (E4.fr (c := a.call rt S m0) (R := [(11456, 12032), (3008, 3016)]) (by decide) : Same (FrB m0 [(11456, 12032), (3008, 3016)]) _ _)
  have Z4 : ZLoop rt S a i m0 l' P h x tw padsW sp pf pv σ3 buf H (2 ^ e) 0 s4.data := ⟨p4, K3'.eff E4' (by decide), ⟨l1, l2, l3, l4⟩, fwSame S4 (by decide) w0', fun j hj ↦ ?_,
    wordsSame S4 z3 fun j hj ↦ by rw [lf_add]; exact ⟨(11456, 12032), by simp, 11456 + j, by omega, by simp only; omega, rfl⟩, (W4.regs (.r15, fL 3016) (by simp)).trans (fl_eval64 (c := a.call rt S m0) w8')⟩
  · have R4 : ZRegs H (2 ^ e) 0 s4.data := ⟨W4.regs (.rbx, .lit 0) (by simp), W4.regs (.r12, .lit 0) (by simp), ?_, (W4.regs (.r14, .lit 0) (by simp)).trans (by rw [Nat.zero_mod]; rfl)⟩
    · refine ((Z4.run hadd hSi hp he (2 ^ e - 0) 0 s4 rfl hpos R4 ((W4.regs (.rcx, fL 32) (by simp)).trans v2) W4.stop).bind fun s5 ⟨Z5, h5⟩ ↦ Z5.done L hp he M.range h0 hM rfl h5).mono fun s6 ⟨h6, σ6, h7⟩ ↦ .inl ⟨h6, l', σ6, h7⟩
    · refine (W4.regs (.r13, .bin .add .W64 (.bin .shl .W64 (fL 3024) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (fL 3024) (.lit 3)) (.lit 2))) (by simp)).trans ?_
      show BinOp.apply .shl .W64 ((fL 3024).eval _) (BitVec.ofNat 64 3) + BinOp.apply .shl .W64 ((fL 3024).eval _) (BitVec.ofNat 64 3) * BitVec.ofNat 64 2 = _
      rw [v1, shl3, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      congr 1; omega
  · refine elemSame (E4.blk (b := (buf, 24 * 2 ^ e)) (List.mem_cons_self ..)) ?_ fun t ht ↦ ?_
    · obtain ⟨b0, b1, b2⟩ := hE j hj
      rw [ProverAsm.Mle.eqTable_getD _ (by rw [hx]; exact hj)]
      exact ⟨word_kw b0, word_kw b1, word_kw b2⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_of_lt _ (show _ < 24 * 2 ^ e by omega)

end

end

#guard_axioms zS_val
#guard_axioms ZKeep.coef
#guard_axioms MidCut.zero

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
