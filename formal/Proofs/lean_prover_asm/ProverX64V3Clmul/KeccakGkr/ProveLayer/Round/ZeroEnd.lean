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
open Row (lf LayerArgs)

set_option Elab.async false

public section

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
variable [Kraken.Labels] {env : Env} {v : ℕ → BitVec 64} {s : E}

/-- The byte `j` of the words `v`. -/
theorem zZ_val (hv : ∀ t < 9, env.load 0 (11472 + 8 * t) 8 = v t) {j : Nat} (hj : j < 72) : ((zZ j).eval env).toNat = (v (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff := by
  show ((UnOp.zext .W8).apply .W32 (BinOp.apply .shr .W64 (env.load 0 (11472 + 8 * (j / 8)) 8) _)).toNat = _
  rw [zext8_toNat, hv _ (by omega), show (Sym.lit (256 * (j / 32) + 8 * (j % 8))).eval env = BitVec.ofNat 64 _ from rfl, shr_lit72 _ hj]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm

theorem zI_lt (hv : ∀ t < 9, env.load 0 (11472 + 8 * t) 8 = v t) {j : Nat} (hj : j < 72) : ((zI j).eval env).toNat < 766 := by
  have hz := zZ_val hv hj
  have hb : (v (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have := (ProveLayer.tri_toNat (a := (zZ j).eval env) (by rw [hz]; exact hb)).1
  show (BinOp.apply .add .W64 ((zZ j).eval env) (BinOp.apply .mul .W64 ((zZ j).eval env) (BitVec.ofNat 64 2))).toNat < 766
  rw [this, hz]; omega

/-- **The sum of the first `n` entries** is the model's. -/
theorem zS_val (hv : ∀ t < 9, env.load 0 (11472 + 8 * t) 8 = v t) (ht : EvalAt env.mem0 (env.base 1) s 72) : ∀ n ≤ 72, ∃ e : E, (zS 0 n).eval env = (toF e).c0 ∧ (zS 1 n).eval env = (toF e).c1 ∧
    (zS 2 n).eval env = (toF e).c2 ∧ e = (List.range n).foldl (fun acc k ↦ acc + PolyEval.new s 72 k ((v (k / 8) >>> (8 * (k % 8))).toNat &&& 0xff)) 0 := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨0, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨e, h0, h1, h2, he⟩ := ih (by omega)
    have hz := zZ_val hv (j := n) (by omega)
    set b := (v (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff with hb
    have hb256 : b < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
    have hidx : ((Sym.bin .mul .W64 (zI n) (.lit 8)).eval env).toNat = 24 * b := by
      rw [← hz]; exact (ProveLayer.tri_toNat (by rw [hz]; exact hb256)).2
    obtain ⟨x0, x1, x2⟩ := ht (256 * n + b) (by omega)
    rw [show (256 * n + b) / 256 = n by omega, show (256 * n + b) % 256 = b by omega, show 24 * (256 * n + b) = 6144 * n + 24 * b by omega] at x0 x1 x2
    have hl : ∀ {t : Nat} {w : BitVec 64}, KeccakF.WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 (6144 * n + 24 * b + 8 * t)) w → (zL t n).eval env = w := fun {t w} h ↦ by
      show env.load 1 (6144 * n + 8 * t + ((Sym.bin .mul .W64 (zI n) (.lit 8)).eval env).toNat) 8 = w
      rw [hidx, show 6144 * n + 8 * t + 24 * b = 6144 * n + 24 * b + 8 * t by omega]
      exact KeccakF.load_of_wordAt h
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat] at x1
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat] at x2
    refine ⟨e + PolyEval.new s 72 n b, ?_, ?_, ?_, ?_⟩
    · show (zS 0 n).eval env ^^^ (zL 0 n).eval env = _
      rw [h0, hl (t := 0) x0, toF_add]; rfl
    · show (zS 1 n).eval env ^^^ (zL 1 n).eval env = _
      rw [h1, hl (t := 1) x1, toF_add]; rfl
    · show (zS 2 n).eval env ^^^ (zL 2 n).eval env = _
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
  have hv : ∀ t < 9, env.load 0 (11472 + 8 * t) 8 = BitVec.ofNat 64 (w 0 t) := fun t ht ↦ by
    have := hs.2 t (by omega)
    rw [lf_add, show (⟨t / 9 % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 from Fin.ext (by show t / 9 % 8 = 0; omega), Nat.mod_eq_of_lt ht] at this
    rw [show 11472 + 8 * t = (11456 + 8 * t) + 16 by omega]
    exact fl_eval (c := a.call rt S m0) this
  have hev : EvalAt env.mem0 (env.base 1) x.s 72 := by rw [hb1]; exact K.held.roundOk.eval
  refine B.walkS hp he hpc 0 (w := []) (r := [(P.eval, 442368)]) ziRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun b h ↦ List.mem_singleton.mp h ▸ B.run.block_reg he hb) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial ⟨kn_fr (c := a.call rt S m0) (o := 1152) (v := 72#64) K.held.roundOk.lens.1, kn_fr (c := a.call rt S m0) (o := 1144) (v := (Sym.ptr 1 0).eval env) (by
      rw [show (Sym.ptr 1 0).eval env = P.eval from (BitVec.add_zero _).trans hb1]; exact K.held.words4.eval.2), trivial⟩ (Cfg.allOf_of_forall fun p hp ↦ ?_) fun T hT s1 W p1 L1 ↦ ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact zI_lt hv (List.mem_range.mp hj)
  obtain rfl := List.mem_singleton.mp hT
  have E1 : Eff (a.call rt S m0) (allK a P) [(0, 16), (1352, 1376)] st.data.dmem s1.data.dmem := walk_eff he B.run L1 (allK_kept fun _ h ↦ h) fun _ h ↦ absurd h List.not_mem_nil
  have K1 := K.eff E1 (by decide)
  obtain ⟨e, z0, z1, z2, he'⟩ := zS_val hv hev 72 (Nat.le_refl _)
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
    · refine fw_of (c := a.call rt S m0) (o := 1336) (W.wordS (r := 0) (o := 1352) (v := .bin .xor .W64 (.bin .xor .W64 (fL 192) (zS 0 72)) (fL 256)) (by simp [toZI]) rfl ?_)
      show (fL 192).eval env ^^^ (zS 0 72).eval env ^^^ (fL 256).eval env = _
      rw [fl a0, z0, fl b0]; rfl
    · refine fw_of (c := a.call rt S m0) (o := 1344) (W.wordS (r := 0) (o := 1360) (v := .bin .xor .W64 (.bin .xor .W64 (fL 200) (zS 1 72)) (fL 264)) (by simp [toZI]) rfl ?_)
      show (fL 200).eval env ^^^ (zS 1 72).eval env ^^^ (fL 264).eval env = _
      rw [fl a1, z1, fl b1]; rfl
    · refine fw_of (c := a.call rt S m0) (o := 1352) (W.wordS (r := 0) (o := 1368) (v := .bin .xor .W64 (.bin .xor .W64 (fL 512) (zS 2 72)) (fL 352)) (by simp [toZI]) rfl ?_)
      show (fL 512).eval env ^^^ (zS 2 72).eval env ^^^ (fL 352).eval env = _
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

end

end

#guard_axioms zS_val
#guard_axioms ZKeep.coef

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
