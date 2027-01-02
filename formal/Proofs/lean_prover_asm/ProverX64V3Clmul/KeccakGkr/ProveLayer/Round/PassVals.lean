module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EvalStep
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ProdWalk
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The next round's values from the pass's sums (x86-64)

- `passV`: the pass's values and its quad, by the eight sums; `foldW_vals`: they are the model's;
- `ValOk`: where the code keeps them;
- `Evd.valsN`, `Evd.valsQ`: from `7776` to the free of the tasks' weights, where a task has less than four rows and where it has four.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Layer (Quad interp)
open ToRound
open ProverX64V3Clmul.KeccakGkr.RowsSums hiding interp
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **The values at `0` and infinity of round `i + 1`, and the quad** where a task has four rows. -/
def passV (a : LayerArgs) (i : Nat) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) : (E × E) × Option Quad :=
  let v := valP a i x ch tw padsW
  let r := a.claim.point.getD (i + 2) 0
  if min (nextL tw.layout (tw.bound ++ [ch])).m 4 < 4 then ((v 0, v 1), none) else ((interp (v 0) (v 2) r, interp (v 1) (v 3) r), some ⟨v 0, v 4, v 1, v 5, v 6, v 7⟩)

/-- **Where the code keeps them**: the values' high limbs at `o0` and `o1`, the quad's in registers and in the frame. -/
structure ValOk (V : (E × E) × Option Quad) (o0 o1 : Nat) (m0 m : MachineData) : Prop where
  v0 : SplitAt m.dmem (lf m0 192) (lf m0 o0) V.1.1
  v1 : SplitAt m.dmem (lf m0 256) (lf m0 o1) V.1.2
  flag : WordAt m.dmem (lf m0 704) 1 (if V.2.isSome then 1 else 0)
  quad : ∀ q, V.2 = some q → SplitAt m.dmem (lf m0 608) (lf m0 1216) q.f0 ∧ SplitAt m.dmem (lf m0 640) (lf m0 672) q.f1 ∧ SplitAt m.dmem (lf m0 928) (lf m0 448) q.q01 ∧
    (FW m0 m 896 (toF q.q02).c0.toNat ∧ FW m0 m 904 (toF q.q02).c1.toNat ∧ reg m .r13 = (toF q.q02).c2) ∧ (FW m0 m 784 (toF q.q13).c0.toNat ∧ FW m0 m 792 (toF q.q13).c1.toNat ∧ reg m .r12 = (toF q.q13).c2) ∧
    SplitAt m.dmem (lf m0 864) (lf m0 232) q.q0123

/-- The frame's ranges that it speaks of but the values' high limbs. -/
abbrev voR : List (Nat × Nat) := [(192, 208), (256, 272), (704, 705), (608, 624), (1216, 1224), (640, 656), (672, 680), (928, 944), (448, 456), (896, 912), (784, 800), (864, 880), (232, 240)]

end

public section

theorem foldW_vals {a : LayerArgs} {i : Nat} {x : LayerState} {ch v : E} {tw : TailStateW} {padsW : Array WRow} :
    (foldW a i x.s tw padsW ch v).values = (passV a i x ch tw padsW).1 ∧ TailStateW.quad (foldW a i x.s tw padsW ch v) = (passV a i x ch tw padsW).2 := by
  have hr : (a.claim.point.drop (i + 2)).headD 0 = a.claim.point.getD (i + 2) 0 := by rw [List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD]
  have e : ((foldW a i x.s tw padsW ch v).values, TailStateW.quad (foldW a i x.s tw padsW ch v)) = (passW (basisAt x.s) x.s (roundData a x.s) (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) (foldWriteW (basisAt x.s) x.s tw.src tw.layout padsW (tw.bound ++ [ch]))).2 := rfl
  have e2 : (passW (basisAt x.s) x.s (roundData a x.s) (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) (foldWriteW (basisAt x.s) x.s tw.src tw.layout padsW (tw.bound ++ [ch]))).2 = passV a i x ch tw padsW := by
    unfold passW passV
    dsimp only
    rw [hr]
    split <;> rfl
  rw [e2] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

section
variable {V : (E × E) × Option Quad} {o0 o1 p0 p1 : Nat} {m0 m m' : MachineData}

/-- It holds where the frame's ranges and two registers are the same. -/
theorem ValOk.to (H : ValOk V o0 o1 m0 m) (hd : Same (FrB m0 voR) m.dmem m'.dmem) (h0 : ∀ v, FW m0 m o0 v → FW m0 m' p0 v) (h1 : ∀ v, FW m0 m o1 v → FW m0 m' p1 v) (r12 : reg m' .r12 = reg m .r12) (r13 : reg m' .r13 = reg m .r13) :
    ValOk V p0 p1 m0 m' := by
  have t : ∀ {o v : Nat}, inR voR o 8 = true → FW m0 m o v → FW m0 m' o v := fun h1 h2 ↦ fwSame hd h1 h2
  refine ⟨⟨t (by decide) H.v0.1, wordSame8 hd (by decide) H.v0.2.1, h0 _ H.v0.2.2⟩, ⟨t (by decide) H.v1.1, wordSame8 hd (by decide) H.v1.2.1, h1 _ H.v1.2.2⟩, fwSame hd (by decide) H.flag, fun q hq ↦ ?_⟩
  obtain ⟨q1, q2, q3, ⟨q4, q5, q6⟩, ⟨q7, q8, q9⟩, q10⟩ := H.quad q hq
  exact ⟨q1.congr hd (by decide) (by decide) (by decide), q2.congr hd (by decide) (by decide) (by decide), q3.congr hd (by decide) (by decide) (by decide), ⟨t (by decide) q4, t (by decide) q5, r13.trans q6⟩,
    ⟨t (by decide) q7, t (by decide) q8, r12.trans q9⟩, q10.congr hd (by decide) (by decide) (by decide)⟩

/-- The flag's byte. -/
theorem flag_byte [Kraken.Labels] {c : LCall} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {S : SState} {s : Sym} {v : Nat} (hv : v = 0 ∨ v = 1) (hm : Match (LEnv m c.dc rs ro ret) S m') (h : wroteAt 0 720 4 (flS s v) S.mem = true) : WordAt m'.dmem (lf c.m0 704) 1 v := by
  have hb := hm.bytesAt_write (r := 0) (o := 720) (n := 4) (b := c.l) (sz := 74480) rfl (by decide) (wroteAt_get h) 0 (by simp)
  have hf : ∀ y : BitVec 64, NativeRustcX64.Sym.byteOf (UnOp.trunc.apply .W32 (BinOp.merge.apply .W8 y (BitVec.ofNat 64 v))) 0 = UInt8.ofNat v := fun y ↦ by
    show UInt8.ofNat ((((y.replaceLow ((BitVec.ofNat 64 v).setWidth 8)).setWidth 32).setWidth 64).toNat / 2 ^ (8 * 0)) = UInt8.ofNat v
    apply UInt8.toNat_inj.mp
    have hk : ((y.replaceLow ((BitVec.ofNat 64 v).setWidth 8)).toNat) % 256 = v := by
      show ((BitVec.append (y.drop 8) ((BitVec.ofNat 64 v).setWidth 8)).setWidth 64).toNat % 256 = v
      have : (BitVec.append (y.drop 8) ((BitVec.ofNat 64 v).setWidth 8)).toNat % 256 = v := by
        show ((y.drop 8) ++ ((BitVec.ofNat 64 v).setWidth 8)).toNat % 256 = v
        rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (BitVec.isLt _)]
        rcases hv with rfl | rfl <;> simp
      rw [BitVec.toNat_setWidth]
      omega
    simp only [BitVec.toNat_setWidth, UInt8.toNat_ofNat']
    omega
  have hb : m'.dmem.get? (c.l + BitVec.ofNat 64 720) = some (UInt8.ofNat v) := by
    rw [BitVec.add_zero] at hb
    exact hb.trans (by rw [List.getElem_map, List.getElem_range]; exact congrArg some (hf _))
  rw [lf_eq]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hb]; rfl
  · show ((List.range 1).map fun i ↦ ((m'.dmem.get? (c.l + BitVec.ofNat 64 720 + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum = v
    rw [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, BitVec.add_zero, hb]
    rcases hv with rfl | rfl <;> rfl

end

section
variable [Host] {k S : Nat} {rt : Runtime} {a : LayerArgs} {i : Nat} {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {tw : TailStateW}
  {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw eb : BitVec 64} {st : MachineState}

/-- Two words of an element, by a vector register's lanes, and the third. -/
theorem split_words {c : LCall} {bl : List Region} {T : To} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {st' : MachineState} (W : Went k c lines bl sp pf pv σ (LEnv st.data c.dc rs ro ret) T st st')
    {lo hi : Nat} {r : RegMm} {s : Sym} {e : E} (h0 : (0, lo + 16, .vreg r 0) ∈ T.words) (h1 : (0, lo + 24, .vreg r 1) ∈ T.words) (h2 : (0, hi + 16, s) ∈ T.words)
    (e0 : lane64 (st.data.zmms.get512 r) 0 = (toF e).c0 ∧ lane64 (st.data.zmms.get512 r) 1 = (toF e).c1) (e2 : s.eval (LEnv st.data c.dc rs ro ret) = (toF e).c2) : SplitAt st'.data.dmem (lf c.m0 lo) (lf c.m0 hi) e :=
  ⟨fw_of (o := lo) (W.wordS (r := 0) h0 rfl e0.1), by rw [lf8]; exact fw_of (o := lo + 8) (W.wordS (r := 0) (o := lo + 8 + 16) (by rw [show lo + 8 + 16 = lo + 24 by omega]; exact h1) (v := .vreg r 1) rfl e0.2), fw_of (o := hi) (W.wordS (r := 0) h2 rfl e2)⟩

/-- **Where a task has less than four rows.** -/
theorem Evd.valsN (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hg : min (nextL tw.layout (tw.bound ++ [ch])).m 4 = 1 ∨ min (nextL tw.layout (tw.bound ++ [ch])).m 4 = 2)
    (hN : 24 * 2 ^ (taskPt a i tw ch).length ≤ 2 ^ 64) (H : Evd rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb 8 st.data) (hpc : st.pc = Host.addrOf (k + 7776)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtCall k (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ "free" 7933 st' ∧ FoldU a i m0 P h x ch tw padsW pw eb st'.data ∧ ValOk (passV a i x ch tw padsW) 96 104 m0 st'.data ∧
      reg st'.data .rdi = eb ∧ reg st'.data .r15 = addrOf "free") st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ foldK a i P ch tw pw eb, KeptB (a.call rt S m0) (foldBl a i P ch tw pw eb) b := foldK_kept fun _ h ↦ h
  refine H.pt.walkS hp he hpc 7933 (fx := [.got "free", .red]) (w := []) (r := []) (paRunN hg) rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil
    (fun _ h ↦ no h) trivial trivial trivial ⟨kn_fr (c := a.call rt S m0) (o := 1456) (v := BitVec.ofNat 64 (min (nextL tw.layout (tw.bound ++ [ch])).m 4)) (by rw [nat64 (by omega)]; exact H.keep.task), trivial⟩ trivial fun T hT s1 W p1 L1 ↦ ?_
  have e1008 : (fL 1008).eval (sE st.data (a.call rt S m0) [.got "free", .red] [] [] (Host.addrOf (k + 7933)).toBitVec) = BitVec.ofNat 64 (2 ^ (taskPt a i tw ch).length) := fl_eval (c := a.call rt S m0) H.keep.eq.1
  simp only [toPN, List.mem_cons, List.not_mem_nil, or_false] at hT
  have hpos := Nat.two_pow_pos (taskPt a i tw ch).length
  rcases hT with rfl | rfl
  · have hc : decide ((fL 1008).eval (sE st.data (a.call rt S m0) [.got "free", .red] [] [] (Host.addrOf (k + 7933)).toBitVec) = BitVec.ofNat 64 0) = true := W.conds (noE 1008, true) (by simp)
    rw [e1008, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  obtain ⟨S1, hm, hl⟩ := W.raw
  have E1 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) ((0, 16) :: paF) st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  have hV : passV a i x ch tw padsW = ((valP a i x ch tw padsW 0, valP a i x ch tw padsW 1), none) := by unfold passV; rw [ite_eq_left (by omega)]
  refine .done _ ⟨⟨p1, W.stop.1, W.stop.2⟩, H.keep.toFoldU.eff (foldK_allK E1) (by decide), ?_, (W.regs (.rdi, fL 1016) (by simp)).trans (fl_eval64 (c := a.call rt S m0) H.keep.eq.2), W.regs (.r15, .label "free") (by simp)⟩
  rw [hV]
  exact ⟨split_words (c := a.call rt S m0) W (lo := 192) (hi := 96) (r := .mm0) (s := fL 96) (by simp) (by simp) (by simp) (H.lows 0 (by decide)) (fl_eval64 (c := a.call rt S m0) (H.high0 (by decide))),
    split_words (c := a.call rt S m0) W (lo := 256) (hi := 104) (r := .mm1) (s := .reg .rcx) (by simp) (by simp) (by simp) (H.lows 1 (by decide)) (H.highs 1 (by decide) (by decide)),
    flag_byte (c := a.call rt S m0) (.inl rfl) hm hl, fun q hq ↦ by cases hq⟩

/-- **Where a task has four rows**: two products by the next coordinate. -/
theorem Evd.valsQ (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hg : min (nextL tw.layout (tw.bound ++ [ch])).m 4 = 4) (hi : i + 2 < a.claim.point.length)
    (hN : 24 * 2 ^ (taskPt a i tw ch).length ≤ 2 ^ 64) (H : Evd rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb 8 st.data) (hpc : st.pc = Host.addrOf (k + 7776)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtCall k (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ "free" 7933 st' ∧ FoldU a i m0 P h x ch tw padsW pw eb st'.data ∧ ValOk (passV a i x ch tw padsW) 96 104 m0 st'.data ∧
      reg st'.data .rdi = eb ∧ reg st'.data .r15 = addrOf "free") st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ foldK a i P ch tw pw eb, KeptB (a.call rt S m0) (foldBl a i P ch tw pw eb) b := foldK_kept fun _ h ↦ h
  obtain ⟨⟨r0, r1, r2⟩, hr⟩ := H.pt.run.pointAt he H.pt.rsp H.pt.df (i := i + 2) hi
  have hpl := he.point_lt
  have hpl : 24 * a.claim.point.length ≤ 2 ^ 64 := hpl
  set env := sE st.data (a.call rt S m0) [.got "free", .red] [] [(a.pb.1 + BitVec.ofNat 64 (24 * (i + 2)), 24)] (Host.addrOf (k + 7933)).toBitVec with henv
  refine H.pt.walkS hp he hpc 7933 (fx := [.got "free", .red]) (w := []) (r := [(a.pb.1 + BitVec.ofNat 64 (24 * (i + 2)), 24)]) paRunQ (by decide) ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ no h) (fun b h ↦ List.mem_singleton.mp h ▸ hr) .nil
    (fun _ h ↦ no h) trivial ⟨?_, trivial⟩ trivial ⟨kn_fr (c := a.call rt S m0) (o := 1456) (v := 4#64) (by have := H.keep.task; rw [hg] at this; exact this), trivial⟩ trivial fun T hT s1 W p1 L1 ↦ ?_
  · refine Eq.trans ?_ (BitVec.add_zero _).symm
    exact fl_eval64 (c := a.call rt S m0) (H.keep.point (by omega))
  have e1008 : (fL 1008).eval env = BitVec.ofNat 64 (2 ^ (taskPt a i tw ch).length) := fl_eval (c := a.call rt S m0) H.keep.eq.1
  have e152 : (fL 152).eval env = BitVec.ofNat 64 a.claim.point.length := fl_eval (c := a.call rt S m0) H.keep.held.words1.nPoint
  have e384 : (fL 384).eval env = BitVec.ofNat 64 (i + 2) := fl_eval (c := a.call rt S m0) H.keep.next
  have hpos := Nat.two_pow_pos (taskPt a i tw ch).length
  have hT0 := hT
  simp only [toPQ, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · have hc : (decide ((fL 152).eval env < (fL 384).eval env) || decide ((fL 152).eval env = (fL 384).eval env)) = true := W.conds (prC, true) (by simp)
    rw [e152, e384, decNatLt (by omega) (by omega), decNat (by omega) (by omega), Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    omega
  · have hc : decide ((fL 1008).eval env = BitVec.ofNat 64 0) = true := W.conds (noE 1008, true) (by simp)
    rw [e1008, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  obtain ⟨S1, hm, hl⟩ := W.raw
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨hf, h0⟩, h1⟩ := hl
  have E1 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) ((0, 16) :: (paF ++ [(400, 416), (1232, 1240), (688, 696), (464, 472), (248, 256), (656, 672), (912, 928), (800, 816), (880, 896), (624, 640), (944, 960)])) st.data.dmem s1.data.dmem :=
    walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  set v := valP a i x ch tw padsW with hvd
  set r := a.claim.point.getD (i + 2) 0 with hrd
  have hV : passV a i x ch tw padsW = ((interp (v 0) (v 2) r, interp (v 1) (v 3) r), some ⟨v 0, v 4, v 1, v 5, v 6, v 7⟩) := by unfold passV; rw [ite_eq_right (by omega)]
  have f96 : (fL 96).eval env = (toF (v 0)).c2 := fl_eval64 (c := a.call rt S m0) (H.high0 (by decide))
  set el : Nat → F192 := fun n ↦ toF (if n < 8 then v n else r) with hel
  have hat : AtOk env el paL := by
    intro q hq
    simp only [paL, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨p, hp', rfl | rfl | rfl⟩ | ⟨t, ht, rfl⟩
    · rw [xorN_one, show 3 * p = 3 * p + 0 from rfl, limbN_at _ _ _ (by decide), hel]; dsimp only; rw [ite_eq_left hp']; exact (H.lows p hp').1
    · rw [xorN_one, limbN_at _ _ _ (by decide), hel]; dsimp only; rw [ite_eq_left hp']; exact (H.lows p hp').2
    · rw [xorN_one, limbN_at _ _ _ (by decide), hel]; dsimp only; rw [ite_eq_left hp']
      by_cases hp0 : p = 0
      · subst hp0; exact f96
      · rw [ite_eq_right hp0]; exact H.highs p hp' (by omega)
    · rw [xorN_one, show 24 + t = 3 * 8 + t from rfl, limbN_at _ _ _ ht, hel]; dsimp only; rw [ite_eq_right (by decide)]
      interval_cases t
      · refine eval_load64 (r := 3) (off := 0) ?_
        exact (BitVec.add_zero (a.pb.1 + BitVec.ofNat 64 (24 * (i + 2)))).symm ▸ wordAt_of_kw r0
      · exact eval_load64 (r := 3) (off := 8) (wordAt_of_kw r1)
      · exact eval_load64 (r := 3) (off := 16) (wordAt_of_kw r2)
  have hz : (⟨0, 0, 0⟩ : F192).toE = 0 := toE_zero
  refine .done _ ⟨⟨p1, W.stop.1, W.stop.2⟩, H.keep.toFoldU.eff (foldK_allK E1) (by decide), ?_, (W.regs (.rdi, fL 1016) (by simp)).trans (fl_eval64 (c := a.call rt S m0) H.keep.eq.2), W.regs (.r15, .label "free") (by simp)⟩
  rw [hV]
  have w : ∀ {o : Nat} {s : Sym} {y : BitVec 64}, (0, o + 16, s) ∈ (toPQ.getD 2 {stop := .at 0}).words → s.eval env = y → FW m0 s1.data o y.toNat := fun h1 h2 ↦ fw_of (c := a.call rt S m0) (W.wordS (r := 0) h1 rfl h2)
  refine ⟨splIs_got (c := a.call rt S m0) h0 (by decide) (by decide) hat hm ?_, splIs_got (c := a.call rt S m0) h1 (by decide) (by decide) hat hm ?_, flag_byte (c := a.call rt S m0) (.inr rfl) hm hf, fun q hq ↦ ?_⟩
  · simp only [valE, It.val, sumE, List.foldr_cons, List.foldr_nil, toE_add, toE_mul, hz, add_zero, hel, toE_toF, interp]
    norm_num
  · simp only [valE, It.val, sumE, List.foldr_cons, List.foldr_nil, toE_add, toE_mul, hz, add_zero, hel, toE_toF, interp]
    norm_num
  · cases hq
    exact ⟨split_words (c := a.call rt S m0) W (lo := 608) (hi := 1216) (r := .mm0) (s := fL 96) (by simp) (by simp) (by simp) (H.lows 0 (by decide)) f96,
      split_words (c := a.call rt S m0) W (lo := 640) (hi := 672) (r := .mm2) (s := .reg .r9) (by simp) (by simp) (by simp) (H.lows 4 (by decide)) (H.highs 4 (by decide) (by decide)),
      split_words (c := a.call rt S m0) W (lo := 928) (hi := 448) (r := .mm1) (s := .reg .rcx) (by simp) (by simp) (by simp) (H.lows 1 (by decide)) (H.highs 1 (by decide) (by decide)),
      ⟨w (s := .vreg .mm3 0) (by simp [toPQ]) (H.lows 5 (by decide)).1, w (s := .vreg .mm3 1) (by simp [toPQ]) (H.lows 5 (by decide)).2, (W.regs (.r13, .reg .r10) (by simp)).trans (H.highs 5 (by decide) (by decide))⟩,
      ⟨w (s := .vreg .mm5 0) (by simp [toPQ]) (H.lows 6 (by decide)).1, w (s := .vreg .mm5 1) (by simp [toPQ]) (H.lows 6 (by decide)).2, (W.regs (.r12, .reg .r11) (by simp)).trans (H.highs 6 (by decide) (by decide))⟩,
      split_words (c := a.call rt S m0) W (lo := 864) (hi := 232) (r := .mm7) (s := .reg .rbx) (by simp) (by simp) (by simp) (H.lows 7 (by decide)) (H.highs 7 (by decide) (by decide))⟩

end

end

#guard_axioms Evd.valsN
#guard_axioms Evd.valsQ

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
