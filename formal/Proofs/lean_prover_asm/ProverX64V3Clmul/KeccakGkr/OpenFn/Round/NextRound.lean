module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextSums
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Reduce
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.RowsModel
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.LastRow
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.FirstSite
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Run12
import ProverAsm.Heavy

/-!
# A round over the step (x86-64)

- `es_of`, `RowsDone.next`: the new rows in memory are the next state's;
- `NextEnd.reduce`: the sums are reduced to the next message's values, and the code goes to the next round or, with one row left, to the end of the rounds (directives `1664` to `1224` or `1840`);
- `DrawnCut.next`: a round from its challenge on (directive `1273`);
- `RoundCut.rounds`: all rounds over the step, to the state `StepsCut`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions addScalarStack DuplexSpec)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (ranOk_get decNat nat64 align_eval)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.FieldE
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The label of the reduction's table. -/
abbrev spLbl : Label := ".LCPI227_0"

/-! ## The walk's ends -/

/-- More than one row is left. -/
abbrev mrC : SBool := .and (.not (.cmp .ult .W64 (.load 0 24 8) (.lit 3))) (.not (.cmp .eq .W64 (.load 0 24 8) (.lit 3)))
abbrev t60 (h : Sym) : Sym := .un .trunc .W32 (s60 h)
def m0L : List Sym := [fA (.reg .r10) (.reg .r15) [s60 (.reg .r15), s60 (.reg .r11)] 0, fA (.reg .r9) (.reg .r11) [s60 (.reg .r15), s60 (.reg .r11)] 1]
def m1L : List Sym := [fB (.reg .r12) (.reg .r14) [s60 (.reg .r14), s60 (.reg .rbx)] 0, fB (.reg .r13) (.reg .rbx) [s60 (.reg .r14), s60 (.reg .rbx)] 1]
def m2L : List Sym := [fB (.reg .rdi) (.reg .rbp) [t60 (.reg .rbp), .lit 0] 0, fB (.reg .rsi) (.reg .r8) [t60 (.reg .r8), .lit 0] 0]
def toR (i : Nat) (b : Bool) (l : List (Reg64 × Sym) := []) : To where
  stop := .at i
  conds := [(mrC, b)]
  regs := [(.rbx, .load 0 376 8), (.rcx, .ptr 0 296), (.rbp, .ptr 0 640), (.r13, .load 0 784 8), (.r14, .ptr 0 320)] ++ l
  more := fun S ↦ decide (S.vreg .mm0 = some m0L) && decide (S.vreg .mm1 = some m1L) && decide (S.vreg .mm2 = some m2L) && decide (S.vreg .mm3 = some [.lit 0, .lit 0])
/-- No row is left. -/
abbrev orC : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.load 0 784 8) (.load 0 784 8)) (.lit 0))

end

public section

theorem rdRun : ∃ lv, run code jumpTargets [1224, 1840, 3119] 1664 (withB [frAl, alignFactAt 1 0 16] (withV [] (vS [16] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .lit gSpillLo⟩, ⟨1, 8, 8, .lit gSpillHi⟩] [] [(.label spLbl, 1, 0)]))) = some lv ∧
    lv.all (fun lf ↦ deadLf [(orC, false)] lf || [toR 1224 true, toR 1840 false [(.rdi, .load 0 32 8)]].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

theorem sp_mem : (spLbl, spillBytes) ∈ proveImageAll.tables ∧ (spLbl, 16) ∈ proveImageAll.aligns := by decide +kernel

/-- **Elements in memory**, from the claims' contract's form. -/
theorem es_of {d : DataMem} {a : BitVec 64} {xs : List E} {f : ℕ → F192} (hn : NoWrap a (24 * xs.length)) (h : F192sAt d a xs.length f) (hf : ∀ j < xs.length, f j = lE (xs.getD j 0)) : EsAt d a xs := by
  refine ⟨hn, fun i hi ↦ ?_⟩
  have hl : (xs.flatMap E.toBytes).length = 24 * xs.length := ProverAsm.Bus.X64.LayoutTables.esBytes_length xs
  have hk : i / 24 < xs.length := by omega
  have ht : i % 24 < 24 := Nat.mod_lt _ (by decide)
  have e : i = 24 * (i / 24) + i % 24 := by omega
  have h1 := h (i / 24) hk (i % 24) ht
  rw [← e] at h1
  rw [h1]
  have h2 : (xs.flatMap E.toBytes)[i] = (xs[i / 24]'hk).toBytes[i % 24]'(by rw [ProverAsm.Bus.X64.ProductsInto.E.toBytes_length]; exact ht) := by
    have := ProverAsm.Bus.X64.BalanceCallees.FoldHalves.flatMap_toBytes_getElem xs hk ht
    simp only [← e] at this
    exact this
  rw [h2, hf _ hk, show xs.getD (i / 24) 0 = xs[i / 24]'hk by simp [List.getD, List.getElem?_eq_getElem hk]]
  generalize xs[i / 24]'hk = y
  refine congrArg some ?_
  have h3 : ∀ q < 3, ∀ o < 8, y.toBytes[8 * q + o]? = some (f192Byte (lE y) (8 * q + o)) := fun q hq o ho ↦ by
    rw [f192Byte_limb _ hq ho, ProverAsm.Bus.X64.ProductsInto.E.toBytes_getElem? y hq ho]
    interval_cases q <;> rfl
  have h4 := h3 (i % 24 / 8) (by omega) (i % 24 % 8) (by omega)
  rw [show 8 * (i % 24 / 8) + i % 24 % 8 = i % 24 by omega, List.getElem?_eq_getElem (by rw [ProverAsm.Bus.X64.ProductsInto.E.toBytes_length]; exact ht)] at h4
  exact (Option.some.inj h4).symm

section
variable [Host] {k k1 S r : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {P : StepPtrs} {x : StepState} {ch : E} {rwN sl : BitVec 64} {pe ef : Nat} {vt2 : Label}

omit [Host] in
/-- Element `k` of the new row `t`. -/
theorem next_elem {m : Nat} (hs : Shaped (2 ^ (m + 1)) x.st) {t : Nat} (ht : t < 2 ^ m) (j : Fin 4) : (nextSrc c P x ch (2 ^ (m + 1)) (2 ^ m)).row t j = lE (((nextStep x ch).rows (2 ^ m)).getD (4 * t + j.val) 0) := by
  rw [next_at hs ht j.isLt]
  have h := interp_toE (oldRow x (2 ^ (m + 1)) (2 * t) j) (oldRow x (2 ^ (m + 1)) (2 * t + 1) j) (lE ch)
  exact congrArg lE h

omit [Host] in
/-- **The new rows in memory are the next state's.** -/
theorem RowsDone.next {m T : Nat} {d : DataMem} (hs : Shaped (2 ^ (m + 1)) x.st) (D : RowsDone (nextE c rwN sl) (nextSrc c P x ch (2 ^ (m + 1)) (2 ^ m)) T (2 ^ m) d) (hn : NoWrap rwN (96 * 2 ^ m)) :
    EsAt d rwN ((nextStep x ch).rows (2 ^ m)) := by
  have hl : ((nextStep x ch).rows (2 ^ m)).length = 4 * 2 ^ m := by simp [StepState.rows, List.length_flatMap, Nat.mul_comm]
  unfold NoWrap at hn
  refine es_of (f := fun j ↦ (nextSrc c P x ch (2 ^ (m + 1)) (2 ^ m)).row (j / 4) ⟨j % 4, Nat.mod_lt _ (by decide)⟩) (by rw [hl]; unfold NoWrap; omega) (fun j hj i hi ↦ ?_) fun j hj ↦ ?_
  · rw [hl] at hj
    have hlt : 24 * j + i < 96 * 2 ^ m := by omega
    have e : (rwN + BitVec.ofNat 64 (24 * j + i) - rwN).toNat = 24 * j + i := by rw [BitVec.add_comm, BitVec.add_sub_cancel, nat64 (by omega)]
    have h := D.rows (rwN + BitVec.ofNat 64 (24 * j + i)) (show (_ - rwN).toNat < _ by rw [e]; exact hlt)
    refine h.trans (congrArg some ?_)
    unfold rowsVal
    rw [show (nextE c rwN sl).rowsP = rwN from rfl, e]
    unfold rowByte
    have e1 : (24 * j + i) / 96 = j / 4 := by omega
    have e2 : (24 * j + i) % 96 / 24 % 4 = j % 4 := by omega
    have e3 : (24 * j + i) % 96 % 24 = i := by omega
    simp only [e1, e2, e3]
  · rw [hl] at hj
    have := next_elem (c := c) (P := P) (ch := ch) hs (t := j / 4) (by omega) ⟨j % 4, Nat.mod_lt _ (by decide)⟩
    refine this.trans ?_
    simp only [Nat.div_add_mod]

/-- **The sums are reduced**, and the next round begins; or the last round is done. -/
theorem NextEnd.reduce (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * c.X.T < 2 ^ 63) (H : NextEnd c r lines P x ch sp pf pv σ rwN sl pe ef st.data) (hpc : st.pc = Host.addrOf (k + 1539)) (h0 : Reaches s st) :
    Eventually (step1 Host.exe) (fun st' ↦ Reaches s st' ∧ ∃ σ', (st'.pc = Host.addrOf (k + 1224) ∧ RoundCut c (r + 1) lines (P.next rwN) (nextStep x ch) sp pf pv σ' st'.data) ∨
      (st'.pc = Host.addrOf (k + 1840) ∧ LastRow c lines (P.next rwN) (nextStep x ch) sp pf pv σ' st'.data)) st := by
  have hlt := H.lt
  obtain ⟨m, hm⟩ : ∃ m, c.nv = r + 1 + m := ⟨c.nv - (r + 1), by omega⟩
  have em : c.nv - (r + 1) = m := by omega
  have em1 : c.nv - r = m + 1 := by omega
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hs : Shaped (2 ^ (m + 1)) x.st := by
    have := H.shape
    rwa [em1] at this
  refine H.sums L hp he hT hpc h0 fun s1 σ1 A1 ac Y1 r1 ↦ ?_
  have D := H.done
  rw [em, em1] at D
  rw [em] at A1 Y1
  have R1 := A1.run
  have mR : (rwN, 96 * 2 ^ m) ∈ (P.next rwN).blocks c (2 ^ m) := by simp [StepPtrs.blocks, StepPtrs.next]
  have hnw : NoWrap rwN (96 * 2 ^ m) := (R1.block_reg he mR).2.2.1
  have hsm : 96 * 2 ^ m < 2 ^ 64 := blk_small he R1 mR
  have f8 := Y1.fw (o := 8) (by decide) H.rows.1
  have f768 := Y1.fw (o := 768) (by decide) H.rows.2.2
  have f16 := Y1.fw (o := 16) (by decide) H.rows.2.1
  have f360 := Y1.fw (o := 360) (by decide) H.words.wordsA.ps
  rw [FW, of_eq] at f8 f768 f360 f16
  rw [em1] at f8
  rw [em] at f768
  obtain ⟨tb, tn⟩ := R1.table he sp_mem.1
  have tw : WordAt s1.data.dmem (addrOf spLbl + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 gSpillLo).toNat ∧ WordAt s1.data.dmem (addrOf spLbl + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 gSpillHi).toNat := by
    constructor
    · refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
      rw [Prove.add_add_ofNat]
      exact (tb (0 + i) (show 0 + i < 16 by omega)).trans (by interval_cases i <;> rfl)
    · refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
      rw [Prove.add_add_ofNat]
      exact (tb (8 + i) (show 8 + i < 16 by omega)).trans (by interval_cases i <;> rfl)
  have hb1 : (VEnv s1.data c.dc [(addrOf spLbl, 16)] [1] fun _ ↦ 0).base 1 = addrOf spLbl := Env.base_eq (n := 16) rfl
  set env := VEnv s1.data c.dc [(addrOf spLbl, 16)] [1] (fun _ ↦ 0) with henv
  have cE : mrC.eval env = decide (1 ≤ m) := by
    show (!CmpOp.apply .ult .W64 ((Sym.load 0 24 8).eval env) (BitVec.ofNat 64 3) && !CmpOp.apply .eq .W64 ((Sym.load 0 24 8).eval env) (BitVec.ofNat 64 3)) = _
    rw [ev_loadV f8, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide), ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rfl
    · have h2 : 2 ≤ 2 ^ m := by calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h
      rw [decide_eq_false (show ¬2 ^ (m + 1) < 3 by omega), decide_eq_false (show ¬2 ^ (m + 1) = 3 by omega), decide_eq_true (show 1 ≤ m from h)]
      rfl
  have hrl : (x.rs ++ [ch]).length = r + 1 := ProverAsm.Model.KeccakGkr.Stage.openSteps_length H.drive
  have hz : c.inputsT.toList.length = 4096 := by
    rw [Array.length_toList]
    exact (ProverAsm.Model.KeccakGkr.size_slotWeights ..).trans (by rw [show c.shape.slotLog = 6 from ProverAsm.Model.KeccakGkr.slotLog_shapeOf c.P]; norm_num)
  have rowsN : EsAt s1.data.dmem rwN ((nextStep x ch).rows (2 ^ m)) := Y1.blk mR (by show 24 * ((nextStep x ch).rows (2 ^ m)).length ≤ 96 * 2 ^ m; simp [StepState.rows, List.length_flatMap]; omega) (D.next hs hnw)
  -- What both ends have.
  have fin : ∀ {i : Nat} {b : Bool} {l : List (Reg64 × Sym)} {s2 : MachineState}, Went k c lines ((P.next rwN).blocks c (2 ^ m)) sp pf pv σ1 env (toR i b l) s1 s2 → RoundWords c (P.next rwN) (nextStep x ch).gamma (r + 1) s2.data ∧ FW c s2.data 16 rwN.toNat ∧
      EsAt s2.data.dmem P.inP c.inputsT.toList ∧ EsAt s2.data.dmem P.ptP (x.rs ++ [ch]) ∧ EsAt s2.data.dmem rwN ((nextStep x ch).rows (2 ^ m)) := fun {i b l s2} W ↦ by
    have Y2 : Stay c ((P.next rwN).blocks c (2 ^ m)) [(0, 16)] s1.data.dmem s2.data.dmem := stay_of he R1 W.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
    have Y := Y1.trans (Y2.mono (fun _ h ↦ h) (by decide))
    have W2 := H.words.keep Y (by decide)
    refine ⟨⟨W2.wordsA, W2.wordsB, W2.wordsC, W2.wordsD, W2.lim, W2.pos, W2.point, W2.sumsV, W2.packV, W2.inSumsV⟩, Y.fw (by decide) H.rows.2.1, Y.blk (b := (P.inP, 98304)) (by simp [StepPtrs.blocks, StepPtrs.next]) (by rw [hz]) H.inputs,
      Y.blk (b := (P.ptP, 24 * c.nv)) (by simp [StepPtrs.blocks, StepPtrs.next]) (by rw [hrl]; show 24 * (r + 1) ≤ 24 * c.nv; omega) H.pointAt, Y2.blk mR (by show 24 * ((nextStep x ch).rows (2 ^ m)).length ≤ 96 * 2 ^ m; simp [StepState.rows, List.length_flatMap]; omega) rowsN⟩
  refine A1.goW hp he [(addrOf spLbl, 16)] (fun _ ↦ 0) (ro := [1]) (dead := [(orC, false)]) rdRun ⟨rfl, trivial⟩ rfl ⟨R1.table_reg he sp_mem.1 (by decide), trivial⟩ (ap_one _ _) trivial ⟨by show WordAt _ (env.base 1 + BitVec.ofNat 64 0) 8 _; rw [hb1]; exact tw.1, by show WordAt _ (env.base 1 + BitVec.ofNat 64 8) 8 _; rw [hb1]; exact tw.2, trivial⟩
    ⟨by show addrOf spLbl = env.base 1 + BitVec.ofInt 64 0; rw [hb1]; exact (BitVec.add_zero _).symm, trivial⟩ trivial ⟨frAl_ok he, align_eval (b := addrOf spLbl) (sz := 16) (k := 4) rfl rfl (by decide) (by rw [show addrOf spLbl + BitVec.ofNat 64 0 = addrOf spLbl from BitVec.add_zero _]; exact he.link.align _ sp_mem.2), trivial⟩
    ⟨?_, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s2 A2 W ↦ .done _ ⟨r1.trans W.reach, σ1, .inl ⟨A2.pc, ?_⟩⟩, fun s2 A2 W ↦ .done _ ⟨r1.trans W.reach, σ1, .inr ⟨A2.pc, ?_⟩⟩, trivial⟩
  · show (!decide ((Sym.load 0 784 8).eval env &&& (Sym.load 0 784 8).eval env = BitVec.ofNat 64 0)) ≠ false
    rw [ev_loadV f768, BitVec.and_self, decNat (by omega) (by decide), decide_eq_false (by omega)]
    decide
  · -- The next round.
    have h1 : 1 ≤ m := of_decide_eq_true (cE.symm.trans (W.conds (mrC, true) (by simp [toR])))
    obtain ⟨w1, w2, w3, w4, w5⟩ := fin W
    have hsum : sumsE (accN st.data.dmem (nextE c rwN sl) c.X.T) = (zeroOf (nextStep x ch).st, infOf (nextStep x ch).st) := by
      rw [accN_sums, D.sums]
      exact fold_sums hs h1 fun t _ ↦ by
        unfold nextSrc C1.srcOf
        rw [pairsSrc_rowE]
        rfl
    set a := accN st.data.dmem (nextE c rwN sl) c.X.T with ha
    obtain ⟨z0, z1, z2⟩ := uE_limbs a.1
    obtain ⟨i0, i1, i2⟩ := uE_limbs a.2
    rw [show uE a.1 = zeroOf (nextStep x ch).st from congrArg Prod.fst hsum] at z0 z1 z2
    rw [show uE a.2 = infOf (nextStep x ch).st from congrArg Prod.snd hsum] at i0 i1 i2
    obtain ⟨Sx, hM, hmore⟩ := W.raw
    simp only [toR, Bool.and_eq_true, decide_eq_true_eq] at hmore
    obtain ⟨⟨⟨v0, v1⟩, v2⟩, v3⟩ := hmore
    have L0 := lanes_of_ok (hM.vregs _ _ v0)
    have L1 := lanes_of_ok (hM.vregs _ _ v1)
    have L2 := lanes_of_ok (hM.vregs _ _ v2)
    have L3 := lanes_of_ok (hM.vregs _ _ v3)
    have rg : ∀ {q : Reg64} {i : Nat}, i < 12 → rg9.getD i .rax = q → (Sym.reg q).eval env = sumW a i := fun h e ↦ by rw [← e]; exact ac _ h
    have f360' : reg s2.data .rbx = c.ps := (W.regs (.rbx, .load 0 376 8) (by simp [toR])).trans ((ev_loadV f360).trans (by simp))
    exact
      { lt := by omega
        body := by rw [em]; exact A2.body
        rbx := f360'
        rcx := (W.regs (.rcx, .ptr 0 296) (by simp [toR])).trans ((ev_ptrV 296).trans (of_eq c 280).symm)
        rbp := (W.regs (.rbp, .ptr 0 640) (by simp [toR])).trans ((ev_ptrV 640).trans (of_eq c 624).symm)
        r13 := by rw [em]; exact (W.regs (.r13, .load 0 784 8) (by simp [toR])).trans (ev_loadV f768)
        r14 := (W.regs (.r14, .ptr 0 320) (by simp [toR])).trans ((ev_ptrV 320).trans (of_eq c 304).symm)
        wordsA := w1.wordsA
        wordsB := w1.wordsB
        wordsC := w1.wordsC
        wordsD := w1.wordsD
        rows := w2
        lim := w1.lim
        pos := w1.pos
        point := w1.point
        sumsV := w1.sumsV
        packV := w1.packV
        inSumsV := w1.inSumsV
        x0 := ⟨(L0 0 (by decide)).trans ((fA_eval (by decide) (s60_eval _)).trans ((congrArg₂ ProverAsm.Field.reduceHalves (rg (i := 6) (by decide) rfl) (rg (i := 7) (by decide) rfl)).trans i0.symm)),
          (L0 1 (by decide)).trans ((fA_eval (by decide) (s60_eval _)).trans ((congrArg₂ ProverAsm.Field.reduceHalves (rg (i := 8) (by decide) rfl) (rg (i := 9) (by decide) rfl)).trans i1.symm))⟩
        x1 := ⟨(L1 0 (by decide)).trans ((fB_eval (by decide) (s60_eval _)).trans ((congrArg₂ ProverAsm.Field.reduceHalves (rg (i := 0) (by decide) rfl) (rg (i := 1) (by decide) rfl)).trans z0.symm)),
          (L1 1 (by decide)).trans ((fB_eval (by decide) (s60_eval _)).trans ((congrArg₂ ProverAsm.Field.reduceHalves (rg (i := 2) (by decide) rfl) (rg (i := 3) (by decide) rfl)).trans z1.symm))⟩
        x2 := ⟨(L2 0 (by decide)).trans ((fB_eval (by decide) (t60_eval _)).trans ((congrArg₂ ProverAsm.Field.reduceHalves (rg (i := 10) (by decide) rfl) (rg (i := 11) (by decide) rfl)).trans i2.symm)),
          (L2 1 (by decide)).trans ((fB_eval (by decide) (t60_eval _)).trans ((congrArg₂ ProverAsm.Field.reduceHalves (rg (i := 4) (by decide) rfl) (rg (i := 5) (by decide) rfl)).trans z2.symm))⟩
        x3 := ⟨L3 0 (by decide), L3 1 (by decide)⟩
        inputs := w3
        pointAt := w4
        rowsAt := by rw [em]; exact w5
        drive := H.drive }
  · -- One row is left.
    have h1 : ¬1 ≤ m := of_decide_eq_false (cE.symm.trans (W.conds (mrC, false) (by simp [toR])))
    obtain rfl : m = 0 := by omega
    have er : r + 1 = c.nv := by omega
    obtain ⟨w1, w2, w3, w4, w5⟩ := fin W
    exact
      { body := A2.body
        words := er ▸ w1
        rdi := (W.regs (.rdi, .load 0 32 8) (by simp [toR])).trans ((ev_loadV f16).trans (show BitVec.ofNat 64 rwN.toNat = rwN by simp))
        inputs := w3
        pointAt := w4
        rowsAt := w5
        drive := er ▸ H.drive }

/-- **What the rounds over the step need** besides the entry: the code of `open` and of its two claim closures, the C library and the transcript's functions with their stacks, the pool's `drain` and its stack, the linked file, and that `128` bytes for each
thread are less than half of the address space. -/
structure StepsCtx (k k1 k2 S Sj Sa : Nat) (c : OCall) : Prop where
  code : Placed openCode k
  fold : Placed ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1.code k1
  first : Placed ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12.code k2
  lib : Lib c S
  site : SiteLib c Sj
  foldRoom : c.rt.budget + C1.fsz ≤ Sj
  firstRoom : c.rt.budget + C12.fsz ≤ Sj
  file : RowsFile c nextK.vt firstK.vt
  threads : 128 * c.X.T < 2 ^ 63
  add : AddScalarAt c.rt Sa
  addRoom : Fits c (addScalarStack Sa)
  duplex : DuplexSpec

variable {k2 Sj Sa : Nat}

/-- **A round, from its challenge on**: the next round's start, or one row left; or a refused allocation. -/
theorem DrawnCut.next (C : StepsCtx k k1 k2 S Sj Sa c) (he : OEntry c) (H : DrawnCut c r lines P x ch sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 1273)) (h0 : Reaches s st) :
    Eventually (step1 Host.exe) (OutL k s fun st' ↦ Reaches s st' ∧ ∃ lines' σ' p, (st'.pc = Host.addrOf (k + 1224) ∧ RoundCut c (r + 1) lines' (P.next p) (nextStep x ch) sp pf pv σ' st'.data) ∨
      (st'.pc = Host.addrOf (k + 1840) ∧ LastRow c lines' (P.next p) (nextStep x ch) sp pf pv σ' st'.data)) st := by
  refine H.toHead C.lib C.code he C.threads hpc h0 fun s1 σ1 rwN sl pe ef H1 p1 r1 ↦ ?_
  refine (eventually_reaches (H1.dispatch C.code C.fold he C.file C.site C.foldRoom p1)).bind fun s2 ⟨⟨p2, lines2, σ2, H2⟩, r2⟩ ↦ ?_
  exact (H2.reduce C.lib C.code he C.threads p2 (r1.trans r2)).mono fun s3 ⟨r3, σ3, h3⟩ ↦ .inl ⟨r3, lines2, σ3, rwN, h3⟩

/-- **All rounds over the step**, from the start of round `r`: to the end of the rounds, or to a refused allocation. -/
theorem RoundCut.rounds (C : StepsCtx k k1 k2 S Sj Sa c) (he : OEntry c) (f : Nat) : ∀ {r : Nat} {lines : Nat → BitVec 64 × Nat} {P : StepPtrs} {x : StepState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}, c.nv = r + f →
    RoundCut c r lines P x sp pf pv σ st.data → st.pc = Host.addrOf (k + 1224) → Reaches s st →
    Eventually (step1 Host.exe) (OutL k s fun st' ↦ Reaches s st' ∧ st'.pc = Host.addrOf (k + 1883) ∧ ∃ lines' x' sp' pf' pv' σ', StepsCut c lines' P.inP P.ptP x' sp' pf' pv' σ' st'.data) st := by
  induction f with
  | zero => intro r lines P x sp pf pv σ st hf H; exact absurd H.lt (by omega)
  | succ f ih =>
    intro r lines P x sp pf pv σ st hf H hpc h0
    refine H.draw C.code he C.add C.addRoom C.duplex hpc h0 fun s1 σ1 pv1 ch sp1 pf1 H1 p1 r1 ↦ ?_
    refine (H1.next C he p1 r1).bind fun s2 h2 ↦ ?_
    rcases h2 with ⟨r2, lines2, σ2, p, ⟨p2, H2⟩ | ⟨p2, H2⟩⟩ | h2
    · exact ih (r := r + 1) (P := P.next p) (by omega) H2 p2 r2
    · exact H2.finish C.lib C.code he p2 r2 fun s3 σ3 H3 p3 r3 ↦ .done _ (.inl ⟨r3, p3, _, _, _, _, _, _, H3⟩)
    · exact .done _ (.inr h2)

end

end

#guard_axioms RoundCut.rounds

end ProverX64V3Clmul.KeccakGkr.OpenFn
