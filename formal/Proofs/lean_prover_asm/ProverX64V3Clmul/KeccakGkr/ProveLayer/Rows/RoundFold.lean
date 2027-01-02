module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundSend
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.FoldLoop
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundWalks

/-!
# The position rounds of `prove_layer`: the fold and the next round (x86-64)

- `ask`: from 9059 to 9082: the challenge is kept, a block for the folded tables asked for;
- `fold`: to 9302: the tables folded; a refused allocation is the other end;
- `next_round`: the old block is freed, and the run is at the next round's head or after the last round.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (inRange_of_lt eq_add_of_inRange)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Row (layerCode)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry zeroEntry localPad localFold)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code)
open Fold (c9096 c9302 HE HF HypF fold_loop foldE keptF)
open LeanVM.Parameters LeanVM.Protocol.Compile

open ProverAsm.Bus.X64.Sort (ev_add ev_eq)

set_option Elab.async false

@[expose] public section

/-- The model's state after the challenge `b` is kept. -/
def chalV (v : RV) (b : E) : RV := { v with cs := v.cs ++ [b] }

/-- The pairs, the challenge, the new block's size. -/
def QAsk (half : Nat) (b : E) (g : Nat → BitVec 64) : Prop := g 57 = BitVec.ofNat 64 half ∧ inG g 9 = toF b ∧ g 59 = BitVec.ofNat 64 (96 * half)

/-- The run's record with the new block. -/
def Rx.more (x : Rx) (b : Region) : Rx := { x with bl := b :: x.bl }

/-- **The answer of `malloc`**: refused, or a new block. -/
def Asked [Host] (s0 : MachineState) (c : LCall) (x : Rx) (half : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  (g 60 = 0 ∧ NullFrom s0 "malloc" st ∧ Host.refuses) ∨ (g 60 ≠ 0 ∧ Rx.Run (Rx.more x (g 60, 96 * half)) c st.data)

/-- The model's state at the next round. -/
def foldV (v : RV) (b : E) : RV := { v with n := v.n + 1, t := localFold v.t b }

/-- The next round's ghosts, before the code renames them. -/
def ren (g : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j = 54 then g 60 else if j = 39 then g 57 else if j = 58 then g 58 + 1#64 else g j

/-- **The folded state**: the next round's tables in the new block, the old block still held. -/
def Folded [Host] (c : LCall) (E : RK) (v : RV) (half : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 57 = BitVec.ofNat 64 half ∧ (g 39).toNat ≠ 0 ∧ ∃ x : Rx, RS c E v x (ren g) d ∧ x.bl = (g 60, 96 * half) :: (g 41, 264) :: E.K ∧
    Rx.Run { x with bl := (g 60, 96 * half) :: tabB g :: (g 41, 264) :: E.K } c d

end

public section

/-- Fewer blocks. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.subBl [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState}
    {d : MachineData} (h : LRun c lines bl sp' pf' pv σc d) (hs : bl'.Sublist bl) : LRun c lines bl' sp' pf' pv σc d :=
  { h with blocks := fun b hb ↦ h.blocks b (hs.subset hb), blApart := h.blApart.sublist hs, blOff := fun b hb ↦ h.blOff b (hs.subset hb) }

theorem nv_self [Host] {E : Env} {a : Sym} : (Sym.bin .and .W64 a a).eval E = a.eval E := by
  show BinOp.apply .and .W64 (a.eval E) (a.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem call_malloc : (9081, some "malloc@GOTPCREL") ∈ callsIn layerCode 0 layerCode.length := by decide +kernel

theorem low_9059 : lowOk σ9059 [] [19, 72] = true ∧ lowOk σ9082 [(.rax, 60)] [42, 59, 60] = true ∧ lowOk σ9096 [] [55] = true ∧ lowOk σ8373 [] [39, 54, 61, 58] = true := by decide +kernel

theorem wrote_9059 : (ProverX64V3Clmul.Runtime.wroteAt 1 0 8 (.var 127) w9059.S1.mem = true ∧ ProverX64V3Clmul.Runtime.wroteAt 1 8 8 (.var 128) w9059.S1.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 16 8 (.var 129) w9059.S1.mem = true) ∧ w9059.S1.reg .rsp = some (.ptr 0 8) ∧
    w9059.S1.reg .rdi = some (.bin .add .W64 (.bin .shl .W64 (.var 57) (.lit 5)) (.bin .mul .W64 (.bin .shl .W64 (.var 57) (.lit 5)) (.lit 2))) := by decide +kernel

variable [Host] {k S : Nat} {c : LCall} {E : RK} {v : RV} {s0 st : MachineState} {half : Nat} {b : LeanVM.Parameters.E}

/-- The challenge's place and the GOT slot are known. -/
theorem ask_place (he : LEntry c) (hn : v.cs.length < 11) (hA : RAt k c E v c9059L (QChal half b) st) :
    ∃ x g, TAt k c c9059W (RS c E v x) g st ∧ g 72 = g 41 + BitVec.ofNat 64 (24 * v.cs.length) ∧ g 19 = gotAddr "malloc" ∧ g 57 = BitVec.ofNat 64 half ∧ inG g 9 = toF b := by
  obtain ⟨x, g, hA⟩ := hA
  obtain ⟨hP, h57, h9⟩ := hA.p
  have hrsp : rspOf st.data = c.l + BitVec.ofNat 64 16 := TAt.ptr0 hA (by decide) hA.m (r := .rsp) (o := 16) (by decide +kernel)
  obtain ⟨hgot, hgw⟩ := (hP.run.lst he hrsp hP.df).regGot (f := "malloc") (by decide)
  have hnum := hP.num.1
  have hcm := hP.chalMem
  have hw := hP.run.blk he hcm (o := 24 * v.cs.length) (n := 24) (by decide) (show 24 * v.cs.length + 24 ≤ 264 by omega)
  let E0 := c9059L.envAt k g st.data
  have e19 : gOf σ9059 E0 19 = gotAddr "malloc" := rfl
  have e72 : gOf σ9059 E0 72 = g 41 + BitVec.ofNat 64 (24 * v.cs.length) := by
    have h42 : (Sym.var 42).eval E0 = BitVec.ofNat 64 v.cs.length := hnum
    exact (ev_add ..).trans (congrArg (g 41 + ·) ((nv_mul (nv_add h42 (nv_mul h42 2)) 8).trans (congrArg _ (by omega))))
  have vl : ∀ j, j ≠ 19 → j ≠ 72 → gOf σ9059 E0 j = g j := fun j h h' ↦ gOf_ne fun q hq ↦ by
    simp only [σ9059, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h'
    · exact h
  have hf1 : Fixed (blank c) 74472 (gOf σ9059 E0) := hA.fixed.of_low fun j hj ↦ vl j (by omega) (by omega)
  have hr1 : RegsAt c st.data c9059R (gOf σ9059 E0) := by
    refine RegsAt.of (rs := [(72, 24), (19, 8)]) (wr := [(72, 24)]) rfl (by decide) (by decide) (fun e he' ↦ ?_) fun e he' e' hee hne q hq hq' ↦ ?_
    · rcases List.mem_cons.mp he' with rfl | he'
      · show Reg1 c.dc st.data (gOf σ9059 E0 72, 24)
        rw [e72]; exact hw.1
      · rw [List.mem_singleton] at he'
        subst he'
        exact hgot
    · rw [List.mem_singleton] at he'
      subst he'
      rcases List.mem_cons.mp hee with rfl | hee
      · exact hne rfl
      · rw [List.mem_singleton] at hee
        subst hee
        have hq : InRange (gOf σ9059 E0 72) 24 q := hq
        rw [e72] at hq
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange (show InRange (gotAddr "malloc") 8 q from hq')
        exact (hP.run.got_off he (by decide) hi).2.2.2 _ (hP.run.blocks _ hcm).1 (hw.2 _ hq)
  have hA1 : TAt k c c9059R (fun g' _ ↦ g' = gOf σ9059 E0) (gOf σ9059 E0) st :=
    hA.edge (B := c9059R) he hA.m hA.pc k9059.2 (hr1.fresh he hf1 (by decide)) (fun q hq ↦ by
      have hq : q ∈ [_, _] := hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (BitVec.add_zero _).symm
      · rw [List.mem_singleton] at hq
        subst hq
        exact (BitVec.add_zero _).symm) (fun q hq ↦ absurd hq List.not_mem_nil) rfl
  generalize hg1 : gOf σ9059 E0 = g1 at hA1 e19 e72 vl
  have hR1 : RS c E v x g1 st.data := hP.ghost fun j hj ↦ vl j (stab_lt hj).2.1 (by have := stab_lt hj; omega)
  have b1 : (c9059W.regions g1)[1]? = some (g 41 + BitVec.ofNat 64 (24 * v.cs.length), 24) := by
    rw [Cut.regions_get]; show some (g1 72, 24) = _; rw [e72]
  have b2 : (c9059W.regions g1)[2]? = some (gotAddr "malloc", 8) := by
    rw [Cut.regions_get]; show some (g1 19, 8) = _; rw [e19]
  have hA2 : TAt k c c9059W (RS c E v x) g1 st := (TAt.know (A := c9059R) hA1 (ws := [⟨2, 0, 8, .label "malloc"⟩]) fun w hw i hi ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    rw [show (c9059R.envAt k g1 st.data).base 2 = gotAddr "malloc" from Env.base_eq b2]
    show st.data.dmem.get? (gotAddr "malloc" + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add]
    exact known_of hgw hi).facts hR1
  refine ⟨x, g1, hA2, by rw [e72, vl 41 (by decide) (by decide)], e19, (vl 57 (by decide) (by decide)).trans h57, ?_⟩
  rw [← h9]
  show (⟨g1 127, g1 128, g1 129⟩ : ProverAsm.FieldE.F192) = ⟨g 127, g 128, g 129⟩
  rw [vl 127 (by decide) (by decide), vl 128 (by decide) (by decide), vl 129 (by decide) (by decide)]

/-- The ghosts with one challenge more. -/
@[expose] def more42 (v : RV) (g : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j = 42 then BitVec.ofNat 64 (v.cs.length + 1) else g j

/-- **The challenge is in its buffer.** -/
theorem ask_rs (he : LEntry c) (hn : v.cs.length < 11) {x : Rx} {g : Nat → BitVec 64} (hA2 : TAt k c c9059W (RS c E v x) g st) (h72 : g 72 = g 41 + BitVec.ofNat 64 (24 * v.cs.length)) (h9 : inG g 9 = toF b) {st1 : MachineState}
    (hm : Match (c9059W.envAt k g st.data) w9059.S1 st1.data) : RS c E (chalV v b) x (more42 v g) st1.data := by
  have hP := hA2.p
  have hcm := hP.chalMem
  have hw := hP.run.blk he hcm (o := 24 * v.cs.length) (n := 24) (by decide) (show 24 * v.cs.length + 24 ≤ 264 by omega)
  have b1 : (c9059W.regions g)[1]? = some (g 41 + BitVec.ofNat 64 (24 * v.cs.length), 24) := by
    rw [Cut.regions_get]; show some (g 72, 24) = _; rw [h72]
  have hwr : writesWithin w9059.S1 l9059 = true := by decide +kernel
  have hcW : ∀ q, InRange (g 41 + BitVec.ofNat 64 (24 * v.cs.length)) 24 q → InRange (g 41) 264 q := hw.2
  obtain ⟨hR2, hS2, -, hdf2⟩ := hA2.leaf he hP.run hm (by decide) (lim := l9059) (by decide) hwr fun q ⟨w, hw', b', sz, hb, q1, q2⟩ ↦ by
    have hb : (c9059W.regions g)[w.1]? = some (b', sz) := hb
    rw [show l9059.filter (·.1 != 0) = [(1, 0, 24)] by decide, List.mem_singleton] at hw'
    subst hw'
    rw [b1] at hb
    cases hb
    exact .inr ⟨_, hcm, hcW q (show InRange (g 41 + BitVec.ofNat 64 (24 * v.cs.length)) 24 q by unfold InRange; bv_omega)⟩
  have hS2' : SameOutside st.data.dmem st1.data.dmem fun q ↦ InRange c.l 74480 q ∨ InRange (g 41 + BitVec.ofNat 64 (24 * v.cs.length)) 24 q := hS2.mono fun q ⟨w, hw, b', sz, hb, q1, q2⟩ ↦ by
    have hb : (c9059W.regions g)[w.1]? = some (b', sz) := hb
    simp only [l9059, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · rw [reg0 hA2.fixed (by decide)] at hb
      cases hb
      exact .inl (by unfold InRange; bv_omega)
    · rw [reg0 hA2.fixed (by decide)] at hb
      cases hb
      exact .inl (by unfold InRange; bv_omega)
    · rw [b1] at hb
      cases hb
      exact .inr (by unfold InRange; bv_omega)
  have gs_ne : ∀ j, j ≠ 42 → more42 v g j = g j := fun j h ↦ ite_eq_right h
  have hsame : ∀ b' ∈ x.bl, b' ≠ (g 41, 264) → ∀ q, InRange b'.1 b'.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun b' hb' hne q hq ↦ hS2' q fun hf ↦
    hf.elim (fun hf ↦ (hP.run.block_off he hb' hq).1 (frame_ret he hf)) fun hf ↦ hP.run.apart hb' hcm hne hq (hcW q hf)
  have hne0 : ∀ b' ∈ x.bl, b' ∈ tabB g :: E.K → b' ≠ (g 41, 264) := fun b' _ hb' e ↦ by
    subst e
    have hpw := hP.run.blApart
    rw [hP.bl] at hpw
    have ht := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hb' with e | hb'
    · have := ht.1 _ (List.mem_cons_self ..)
      rw [← e] at this
      unfold Apart at this
      dsimp only at this
      omega
    · have := (List.pairwise_cons.mp ht.2).1 _ hb'
      unfold Apart at this
      dsimp only at this
      omega
  have hR3 : RS c E (chalV v b) x (more42 v g) st1.data := by
    have l54 : (more42 v g) 54 = g 54 := gs_ne 54 (by decide)
    have l39 : (more42 v g) 39 = g 39 := gs_ne 39 (by decide)
    have l41 : (more42 v g) 41 = g 41 := gs_ne 41 (by decide)
    have hlen : (chalV v b).cs.length = v.cs.length + 1 := by show (v.cs ++ [b]).length = _; rw [List.length_append]; rfl
    refine ⟨hR2, hdf2.trans hP.df, hP.run.saved he hP.saved hS2' fun q hq ↦ .inr ⟨_, hcm, hcW q hq⟩, hP.sp, hP.pf, fun j hj ↦ (gs_ne j (by unfold stab at hj; omega)).trans (hP.low j hj),
      (gs_ne 58 (by decide)).trans hP.rnd, by rw [l39]; exact hP.cap, by unfold tabB; rw [l39, l54, l41]; exact hP.bl, ?_, ⟨by rw [hlen]; exact ite_eq_left rfl, by rw [hlen]; omega⟩, fun i hi ↦ ?_,
      fun b' hb' q hq ↦ ?_⟩
    · rw [l54]
      exact hP.tab.congr fun i hi ↦ hsame _ hP.tabMem (hne0 _ hP.tabMem (List.mem_cons_self ..)) _ (inRange_of_lt _ (show i < 96 * (g 39).toNat from by have := hP.cap.1; omega))
    · rw [l41]
      rw [hlen] at hi
      by_cases hlt : i < v.cs.length
      · rw [show (chalV v b).cs.getD i 0 = v.cs.getD i 0 by show (v.cs ++ [b]).getD i 0 = _; rw [List.getD_append _ _ _ _ hlt]]
        refine ElemAt.congr (hP.chal i hlt) fun j hj ↦ hS2' _ fun hf ↦ ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hf
        have hin : InRange (g 41) 264 (g 41 + BitVec.ofNat 64 (24 * i + j)) := inRange_of_lt _ (by omega)
        refine hf.elim (fun hf ↦ (hP.run.block_off he hcm hin).1 (frame_ret he hf)) fun hf ↦ ?_
        have hnw : (g 41).toNat + 264 ≤ 2 ^ 64 := (hP.run.frame.2.2.1.2.2 _ (hP.run.blocks _ hcm).1).2.1
        unfold InRange at hf
        have e1 : (g 41 + BitVec.ofNat 64 (24 * i + j)).toNat = (g 41).toNat + (24 * i + j) := toNat_add_ofNat _ _ (by omega)
        have e2 : (g 41 + BitVec.ofNat 64 (24 * v.cs.length)).toNat = (g 41).toNat + 24 * v.cs.length := toNat_add_ofNat _ _ (by omega)
        rw [BitVec.toNat_sub, e1, e2, Nat.mod_eq_of_lt (by omega)] at hf
        omega
      · obtain rfl : i = v.cs.length := by omega
        rw [show (chalV v b).cs.getD v.cs.length 0 = b by show (v.cs ++ [b]).getD _ 0 = _; simp]
        refine elem_words (w := fun i ↦ g (127 + i)) (fun i hi ↦ ?_) fun i hi ↦ ?_
        · have w0 := TAt.wrote hm b1 (by decide) wrote_9059.1.1
          have w1 := TAt.wrote hm b1 (by decide) wrote_9059.1.2.1
          have w2 := TAt.wrote hm b1 (by decide) wrote_9059.1.2.2
          interval_cases i
          · exact w0
          · exact w1
          · exact w2
        · rw [← h9]
          show g (127 + i) = _
          unfold limb inG
          interval_cases i <;> rfl
    · have hbm : b' ∈ x.bl := by rw [hP.bl]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb')
      exact (hsame b' hbm (hne0 b' hbm (List.mem_cons_of_mem _ hb')) q hq).trans (hP.kept b' hb' q hq)
  exact hR3

/-- **The call of `malloc`.** -/
theorem ask_call (hp : Placed code k) (he : LEntry c) (hmal : MallocSpec c.rt S) (hSi : Fits c S) (hE : GS c E) (h1 : 0 < half) (h2 : half ≤ 2000) (hn : v.cs.length < 11) {x : Rx} {g : Nat → BitVec 64}
    (hA2 : TAt k c c9059W (RS c E v x) g st) (h72 : g 72 = g 41 + BitVec.ofNat 64 (24 * v.cs.length)) (h57 : g 57 = BitVec.ofNat 64 half) (h9 : inG g 9 = toF b) :
    Goes k s0 (fun st2 ↦ ∃ (st1 : MachineState) (σ2 : RtState), Match (c9059W.envAt k g st.data) w9059.S1 st1.data ∧ retOf st1.data = Host.addrOf (k + 9082) ∧ RS c E (chalV v b) x (more42 v g) st1.data ∧
      st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ LSt c.dc 16 (Keep c x.σ st1.data.dmem) [(0, 16)] st1.data σ2 st2.data ∧
      ((reg st2.data .rax = 0 ∧ NullFrom s0 "malloc" st2 ∧ LRun c x.lines x.bl x.sp x.pf x.pv σ2 st2.data ∧ Host.refuses) ∨
        (reg st2.data .rax ≠ 0 ∧ LRun c x.lines ((reg st2.data .rax, 96 * half) :: x.bl) x.sp x.pf x.pv σ2 st2.data))) st := by
  have hP := hA2.p
  have w57 : (Sym.var 57).eval (c9059W.envAt k g st.data) = BitVec.ofNat 64 half := h57
  have w42 : (Sym.var 42).eval (c9059W.envAt k g st.data) = BitVec.ofNat 64 v.cs.length := hP.num.1
  have w40 : (Sym.var 40).eval (c9059W.envAt k g st.data) = BitVec.ofNat 64 11 := (hP.low 40 (by unfold stab; decide)).trans hE.chal
  refine Goes.bind (Goes.of (hA2.walk hp w9059 ⟨trivial, rfl, trivial, trivial⟩ (R := fun st1 ↦ Match (c9059W.envAt k g st.data) w9059.S1 st1.data ∧ st1.pc = Kraken.label! "malloc" ∧ retOf st1.data = Host.addrOf (k + 9082))
    ⟨fun st1 ⟨_, hc, _⟩ ↦ absurd (of_decide_eq_true ((nv_eq (nv_self.trans w57) (nv_lit 0) (by omega) (by decide)).symm.trans hc.1)) (by omega), fun st1 ⟨hm, _, h⟩ ↦ .done _ ⟨hm, h⟩,
      fun st1 ⟨_, hc, _⟩ ↦ absurd (of_decide_eq_false ((nv_not (nv_eq w42 w40 (by omega) (by decide))).symm.trans hc.1)) (by omega), trivial⟩)) fun st1 ⟨hm, hpc, hret⟩ ↦ ?_
  have hR3 := ask_rs he hn hA2 h72 h9 hm
  have hrsp1 := hA2.rsp8 (by decide) hm wrote_9059.2.1
  have hdi : (reg st1.data .rdi).toNat = 96 * half := by
    have h5 := nv_shl w57 (n := 5) (by decide)
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ wrote_9059.2.2, nv_add h5 (nv_mul h5 2), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine Goes.cpsR (P := fun st2 ↦ ∃ σ2, st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ LSt c.dc 16 (Keep c x.σ st1.data.dmem) [(0, 16)] st1.data σ2 st2.data ∧
      ((reg st2.data .rax = 0 ∧ LRun c x.lines x.bl x.sp x.pf x.pv σ2 st2.data ∧ Host.refuses) ∨ Got c x.lines x.bl x.sp x.pf x.pv x.σ st1.data.dmem (reg st2.data .rax) (96 * half) σ2 st2.data))
    (fun R cont ↦ hR3.run.malloc hmal hSi he hrsp1 hR3.df hpc hdi (by omega) fun st2 σ2 a1 a2 a3 a4 ↦ cont st2 ⟨σ2, a1, a2, a3, a4⟩) ?_
  rintro st2 ⟨σ2, hpc2, hsv, hL, hans⟩ hre hr0
  refine .done ⟨st1, σ2, hm, hret, hR3, hpc2, hsv, hL, hans.imp (fun h ↦ ⟨h.1, ?_, h.2⟩) fun h ↦ ⟨h.1, h.2.1⟩⟩
  exact ⟨st1, ⟨hr0, hpc, hpc2.symm⟩, hre, by rw [hL.rsp, hrsp1, BitVec.add_assoc]; rfl, h.1⟩

/-- **The challenge is kept, and a block for the folded tables asked for.** -/
theorem ask (hp : Placed code k) (he : LEntry c) (hmal : MallocSpec c.rt S) (hSi : Fits c S) (hE : GS c E) (h1 : 0 < half) (h2 : half ≤ 2000) (hn : v.cs.length < 11)
    (hA : RAt k c E v c9059L (QChal half b) st) :
    Goes k s0 (fun st' ↦ ∃ x g, TAt k c c9082 (fun g d ↦ RS c E (chalV v b) x g d ∧ QAsk half b g) g st' ∧ Asked s0 c x half g st') st := by
  obtain ⟨x, g, hA2, h72, h19, h57, h9⟩ := ask_place he hn hA
  refine (ask_call hp he hmal hSi hE h1 h2 hn hA2 h72 h57 h9).bind fun st2 ⟨st1, σ2, hm, hret, hR3, hpc2, hsv, hL, hans⟩ ↦ ?_
  have hP := hA2.p
  have hcm := hP.chalMem
  have hw := hP.run.blk he hcm (o := 24 * v.cs.length) (n := 24) (by decide) (show 24 * v.cs.length + 24 ≤ 264 by omega)
  have b1 : (c9059W.regions g)[1]? = some (g 41 + BitVec.ofNat 64 (24 * v.cs.length), 24) := by
    rw [Cut.regions_get]; show some (g 72, 24) = _; rw [h72]
  have b2 : (c9059W.regions g)[2]? = some (gotAddr "malloc", 8) := by
    rw [Cut.regions_get]; show some (g 19, 8) = _; rw [h19]
  have w57 : (Sym.var 57).eval (c9059W.envAt k g st.data) = BitVec.ofNat 64 half := h57
  have w42 : (Sym.var 42).eval (c9059W.envAt k g st.data) = BitVec.ofNat 64 v.cs.length := hP.num.1
  have hrsp1 := hA2.rsp8 (by decide) hm wrote_9059.2.1
  let g5 := gC σ9082 [(.rax, 60)] [] (c9059W.envAt k g st.data) st2.data
  have l5 : ∀ j < 130, j ≠ 42 → j ≠ 59 → j ≠ 60 → g5 j = g j := fun j hj a b' d ↦ (gOf_low (d' := st2.data) low_9059.2.1 hj (by simp [a, b', d])).2
  have e60 : g5 60 = reg st2.data .rax := rfl
  have e42 : g5 42 = BitVec.ofNat 64 (v.cs.length + 1) := nv_add w42 (nv_lit 1)
  have e59 : g5 59 = BitVec.ofNat 64 (96 * half) := by
    have h5 := nv_shl w57 (n := 5) (by decide)
    exact (nv_add h5 (nv_mul h5 2)).trans (congrArg _ (by omega))
  have hR5 : LRun c x.lines x.bl x.sp x.pf x.pv σ2 st2.data := hans.elim (·.2.2.1) fun h ↦ h.2.subBl (List.sublist_cons_self ..)
  let x5 : Rx := { x with σ := σ2 }
  have hRS5 : RS c E (chalV v b) x5 g5 st2.data := (hR3.next (v' := chalV v b) (x' := x5) (g' := more42 v g) hR5 rfl hL.df
    (saved_keep he hR3.run hR3.saved (G := fun _ ↦ False) (D := fun _ ↦ False) (hL.sub fun _ h ↦ h.1) fun _ h ↦ (h.elim id id).elim) hR3.sp hR3.pf ⟨rfl, rfl, rfl⟩
    (fun _ hb' _ hq ↦ (hL.keep _ (hR3.run.keepB he hb' hq)).1) fun _ _ ↦ rfl).ghost fun j hj ↦ by
      by_cases h42 : j = 42
      · rw [h42, e42]; exact (ite_eq_left rfl).symm
      · rw [show more42 v g j = g j from ite_eq_right h42]; exact l5 j (stab_lt hj).1 h42 (by have := stab_lt hj; omega) (by have := stab_lt hj; omega)
  have hA5 : TAt k c c9082 (fun g d ↦ RS c E (chalV v b) x5 g d ∧ QAsk half b g) g5 st2 := by
    refine hA2.back he hm hL (dx := []) (B := c9082) (fun r b' n hr hb i hi ↦ ?_) hsv (hpc2.trans hret) (by rw [hL.rsp, hrsp1, BitVec.add_assoc]; rfl) b9082
      ⟨hRS5, (l5 57 (by decide) (by decide) (by decide) (by decide)).trans w57, ?_, e59⟩
    · match r, hr with
      | 1, _ =>
        rw [b1] at hb
        cases hb
        exact .inl (hR3.run.keepB he hcm (hw.2 _ (inRange_of_lt _ hi)))
      | 2, _ =>
        rw [b2] at hb
        cases hb
        have hg := hR3.run.got_off he (l := "malloc") (by decide) hi
        exact .inl ⟨((hR3.run.lst he hrsp1 hR3.df).regGot (f := "malloc") (by decide)).1.2.1 i hi, ((hR3.run.lst he hrsp1 hR3.df).rt.2.2.1 "malloc" (by decide)).2.2 i hi, fun hs ↦ hg.1 (he.stk_ret hs)⟩
      | r + 3, _ =>
        rw [Cut.regions_get, show c9059W.rs[r + 3]? = none from List.getElem?_eq_none (Nat.le_add_left 3 r)] at hb
        cases hb
    · rw [← h9]
      show (⟨g5 127, g5 128, g5 129⟩ : ProverAsm.FieldE.F192) = ⟨g 127, g 128, g 129⟩
      have e : ∀ j, 127 ≤ j → j < 130 → g5 j = g j := fun j h h' ↦ l5 j h' (by omega) (by omega) (by omega)
      rw [e 127 (by decide) (by decide), e 128 (by decide) (by decide), e 129 (by decide) (by decide)]
  refine .done ⟨x5, g5, hA5, ?_⟩
  rcases hans with ⟨h0, hn0, -, why⟩ | ⟨h0, h'⟩
  · exact .inl ⟨e60.trans h0, hn0, why⟩
  · exact .inr ⟨fun e ↦ h0 (e60.symm.trans e), h'⟩

omit [Host] in
theorem null_9082 : w9082.S0.reg .rdi = some (.lit 8) := by decide +kernel

omit [Host] in
/-- An entry of the folded tables. -/
theorem fold_get {t : Array LocalEntry} (ht : t.size = 2 * half) {i : Nat} (hi : i < half) :
    (localFold t b).size = half ∧ (localFold t b).getD i zeroEntry = foldE (t.getD (2 * i) zeroEntry) (t.getD (2 * i + 1) zeroEntry) b := by
  have hpad : localPad t = t := by unfold localPad; rw [ite_eq_right (by omega)]
  have hs : (localPad t).size / 2 = half := by rw [hpad]; omega
  have hsz : (localFold t b).size = half := by unfold localFold; rw [Array.size_ofFn]; exact hs
  refine ⟨hsz, ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hi)]
  unfold localFold
  simp only [Option.getD_some, Array.getElem_ofFn, hpad]
  rfl

/-- **The tables are folded**, or the block was refused. -/
theorem fold (hp : Placed code k) (he : LEntry c) (hsz : v.t.size = 2 * half) (h1 : 0 < half) (h2 : half ≤ 2000) {x : Rx} {g : Nat → BitVec 64}
    (hA : TAt k c c9082 (fun g d ↦ RS c E v x g d ∧ QAsk half b g) g st) (hans : Asked s0 c x half g st) :
    Goes k s0 (fun st' ↦ ∃ g', TAt k c c9302 (Folded c E (foldV v b) half) g' st') st := fun hr0 ↦ by
  obtain ⟨hP, h57, h9, h59⟩ := hA.p
  have hc60 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 60) (.var 60)) (.lit 0)).eval (c9082.envAt k g st.data) = decide (g 60 = 0) := by
    rw [ev_eq, nv_self]
    rfl
  refine ProverAsm.Runtime.At2.walkReach hp hA w9082 ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ hre ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ hre ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (hc60.symm.trans hc.1)
    obtain ⟨-, hn, why⟩ := hans.resolve_right fun h ↦ h.1 h0
    refine .done _ ⟨hr0.trans hre, .inr (refused_lib call_malloc rfl hn hA.pc hre (.inl ⟨hpc.1, ?_, why⟩))⟩
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ null_9082]
    exact (by decide : (8#64 : BitVec 64) ≠ 0)
  have h0 := of_decide_eq_false (hc60.symm.trans hc.1)
  obtain ⟨-, hrun⟩ := hans.resolve_left fun h ↦ h0 h.1
  obtain ⟨hR, -⟩ := hP.leaf he hA hm (lim := l9082) (by decide) (by decide) (by decide +kernel)
  let xb := Rx.more x (g 60, 96 * half)
  obtain ⟨hrun1, hS1, -, -⟩ := hA.leaf he (c := c) (lines := xb.lines) (bl := xb.bl) (sp' := xb.sp) (pf' := xb.pf) (pv := xb.pv) (σc := xb.σ) hrun hm (by decide) (lim := l9082) (by decide) (by decide +kernel)
    fun q ⟨w, hw, _⟩ ↦ by rw [show l9082.filter (·.1 != 0) = [] by decide] at hw; cases hw
  have l1 : ∀ j < 130, j ≠ 55 → gOf σ9096 (c9082.envAt k g st.data) j = g j := fun j hj a ↦ (gOf_low (d' := st.data) low_9059.2.2.1 hj (by simp [a])).1
  have hA1 : TAt k c c9096 (fun g' _ ↦ g' = gOf σ9096 (c9082.envAt k g st.data)) (gOf σ9096 (c9082.envAt k g st.data)) st1 :=
    hA.edge (B := c9096) he hm hpc k9096 (fresh2_none (Nat.le_refl _)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) rfl
  have e55 : gOf σ9096 (c9082.envAt k g st.data) 55 = BitVec.ofNat 64 (96 * 0) := rfl
  generalize gOf σ9096 (c9082.envAt k g st.data) = g1 at hA1 l1 e55
  have hnew : (g 60, 96 * half) ∈ xb.bl := List.mem_cons_self ..
  have htab : tabB g ∈ xb.bl := List.mem_cons_of_mem _ hP.tabMem
  have hap := List.pairwise_cons.mp hrun.blApart
  have hne : ∀ b' ∈ x.bl, b' ≠ (g 60, 96 * half) := fun b' hb' e ↦ by
    have := hap.1 b' hb'
    rw [e] at this
    unfold Apart at this
    dsimp only at this
    omega
  have hcap := hP.cap
  have H : HypF c xb b v.t half st1.data.dmem g1 := by
    refine ⟨hsz, by omega, ⟨_, htab, (l1 54 (by decide) (by decide)).symm, by show 192 * half ≤ 96 * (g 39).toNat; omega, _, hnew, (l1 60 (by decide) (by decide)).symm, Nat.le_refl _, hne _ hP.tabMem⟩, ?_, ?_,
      (l1 59 (by decide) (by decide)).trans h59⟩
    · rw [l1 54 (by decide) (by decide)]; exact hR.tab
    · rw [← h9]
      show (⟨g1 127, g1 128, g1 129⟩ : ProverAsm.FieldE.F192) = ⟨g 127, g 128, g 129⟩
      rw [l1 127 (by decide) (by decide), l1 128 (by decide) (by decide), l1 129 (by decide) (by decide)]
  refine (Goes.of (k := k) (s0 := s0) (fold_loop hp he he.link H (half - 1) (p := 0) (by omega)
    (hA1.facts ⟨⟨hrun1, hm.df.trans hP.df, fun _ _ ↦ rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), SameOutside.refl _ _⟩, e55⟩))).mono ?_ (hr0.trans hre)
  rintro st2 ⟨g2, hA2⟩
  have hP2 := hA2.p
  have l2 : ∀ j, j < 130 → (j < 59 ∨ 124 ≤ j) → j ≠ 18 → j ≠ 55 → g2 j = g j := fun j hj h a b' ↦ (hP2.low j (by unfold keptF; omega)).trans (l1 j hj b')
  have e60 : g2 60 = g 60 := (hP2.low 60 (by unfold keptF; decide)).trans (l1 60 (by decide) (by decide))
  have l60 : g1 60 = g 60 := l1 60 (by decide) (by decide)
  have e57 : g2 57 = BitVec.ofNat 64 half := (l2 57 (by decide) (by decide) (by decide) (by decide)).trans h57
  have e39 := l2 39 (by decide) (by decide) (by decide) (by decide)
  have e41 := l2 41 (by decide) (by decide) (by decide) (by decide)
  have e54 := l2 54 (by decide) (by decide) (by decide) (by decide)
  have htb : tabB g2 = tabB g := by unfold tabB; rw [e39, e54]
  have hbl : xb.bl = (g 60, 96 * half) :: tabB g :: (g 41, 264) :: E.K := by show _ :: x.bl = _; rw [hP.bl]
  have hsame : ∀ b' ∈ x.bl, ∀ q, InRange b'.1 b'.2 q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun b' hb' q hq ↦ hP2.ch q fun hf ↦ by
    have hbx : b' ∈ xb.bl := List.mem_cons_of_mem _ hb'
    refine hf.elim (fun hf ↦ (hrun1.block_off he hbx hq).1 (frame_ret he hf)) fun hf ↦ ?_
    rw [l60] at hf
    exact Rx.Run.apart (x := xb) hrun1 hbx hnew (hne b' hb') hq hf
  have hsz2 := (fold_get (b := b) hsz h1).1
  let x2 : Rx := { xb with bl := (g 60, 96 * half) :: (g 41, 264) :: E.K }
  have r : ∀ j, j ≠ 54 → j ≠ 39 → j ≠ 58 → ren g2 j = g2 j := fun j a b' d ↦ by unfold ren; rw [ite_eq_right a, ite_eq_right b', ite_eq_right d]
  have r54 : ren g2 54 = g 60 := (ite_eq_left rfl).trans e60
  have r39 : ren g2 39 = BitVec.ofNat 64 half := by unfold ren; rw [ite_eq_right (by decide), ite_eq_left rfl]; exact e57
  have n39 : (ren g2 39).toNat = half := by rw [r39, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have cM : (g 41, 264) ∈ x.bl := hP.chalMem
  refine ⟨g2, hA2.facts ⟨e57, by rw [e39]; omega, x2, ⟨?_, hP2.df, ?_, hP.sp, hP.pf, fun j hj ↦ ?_, ?_, ?_, ?_, ?_, ?_, fun i hi ↦ ?_, fun b' hb' q hq ↦ ?_⟩, by rw [e60, e41], ?_⟩⟩
  · exact hP2.run.subBl (by rw [hbl]; exact (List.sublist_cons_self ..).cons_cons _)
  · refine Rx.Run.saved (x := xb) he hrun1 hR.saved hP2.ch fun q hq ↦ .inr ⟨_, hnew, ?_⟩
    rw [l60] at hq
    exact hq
  · have hs := stab_lt (.inl hj)
    rw [r j (by unfold stab at hj; omega) (by unfold stab at hj; omega) (by unfold stab at hj; omega), l2 j hs.1 (by omega) (by unfold stab at hj; omega) hs.2.2.1]
    exact hP.low j hj
  · show ren g2 58 = BitVec.ofNat 64 (v.n + 1)
    unfold ren
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, l2 58 (by decide) (by decide) (by decide) (by decide), hP.rnd, BitVec.ofNat_add]
  · show (localFold v.t b).size ≤ _ ∧ _
    rw [hsz2, n39]; omega
  · show (g 60, 96 * half) :: (g 41, 264) :: E.K = _
    unfold tabB
    rw [r54, n39, r 41 (by decide) (by decide) (by decide), e41]
  · rw [r54]
    intro i hi
    have hi : i < (localFold v.t b).size := hi
    rw [hsz2] at hi
    show EntryAt _ _ ((localFold v.t b).getD i zeroEntry)
    rw [(fold_get hsz hi).2, ← l60]
    exact hP2.new i hi
  · rw [r 42 (by decide) (by decide) (by decide), l2 42 (by decide) (by decide) (by decide) (by decide)]; exact hP.num
  · rw [r 41 (by decide) (by decide) (by decide), e41]
    refine ElemAt.congr (hR.chal i hi) fun j hj ↦ hsame _ cM _ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (show 24 * i + j < 264 from by have h1 := hP.num.2; have : i < v.cs.length := hi; omega)
  · exact (hsame b' (by rw [hP.bl]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb')) q hq).trans (hR.kept b' hb' q hq)
  · rw [e60, e41, htb, ← hbl]
    exact hP2.run

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round.ask
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round.fold
