module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.EndWalks
import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Runtime.Word
import ProverAsm.Heavy

/-!
# `open`: the slices are sent and the two points are joined (x86-64)

- `en_start`, `en_send`: from directive `3058` to `3079`: the last weights are freed and the `64` slices are sent;
- `en_alloc`, `en_join`: to `3164`: the two points are joined in a new block.

At each call the piece may end with a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Transcript
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt drive vecBlock)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The frame's words from `3058` on, by the kit's offsets. -/
abbrev Wen (c : OCall) (inP ptP : BitVec 64) (sl : BitVec 64 × Nat) : List (Nat × BitVec 64) :=
  [(376, c.ps), (808, c.out), (672, 4096#64), (680, inP), (800, 384307168202282325#64), (56, c.mv.cb.1), (152, BitVec.ofNat 64 c.mv.cb.2), (144, c.mv.bb.1), (504, BitVec.ofNat 64 c.mv.bb.2), (384, BitVec.ofNat 64 c.nv), (96, ptP),
    (136, BitVec.ofNat 64 c.nv), (128, BitVec.ofNat 64 sl.2)]

/-- **From `3065` on**: the slices `f`, the steps' point `g`, the slots' point `h` in their blocks, with the blocks `new` before them. -/
structure EnAt [Host] (k : Nat) (c : OCall) (inP ptP : BitVec 64) (sl np : BitVec 64 × Nat) (f g h : Nat → E) (new : List Region) (ws : List (Nat × BitVec 64)) (lines : Nat → BitVec 64 × Nat) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (i : Nat) (σ : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines (new ++ ((inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock np :: c.tabs)) sp pf pv σ i st
  words : FWs c st.data.dmem (ws ++ Wen c inP ptP sl)
  rbx : reg st.data .rbx = BitVec.ofNat 64 np.2
  slices : EsF st.data.dmem sl.1 64 f
  steps : EsF st.data.dmem ptP c.nv g
  slots : EsF st.data.dmem np.1 6 h

/-- The joined point: the steps' and then the slots'. -/
def joinF (n : Nat) (g h : Nat → E) (t : Nat) : E := if t < n then g t else h (t - n)

/-- **What holds when the result is written**: the words of the blocks to free, the result's six words, the joined point and the slices. -/
structure EnOut [Kraken.Labels] (c : OCall) (inP ptP ob : BitVec 64) (sl : BitVec 64 × Nat) (f p : Nat → E) (d : DataMem) : Prop where
  words : FWs c d (Wen c inP ptP sl)
  out : ∀ w ∈ [(0, BitVec.ofNat 64 (c.nv + 6)), (8, ob), (16, BitVec.ofNat 64 (c.nv + 6)), (24, BitVec.ofNat 64 sl.2), (32, sl.1), (40, 64#64)], WordAt d (c.out + BitVec.ofNat 64 w.1) 8 w.2.toNat
  point : EsF d ob (c.nv + 6) p
  slices : EsF d sl.1 64 f

/-- **The end of the call**: the registers restored, the run with the two blocks that the result holds. -/
structure EnRet [Kraken.Labels] (c : OCall) (ob : BitVec 64) (sl : BitVec 64 × Nat) (f p : Nat → E) (lines : Nat → BitVec 64 × Nat) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (st : MachineState) : Prop where
  pc : st.pc = retOf c.m0
  rsp : rspOf st.data = rspOf c.m0 + 8#64
  regs : ∀ r, calleeSaved r = true → reg st.data r = reg c.m0 r
  df : st.data.df = false
  run : ORun c lines [(ob, 24 * (c.nv + 6)), vecBlock sl] sp pf pv σ st.data
  align : ob.toNat % 8 = 0
  out : ∀ w ∈ [(0, BitVec.ofNat 64 (c.nv + 6)), (8, ob), (16, BitVec.ofNat 64 (c.nv + 6)), (24, BitVec.ofNat 64 sl.2), (32, sl.1), (40, 64#64)], WordAt st.data.dmem (c.out + BitVec.ofNat 64 w.1) 8 w.2.toNat
  point : EsF st.data.dmem ob (c.nv + 6) p
  slices : EsF st.data.dmem sl.1 64 f

end

public section

section
variable [Host] {k S Sa Sr : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {inP ptP : BitVec 64} {sl np wt : BitVec 64 × Nat} {f g h : Nat → E} {sp sp2 : Sponge} {pf pf2 : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState} {ws : List (Nat × BitVec 64)}

theorem nv_lt (he : OEntry c) {ptP : BitVec 64} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {σc : RtState} {d : MachineData} (R : ORun c lines bl sp' pf' pv σc d) (hb : (ptP, 24 * c.nv) ∈ bl) : 9 ≤ c.nv ∧ 24 * c.nv < 2 ^ 56 :=
  ⟨Nat.add_le_add_right he.facts.steps 4, (R.frame.2.2.1.2.2 _ (R.blocks _ hb).1).2.2.2.1⟩

/-- A register that is `0` only when the number is. -/
theorem zeroR_ne {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} {r : Reg64} (hr : NativeRustcX64.reg m r ≠ 0) :
    AllOf (fun p ↦ p.1.eval (VEnv m c.dc rs ro vs ret) ≠ p.2) (zeroR r) := ⟨by
  dsimp only
  simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap]
  intro h
  exact hr (by simpa [CmpOp.apply, low] using h), trivial⟩

/-- A register with a block's capacity is not `0`. -/
theorem cap_ne {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {σc : RtState} {d : MachineData} {b : BitVec 64 × Nat} (R : ORun c lines bl sp' pf' pv σc d) (hb : vecBlock b ∈ bl) : BitVec.ofNat 64 b.2 ≠ 0 := fun e ↦ by
  have h1 := (R.blocks _ hb).2.1
  have h2 := (R.frame.2.2.1.2.2 _ (R.blocks _ hb).1).2.2.2.1
  have h1 : 0 < 24 * b.2 := h1
  have h2 : 24 * b.2 < 2 ^ 56 := h2
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this
  omega

/-- **The weights are freed**, and the loop's registers are set: `3058` to `3071`. -/
theorem en_start (hp : Placed openCode k) (L : Lib c S) (he : OEntry c) (H : AtL k c lines ((inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock wt :: vecBlock np :: c.tabs) sp pf pv σ 3058 st)
    (fw : FWs c st.data.dmem (Wen c inP ptP sl)) (rax : reg st.data .rax = wt.1) (rcx : reg st.data .rcx = BitVec.ofNat 64 wt.2) (rbx : reg st.data .rbx = BitVec.ofNat 64 np.2) (rbp : reg st.data .rbp = 6#64) (r12 : reg st.data .r12 = np.1)
    (r13 : reg st.data .r13 = 64#64) (r14 : reg st.data .r14 = sl.1) (hf : EsF st.data.dmem sl.1 64 f) (hg : EsF st.data.dmem ptP c.nv g) (hh : EsF st.data.dmem np.1 6 h) (hs : 64 ≤ sl.2) (hn : 6 ≤ np.2) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', EnAt k c inP ptP sl np f g h [] [(24, sl.1)] lines sp pf pv 3071 σ' st' ∧ reg st'.data .rbp = 6#64 ∧ reg st'.data .r12 = np.1 ∧ reg st'.data .r13 = 64#64 ∧ reg st'.data .r14 = 1536#64 ∧ reg st'.data .r15 = sl.1) st := by
  have g0 := H.got he (f := "free") (by decide)
  refine H.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 3065)).toBitVec (known := []) (walkOk.ex okenA) ⟨rfl, trivial⟩ ⟨g0.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g0.2, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩
    (zeroR_ne (by rw [rcx]; exact cap_ne H.run (by simp))) ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := "free") (j := 3065) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have f1 := (W1.fws [(24, .reg .r14, sl.1)] (by simp [toEnA]) ⟨r14, trivial⟩).append (W1.fwKeep fw)
  refine H1.freeMid (l1 := [(inP, 98304), (ptP, 24 * c.nv), vecBlock sl]) (b := vecBlock wt) (l2 := vecBlock np :: c.tabs) L he W1.reach ((W1.reg (v := .reg .rax) (by simp [toEnA]) rfl).trans rax) fun st2 σ2 H2 K2 B2 ↦ ?_
  have f2 := K2.fw f1
  have r13₂ : reg st2.data .r13 = 64#64 := (K2.regs .r13 rfl).trans (W1.sam r13 (by simp [toEnA, OpenFn.same]))
  have keep : ∀ {p : BitVec 64} {m n : Nat} {φ : Nat → E}, (p, m) ∈ (inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock np :: c.tabs → 24 * n ≤ m → EsF st.data.dmem p n φ → EsF st2.data.dmem p n φ := fun {p m n φ} hb hm hφ ↦
    (hφ.same B1 (by simp only [List.mem_cons] at hb ⊢; tauto) hm).same B2 hb hm
  refine H2.goW hp he [] (vals [sl.1]) (known := [(.r13, .lit 64)]) (walkOk.ex okenB) trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) ⟨r13₂, trivial⟩ ⟨f2.get 0 rfl, trivial⟩ trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st3 H3 W3 ↦ .done _ ⟨σ2, ?_, ?_⟩, trivial⟩
  · have B3 := W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
    exact ⟨H3, W3.fwKeep f2, W3.sam ((K2.regs .rbx rfl).trans (W1.sam rbx (by simp [toEnA, OpenFn.same]))) (by simp [toEnB, OpenFn.same]), (keep (m := 24 * sl.2) (by simp [vecBlock]) (by omega) hf).same B3 (m := 24 * sl.2) (by simp [vecBlock]) (by omega),
      (keep (m := 24 * c.nv) (by simp) (by omega) hg).same B3 (m := 24 * c.nv) (by simp) (by omega), (keep (m := 24 * np.2) (by simp [vecBlock]) (by omega) hh).same B3 (m := 24 * np.2) (by simp [vecBlock]) (by omega)⟩
  · exact ⟨W3.sam ((K2.regs .rbp rfl).trans (W1.sam rbp (by simp [toEnA, OpenFn.same]))) (by simp [toEnB, OpenFn.same]), W3.sam ((K2.regs .r12 rfl).trans (W1.sam r12 (by simp [toEnA, OpenFn.same]))) (by simp [toEnB, OpenFn.same]),
      W3.reg (v := .lit 64) (by simp [toEnB]) rfl, W3.reg (v := .lit 1536) (by simp [toEnB]) rfl, W3.reg (v := .var 0) (by simp [toEnB]) rfl⟩

/-- **The rest of the slices are sent**, `xs`, from the `i`-th on. -/
theorem en_send (hp : Placed openCode k) (hadd : AddScalarAt c.rt Sa) (hSi : Fits c (addScalarStack Sa)) (he : OEntry c) (hs : 64 ≤ sl.2) : ∀ (xs : List E) (i : Nat), i + xs.length = 64 → (∀ t (h : t < xs.length), xs[t] = f (i + t)) →
    ∀ {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState},
    EnAt k c inP ptP sl np f g h [] ws lines sp pf pv (if i = 64 then 3079 else 3071) σ st → (((ws ++ Wen c inP ptP sl).map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && decide (16 ≤ o)) = true → sp.ground = none → pf.length + 24 * xs.length < 2 ^ 61 → drive (Script.sendList xs) sp pf = some ((), sp2, pf2) → np.1 = reg st.data .r12 → reg st.data .rbp = 6#64 → reg st.data .r13 = 64#64 →
      reg st.data .r14 = BitVec.ofNat 64 (1536 - 24 * i) → reg st.data .r15 = sl.1 + BitVec.ofNat 64 (24 * i) → 6 ≤ np.2 →
      Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ pv' σ', EnAt k c inP ptP sl np f g h [] ws lines sp2 pf2 pv' 3079 σ' st' ∧ reg st'.data .r12 = np.1 ∧ reg st'.data .rbp = 6#64 ∧ reg st'.data .r13 = 64#64) st
  | [], i, hi, _, sp, pf, pv, σ, st, Q, _, _, _, hd, r12, rbp, r13, _, _, _ => by
    obtain rfl : i = 64 := by simpa using hi
    cases hd
    exact .done _ (.inl ⟨pv, σ, Q, r12.symm, rbp, r13⟩)
  | x :: xs, i, hi, hx, sp, pf, pv, σ, st, Q, hw, hgr, hl, hd, r12, rbp, r13, r14, r15, hn => by
    have hi' : i < 64 := by rw [List.length_cons] at hi; omega
    have H := Q.at_
    rw [ite_eq_right (by omega)] at H
    have hb : vecBlock sl ∈ (inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock np :: c.tabs := by simp
    have fps : FWs c st.data.dmem [(376, c.ps)] := fun p hp ↦ Q.words p (List.mem_append_right _ (by rw [List.mem_singleton.mp hp]; simp))
    refine H.go hp he [] [] (vals [c.ps]) (Host.addrOf (k + 3076)).toBitVec (known := []) (walkOk.ex okenC) trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial ⟨fps.get 0 rfl, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
    have H1 := W1.call he H (ours0 rfl) (l := addScalarSym) (j := 3076) rfl rfl
    have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
    have hwb : NoWrap sl.1 (24 * sl.2) := (H.run.block_reg he hb).2.2.1
    have hn24 : NoWrap (sl.1 + BitVec.ofNat 64 (24 * i)) 24 := by unfold NoWrap at hwb ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
    have x0 : EAt st1.data.dmem (sl.1 + BitVec.ofNat 64 (24 * i)) x := by
      have := (Q.slices.same B1 (m := 24 * sl.2) hb (by omega)) i hi'
      rwa [show x = f i from hx 0 (by simp)]
    have E1 : Eventually (step1 Host.exe) (fun st2 ↦ ProverX64V3Clmul.Runtime.AllocAbort st2 ∨ ∃ σ2 pv2, st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ ORun c lines _ (observed sp x) (pf ++ x.toBytes) pv2 σ2 st2.data ∧
        LSt c.dc 16 (KeepBut c σ st1.data.dmem (InRegions (pv.block 1)) (InRange c.ps psSize)) [(0, 16)] st1.data σ2 st2.data) st1 :=
      H1.run.addScalarIn hadd hSi he H1.rsp H1.df H1.pc (W1.reg (v := .var 0) (by simp [toEnC]) rfl) hb (u := 24 * i) ((W1.reg (v := .reg .r15) (by simp [toEnC]) rfl).trans r15) (by show 24 * i + 24 ≤ 24 * sl.2; omega) (Mle.MleEval.bytes_of_eAt hn24 x0) hgr
        (by rw [List.length_cons] at hl; omega) (fun _ h _ ↦ .inl h) fun _ σ2 pv2 h1 h2 h3 h4 ↦ .done _ (.inr ⟨σ2, pv2, h1, h2, h3, h4⟩)
    refine (eventually_reaches E1).bind fun st2 ⟨hh, hre1⟩ ↦ ?_
    rcases hh with hh | ⟨σ2, pv2, h1, h2, h3, h4⟩
    · exact .done _ (.inr (.inl (stop_sub (mem_subs call3075 (by decide +kernel)) W1.reach H1.pc hre1 hh)))
    have H2 : AtL k c lines _ (observed sp x) (pf ++ x.toBytes) pv2 σ2 3076 st2 := H1.back he h1 h4 (fun q hq ↦ ps_stk he H1.run hq) h3
    have K2 : Kp c σ [(0, 16)] (InRegions (pv.block 1)) (InRange c.ps psSize) σ2 st1 st2 := ⟨h2, h4⟩
    have B2 := B1.trans (K2.bl he H1.run (fun _ h ↦ h) fun b hb q hq ↦ ⟨fun h ↦ (H1.run.blOff b hb q hq).2.2 (block_blocks h), (H1.run.blOff b hb q hq).2.1⟩)
    have offw : ∀ {dr : List (Nat × Nat)}, dr = [(0, 16)] → offW dr (ws ++ Wen c inP ptP sl) := fun e p hp ↦ by
      have := List.all_eq_true.mp hw p.1 (List.mem_map_of_mem hp)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      refine ⟨this.1, fun ab hab ↦ .inr ?_⟩
      rw [e, List.mem_singleton] at hab
      rw [hab]; exact this.2
    have f2 := (Q.words.keep W1.lst (offw rfl)).keep h4 (offw rfl)
    have sv : ∀ r, r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] → reg st2.data r = reg st.data r := fun r hr ↦ (h2 r (by revert r; decide)).trans (W1.sam rfl (by revert r; simp [toEnC, OpenFn.same]))
    refine H2.goW hp he [] (fun _ ↦ 0) (known := [(.r14, .lit (1536 - 24 * i))]) (walkOk.ex (List.all_eq_true.mp okenD i (List.mem_range.mpr hi'))) trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) ⟨(sv .r14 (by simp)).trans r14, trivial⟩ trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩
      ⟨fun st3 H3 W3 ↦ ?_, trivial⟩
    have B3 := B2.trans (W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl)
    have hlx : x.toBytes.length = 24 := rfl
    have sv3 : ∀ r, r ∈ [Reg64.rbx, .rbp, .r12, .r13] → reg st3.data r = reg st.data r := fun r hr ↦ (W3.sam rfl (by revert r; simp [toEnD, OpenFn.same])).trans (sv r (by revert r; simp))
    have Q3 : EnAt k c inP ptP sl np f g h [] ws lines (observed sp x) (pf ++ x.toBytes) pv2 (if i + 1 = 64 then 3079 else 3071) σ2 st3 :=
      ⟨by have := H3; rwa [show (toEnD i).stop.ix = if i + 1 = 64 then 3079 else 3071 from if_congr (by omega) rfl rfl] at this, f2.keep W3.lst (offw rfl), (sv3 .rbx (by simp)).trans Q.rbx, Q.slices.same B3 (m := 24 * sl.2) hb (by omega),
        Q.steps.same B3 (m := 24 * c.nv) (by simp) (by omega), Q.slots.same B3 (m := 24 * np.2) (by simp [vecBlock]) (by omega)⟩
    refine (en_send hp hadd hSi he hs xs (i + 1) (by rw [List.length_cons] at hi; omega) (fun t ht ↦ ?_) Q3 hw ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground sp x).trans hgr) (by rw [List.length_append, hlx]; rw [List.length_cons] at hl; omega) hd (r12.trans (sv3 .r12 (by simp)).symm)
      ((sv3 .rbp (by simp)).trans rbp) ((sv3 .r13 (by simp)).trans r13) (W3.reg (v := .lit (1536 - 24 * (i + 1))) (by simp [toEnD]) rfl) ?_ hn).mono fun st4 hh ↦ hh.imp_right fun hh ↦ reach_refused ((W1.reach.trans hre1).trans W3.reach) hh
    · have := hx (t + 1) (by rw [List.length_cons]; omega)
      rw [List.getElem_cons_succ] at this
      rw [this]
      congr 1; omega
    · refine W3.reg (v := .bin .add .W64 (.lit 24) (.reg .r15)) (by simp [toEnD]) ?_
      rw [ev_bin, ev_lit, ev_reg, env_reg, sv .r15 (by simp), r15, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, Prove.add_add_ofNat]
      congr 2

/-! ## The two points are joined -/

/-- **The joined point's block**: `3079` to `3128`. -/
theorem en_alloc (hp : Placed openCode k) (hra : RustAllocSpec c.rt Sr) (hSr : Fits c Sr) (he : OEntry c) (Q : EnAt k c inP ptP sl np f g h [] [(24, sl.1)] lines sp pf pv 3079 σ st) (r12 : reg st.data .r12 = np.1) (rbp : reg st.data .rbp = 6#64) (r13 : reg st.data .r13 = 64#64)
    (hn : 6 ≤ np.2) (hs : 64 ≤ sl.2) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ ob σ', EnAt k c inP ptP sl np f g h [(ob, 24 * (c.nv + 6))] [(80, 6#64), (480, 64#64), (24, sl.1)] lines sp pf pv 3128 σ' st' ∧ ob.toNat % 8 = 0 ∧ reg st'.data .r12 = np.1 ∧
      reg st'.data .r14 = BitVec.ofNat 64 (c.nv + 6) ∧ reg st'.data .r15 = ob) st := by
  have H := Q.at_
  obtain ⟨n9, n56⟩ := nv_lt he H.run (ptP := ptP) (by simp)
  have hN : enN.eval (VEnv st.data c.dc [] [] (vals [BitVec.ofNat 64 c.nv, ptP, BitVec.ofNat 64 c.nv, 384307168202282325#64]) (Host.addrOf (k + 3111)).toBitVec) = BitVec.ofNat 64 (c.nv + 6) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 c.nv) (BitVec.ofNat 64 6) = _
    rw [ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
  have hw := Q.words
  refine H.go hp he [] [] (vals [BitVec.ofNat 64 c.nv, ptP, BitVec.ofNat 64 c.nv, 384307168202282325#64]) (Host.addrOf (k + 3111)).toBitVec (known := [(.r13, .lit 64), (.rbp, .lit 6)]) (walkOk.ex okenE) trivial trivial (fun _ _ _ _ h ↦ by cases h) ⟨r13, rbp, trivial⟩
    ⟨hw.get 10 rfl, hw.get 11 rfl, hw.get 12 rfl, hw.get 5 rfl, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ev_bin, t24_eval hN, and_self_ap, ev_lit, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    simp
  · dsimp only
    rw [ev_or, ev_cmp, ev_cmp, hN, ev_var, env_var, show vals [BitVec.ofNat 64 c.nv, ptP, BitVec.ofNat 64 c.nv, 384307168202282325#64] 3 = BitVec.ofNat 64 384307168202282325 from rfl, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide)]
    simp only [ne_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and]
    intro h; omega
  have H1 := W1.call he H (ours0 rfl) (l := rustAllocLabel) (j := 3111) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have f1 := (W1.fws [(80, .lit 6, 6#64), (480, .lit 64, 64#64)] (by simp [toEnE]) ⟨rfl, rfl, trivial⟩).append (W1.fwKeep hw)
  refine H1.rustAlloc (i := 3110) hra hSr hp he W1.reach (n := 24 * (c.nv + 6)) (al := 8) (by rw [W1.reg (v := t24 enN) (by simp [toEnE]) (t24_eval hN), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by rw [W1.reg (v := .lit 8) (by simp [toEnE]) rfl]; rfl) ⟨3, rfl⟩ (by omega) call3110 (v := 8) (by decide)
    (kn := [(.rbp, .lit 8)]) (fun st' hr ↦ ⟨(hr .rbp rfl).trans (W1.reg (v := .lit 8) (by simp [toEnE]) rfl), trivial⟩) okenErr fun st2 σ2 H2 hne hal K2 B2 hre ↦ ?_
  generalize hob : reg st2.data .rax = ob at H2 hne hal
  have f2 := K2.fw f1
  refine H2.goW hp he [] (fun _ ↦ 0) (known := []) (walkOk.ex okenF) trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 H3 W3 ↦ .done _ (.inl ⟨ob, σ2, ?_, hal, ?_⟩), trivial⟩
  · dsimp only
    simp only [ev_not, ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap, hob]
    intro h
    exact hne (by simpa [CmpOp.apply, low] using h)
  · have B := (B1.trans B2).trans ((W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).sub fun _ h ↦ List.mem_cons_of_mem _ h)
    exact ⟨H3, W3.fwKeep f2, W3.sam ((K2.regs .rbx rfl).trans (W1.sam Q.rbx (by simp [toEnE, OpenFn.same]))) (by simp [toEnF, OpenFn.same]), Q.slices.same B (m := 24 * sl.2) (by simp [vecBlock]) (by omega), Q.steps.same B (m := 24 * c.nv) (by simp) (by omega),
      Q.slots.same B (m := 24 * np.2) (by simp [vecBlock]) (by omega)⟩
  · exact ⟨W3.sam ((K2.regs .r12 rfl).trans (W1.sam r12 (by simp [toEnE, OpenFn.same]))) (by simp [toEnF, OpenFn.same]), W3.sam ((K2.regs .r14 rfl).trans (W1.reg (v := enN) (by simp [toEnE]) hN)) (by simp [toEnF, OpenFn.same]), W3.reg (v := .reg .rax) (by simp [toEnF]) hob⟩

/-- **A copy of the elements of one block into another**, `n` of them from `q` to the place `u` of `b`. -/
theorem AtCall.copyEs {R : MachineState → Prop} {bl : List Region} {j : Nat} {s : MachineState} (L : Lib c S) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp pf pv σ "memcpy" j st) {b : Region} {q : BitVec 64} {u n m : Nat} {φ : Nat → E} (hb : b ∈ bl) (hq : (q, m) ∈ bl)
    (hne : b ≠ (q, m)) (hu : u + 24 * n ≤ b.2) (hm : 24 * n ≤ m) (hpos : 0 < n) (hdi : reg st.data .rdi = b.1 + BitVec.ofNat 64 u) (hsi : reg st.data .rsi = q) (hdx : reg st.data .rdx = BitVec.ofNat 64 (24 * n)) (hf : EsF st.data.dmem q n φ)
    (cont : ∀ st', AtL k c lines bl sp pf pv σ j st' → Kp c σ [(0, 16)] (fun _ ↦ False) (InRange (b.1 + BitVec.ofNat 64 u) (24 * n)) σ st st' → EsF st'.data.dmem (b.1 + BitVec.ofNat 64 u) n φ → Reaches s st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have R1 := (H.run.block_reg he hb).sub (o := u) (k := 24 * n) (by omega) hu
  have R2 := H.run.block_reg he hq
  have hw1 : NoWrap b.1 b.2 := (H.run.block_reg he hb).2.2.1
  have hw2 : NoWrap q m := R2.2.2.1
  have hsz : 24 * n < 2 ^ 64 := by unfold NoWrap at hw1; omega
  have hsM : Mapped st.data.dmem q (24 * n) := fun i hi ↦ R2.2.1 i (Nat.lt_of_lt_of_le hi hm)
  have hap := apart_sub (o := u) (o' := 0) (m := 24 * n) (m' := 24 * n) (H.run.blk_apart hb hq hne) hw1 hw2 (by omega) (by omega) hu (by omega)
  rw [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero _] at hap
  refine H.memcpy L he h0 hdi hsi (by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]) (by omega) R1.2.2.1 hsM (by unfold NoWrap at hw2 ⊢; omega) hap (dr := [(0, 16)]) (fun x hx ↦ .inr (.inr ⟨b, hb, inRange_sub hx hu⟩)) (List.mem_cons_self ..) fun st' H' K' hB hre ↦
    cont st' H' K' (hf.move fun j hj ↦ copy_get hB hsM hj) hre

/-- **The two points are in the new block**: `3128` to `3164`. -/
theorem en_join (hp : Placed openCode k) (L : Lib c S) (he : OEntry c) {ob : BitVec 64} (Q : EnAt k c inP ptP sl np f g h [(ob, 24 * (c.nv + 6))] [(80, 6#64), (480, 64#64), (24, sl.1)] lines sp pf pv 3128 σ st) (r12 : reg st.data .r12 = np.1)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 (c.nv + 6)) (r15 : reg st.data .r15 = ob) (hn : 6 ≤ np.2) (hs : 64 ≤ sl.2) :
    Eventually (step1 Host.exe) (fun st' ↦ EnAt k c inP ptP sl np f g h [(ob, 24 * (c.nv + 6))] [(192, BitVec.ofNat 64 (c.nv + 6)), (200, ob), (80, 6#64), (480, 64#64), (24, sl.1)] lines sp pf pv 3164 σ st' ∧ EsF st'.data.dmem ob (c.nv + 6) (joinF c.nv g h) ∧
      reg st'.data .r12 = 6#64 ∧ reg st'.data .r13 = BitVec.ofNat 64 c.nv ∧ reg st'.data .r14 = np.1) st := by
  have H := Q.at_
  obtain ⟨n9, n56⟩ := nv_lt he H.run (ptP := ptP) (by simp)
  have hbo : (ob, 24 * (c.nv + 6)) ∈ [(ob, 24 * (c.nv + 6))] ++ ((inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock np :: c.tabs) := by simp
  have hbt : (ptP, 24 * c.nv) ∈ [(ob, 24 * (c.nv + 6))] ++ ((inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock np :: c.tabs) := by simp
  have hbn : (np.1, 24 * np.2) ∈ [(ob, 24 * (c.nv + 6))] ++ ((inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock np :: c.tabs) := by simp [vecBlock]
  have neT : (ob, 24 * (c.nv + 6)) ≠ (ptP, 24 * c.nv) := fun e ↦ by have := congrArg Prod.snd e; dsimp only at this; omega
  have hp1 := List.pairwise_cons.mp H.run.blApart
  have neO : ∀ b ∈ (inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock np :: c.tabs, (ob, 24 * (c.nv + 6)) ≠ b := fun b hb ↦ apart_ne (b := (ob, 24 * (c.nv + 6))) (hp1.1 b hb) (show 0 < 24 * (c.nv + 6) by omega)
  have neN : (ob, 24 * (c.nv + 6)) ≠ (np.1, 24 * np.2) := neO _ (by simp [vecBlock])
  have g0 := H.got he (f := "memcpy") (by decide)
  have hw := Q.words
  refine H.go hp he [(gotAddr "memcpy", 8)] [1] (vals [BitVec.ofNat 64 c.nv, ptP]) (Host.addrOf (k + 3146)).toBitVec (known := []) (walkOk.ex okenG) ⟨rfl, trivial⟩ ⟨g0.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g0.2, hw.get 14 rfl, hw.get 13 rfl, trivial⟩ trivial
    ⟨got_al "memcpy" (r := 1) (by decide) rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_and, ev_not, ev_cmp, ev_var, env_var, ev_reg, env_reg, r14, show vals [BitVec.ofNat 64 c.nv, ptP] 0 = BitVec.ofNat 64 c.nv from rfl, ProverX64V3Clmul.Trace.ult_apply (by omega) (by omega)]
    simp
  have H1 := W1.call he H (ours0 rfl) (l := "memcpy") (j := 3146) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have f1 := (W1.fws [(192, .reg .r14, BitVec.ofNat 64 (c.nv + 6)), (200, .reg .r15, ob)] (by simp [toEnG]) ⟨r14, r15, trivial⟩).append (W1.fwKeep hw)
  refine H1.copyEs L he W1.reach (u := 0) (n := c.nv) hbo hbt neT (by show 0 + 24 * c.nv ≤ 24 * (c.nv + 6); omega) (Nat.le_refl _) (by omega) ((W1.reg (v := .reg .r15) (by simp [toEnG]) r15).trans (BitVec.add_zero _).symm) (W1.reg (v := .var 1) (by simp [toEnG]) rfl)
    (W1.reg (v := t24 (.var 0)) (by simp [toEnG]) (t24_eval rfl)) (Q.steps.same B1 hbt (Nat.le_refl _)) fun st2 H2 K2 E2 _ ↦ ?_
  rw [show ob + BitVec.ofNat 64 0 = ob from BitVec.add_zero _] at E2 K2
  have B2 := (B1.sub (bl' := (inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock np :: c.tabs) fun _ h ↦ List.mem_cons_of_mem _ h).trans (K2.bl he H1.run (fun _ h ↦ List.mem_cons_of_mem _ h) fun b hb x hx ↦ ⟨id, fun hi ↦
    H1.run.blk_off he hbo (List.mem_cons_of_mem _ hb) (neO b hb) hx (Nat.lt_of_lt_of_le hi (by show 24 * c.nv ≤ 24 * (c.nv + 6); omega))⟩)
  have f2 := K2.fw f1
  have r12₂ : reg st2.data .r12 = BitVec.ofNat 64 c.nv := (K2.regs .r12 rfl).trans (W1.reg (v := .var 0) (by simp [toEnG]) rfl)
  have r14₂ : reg st2.data .r14 = BitVec.ofNat 64 (c.nv + 6) := (K2.regs .r14 rfl).trans (W1.sam r14 (by simp [toEnG, OpenFn.same]))
  have rbp₂ : reg st2.data .rbp = np.1 := (K2.regs .rbp rfl).trans (W1.reg (v := .reg .r12) (by simp [toEnG]) r12)
  have r15₂ : reg st2.data .r15 = ob := (K2.regs .r15 rfl).trans (W1.sam r15 (by simp [toEnG, OpenFn.same]))
  have g1 := H2.got he (f := "memcpy") (by decide)
  refine H2.go hp he [(gotAddr "memcpy", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 3164)).toBitVec (known := [(.r13, .lit 0), (.r14, .reg .r14)]) (walkOk.ex okenI) ⟨rfl, trivial⟩ ⟨g1.1, trivial⟩ (ap_ro (by simp)) ⟨(K2.regs .r13 rfl).trans (W1.reg (v := .lit 0) (by simp [toEnG]) rfl), rfl, trivial⟩
    ⟨g1.2, f2.get 2 rfl, trivial⟩ trivial ⟨got_al "memcpy" (r := 1) (by decide) rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_and, ev_not, ev_not, ev_cmp, ev_cmp, ev_bin, ev_reg, ev_reg, env_reg, env_reg, r14₂, r12₂, sub_apply (by omega), show c.nv + 6 - c.nv = 6 by omega, ev_lit]
    decide
  have H3 := W3.call he H2 (ours0 rfl) (l := "memcpy") (j := 3164) rfl rfl
  have B3 := W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have S3 := (Q.slots.same B2 (m := 24 * np.2) (by simp [vecBlock]) (by omega)).same B3 hbn (by omega)
  refine H3.copyEs L he W3.reach (u := 24 * c.nv) (n := 6) hbo hbn neN (by show 24 * c.nv + 24 * 6 ≤ 24 * (c.nv + 6); omega) (by omega) (by decide) (W3.reg (v := .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) (.lit 8))) (by simp [toEnI]) ?_)
    (W3.reg (v := .reg .rbp) (by simp [toEnI]) rbp₂) (W3.reg (v := .lit 144) (by simp [toEnI]) rfl) S3 fun st4 H4 K4 E4 _ ↦ ?_
  · simp only [ev_bin, ev_reg, env_reg, ev_lit, r15₂, r12₂]
    rw [ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, ProverX64V3Clmul.Trace.mul_apply]
    congr 2; omega
  have hwo : NoWrap ob (24 * (c.nv + 6)) := (H3.run.block_reg he hbo).2.2.1
  have B4 := (B2.trans (B3.sub fun _ h ↦ List.mem_cons_of_mem _ h)).trans (K4.bl he H3.run (fun _ h ↦ List.mem_cons_of_mem _ h) fun b hb x hx ↦ ⟨id, fun hi ↦
    H3.run.blk_off he hbo (List.mem_cons_of_mem _ hb) (neO b hb) hx (inRange_sub hi (by show 24 * c.nv + 24 * 6 ≤ 24 * (c.nv + 6); omega))⟩)
  refine .done _ ⟨⟨H4, K4.fw (W3.fwKeep f2), (K4.regs .rbx rfl).trans (W3.sam ((K2.regs .rbx rfl).trans (W1.sam Q.rbx (by simp [toEnG, OpenFn.same]))) (by simp [toEnI, OpenFn.same])), Q.slices.same B4 (m := 24 * sl.2) (by simp [vecBlock]) (by omega), Q.steps.same B4 (m := 24 * c.nv) (by simp) (by omega),
    Q.slots.same B4 (m := 24 * np.2) (by simp [vecBlock]) (by omega)⟩, fun t ht ↦ ?_, (K4.regs .r12 rfl).trans (W3.reg (v := .lit 6) (by simp [toEnI]) rfl), (K4.regs .r13 rfl).trans (W3.reg (v := .reg .r12) (by simp [toEnI]) r12₂), (K4.regs .r14 rfl).trans (W3.reg (v := .reg .rbp) (by simp [toEnI]) rbp₂)⟩
  unfold joinF
  split
  · next h => 
    have := (E2.same B3 hbo (by omega)) t h
    refine eAt_move this fun j hj ↦ ?_
    rw [Prove.add_add_ofNat]
    unfold NoWrap at hwo
    exact H3.run.block_keep he hbo K4.lst (inRange_of_lt _ (by show _ < 24 * (c.nv + 6); omega)) id (not_part (.inl (by omega)) (by omega) (by omega))
  · next h =>
    have := E4 (t - c.nv) (by omega)
    rw [Prove.add_add_ofNat, show 24 * c.nv + 24 * (t - c.nv) = 24 * t by omega] at this
    exact this

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.en_send
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.en_join
