module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Alloc
import ProverAsm.Heavy

/-!
# `open`, the slices: the workers' slots and the job's view (x86-64)

`slices_head`: directives `1968` to `2099`, from the two tables to the dispatch's head, or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (shl7 mod4_apply decNat nat64 eax0)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Contract.Prove.Cut (RefusedExit)
open ProverAsm.Model.KeccakGkr.Stage (StepState)

set_option Elab.async false

public section

section
variable [Host] {k S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {inP ptP : BitVec 64} {Q : TabPtrs} {x : StepState}

/-- **From the tables to the dispatch's head.** -/
theorem slices_head (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * c.X.T < 2 ^ 63) (hrl : x.rs.length = c.nv) (h0 : Reaches s st) (H : AtL k c lines (tabsBl c inP ptP Q) sp pf pv σ 1968 st) (r13 : reg st.data .r13 = 6#64)
    (r15 : reg st.data .r15 = c.l + BitVec.ofNat 64 272) (Kp0 : StepsKept c inP ptP x st.data) (T0 : TabsKept c Q x.rs st.data) (w1 : FW c st.data 464 c.colP.toNat) (w2 : FW c st.data 112 c.col.size) (w3 : FW c st.data 352 (2 ^ 63 - 128))
    (w4 : FW c st.data 48 c.X.it.toNat) (w5 : FW c st.data 544 c.n)
    (cont : ∀ st' σ' sl, SliceHead c lines inP ptP Q x sp pf pv σ' sl st'.data → st'.pc = Host.addrOf (k + 2099) → Stay c (c.baseB inP ptP) shR st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have hT1 : 1 ≤ c.X.T := by obtain ⟨pe, ef, -, -, -, -, h⟩ := H.run.disp.pub.topo; exact h
  refine slices_memalign L hp he hT h0 H r13 r15 w1 w2 w3 fun s2 σ2 sl pe ef A2 hsum hax hne hal hq bx2 b13 b14 b15 bp2 e1 e2 e3 Y2 r2 ↦ ?_
  have q' : ∀ {ret : BitVec 64}, (Sym.load 0 104 8).eval (VEnv s2.data c.dc [] [] (fun _ ↦ 0) ret) = sl := (ev_loadV hq.at).trans (by simp)
  have sm : ∀ {ret : BitVec 64}, shSm.eval (VEnv s2.data c.dc [] [] (fun _ ↦ 0) ret) = !decide (c.X.T - 1 < 3) := by
    intro ret
    show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (reg s2.data .r14 + reg s2.data .rbp) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)) = _
    rw [b14, bp2, ← BitVec.ofNat_add, show ef + pe = c.X.T by omega, sub_apply hT1, ProverX64V3Clmul.Trace.ult_apply (by omega) (by omega)]
  have it2 : FW c s2.data 48 c.X.it.toNat := Y2.fw (by decide) w4
  -- The slots are emptied; then the view.
  have fin : ∀ {u b l s3}, Went k c lines ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σ2 (VEnv s2.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 2014)).toBitVec) (toSh4 u b l) s2 s3 →
      ((AtL k c lines ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σ2 2065 s3 ∧ 4 ≤ c.X.T ∧ reg s3.data .rdx = sl + BitVec.ofNat 64 384 ∧ reg s3.data .rsi = BitVec.ofNat 64 (4 * (c.X.T / 4))) ∨
        AtL k c lines ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σ2 2076 s3 ∧ c.X.T < 4) → Eventually (step1 Host.exe) (OutL k s A) s3 := fun {u b l s3} W3 h3 ↦ by
    have m3 : ∀ y ∈ ([(.rax, sh3), (.rcx, .lit 0), (.r12, .load 0 64 8)] ++ same [.rbx, .r13, .r15] : List (Reg64 × Sym)), y ∈ (toSh4 u b l).regs := fun y hy ↦ by
      show y ∈ l ++ _ ++ _
      rw [List.append_assoc]
      exact List.mem_append_right _ hy
    have ax3 : reg s3.data .rax = BitVec.ofNat 64 (c.X.T % 4) := (W3.regs _ (m3 (.rax, sh3) (by simp))).trans (by
      show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg s2.data .r15)) (BitVec.ofNat 64 3) = _
      rw [b15]; exact mod4_apply _)
    have Y3 : Stay c (tabsBl c inP ptP Q) [(0, 16), (24, 32), (128, 136)] s2.data.dmem s3.data.dmem := stay_of he A2.run W3.lst (fun _ h ↦ h) (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
    have o3 : FW c s3.data 8 sl.toNat := fw_of (W3.fw (o := 24) (v := .load 0 104 8) (by simp [toSh4]) q')
    have n3 : FW c s3.data 112 c.X.T := by have := W3.fw (o := 128) (v := .reg .r15) (by simp [toSh4]) b15; rw [nat64 (by omega)] at this; exact fw_of this
    have k3 : ∀ r ∈ [Reg64.rbx, .r13, .r15], reg s3.data r = reg s2.data r := fun r hr ↦ W3.regs (r, .reg r) (m3 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [same]))
    refine withReach (P := fun st' ↦ AtL k c lines ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σ2 2086 st' ∧ MI c (tabsBl c inP ptP Q) sl s3 c.X.T st') (fun R hR ↦ (none_slots hp he hT hT1 o3 (W3.regs _ (m3 (.rcx, .lit 0) (by simp))) ax3 h3).bind hR) fun s4 ⟨A4, Z⟩ r4 ↦ ?_
    have o4 : FW c s4.data 8 sl.toNat := Z.stay.fw (by decide) o3
    have n4 : FW c s4.data 112 c.X.T := Z.stay.fw (by decide) n3
    refine A4.goW hp he [] (vals [sl, BitVec.ofNat 64 c.X.T]) (ro := []) (dead := []) (walkOk.ex okshC) trivial rfl trivial ap_nil trivial ⟨o4.at, n4.atv (by omega), trivial⟩ trivial trivial ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun s5 A5 W5 ↦ ?_, trivial⟩
    have Y5' : Stay c ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) [(0, 16), (104, 128), (160, 184), (640, 656)] s4.data.dmem s5.data.dmem := stay_of he A4.run W5.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
    have Y35 : Stay c (tabsBl c inP ptP Q) [(0, 16), (24, 32), (104, 136), (160, 184), (640, 656)] s2.data.dmem s5.data.dmem :=
      (Y3.fit (fun _ h ↦ h) (by decide)).trans ((Z.stay.fit (fun _ h ↦ h) (by decide)).trans (Y5'.fit (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)))
    have YY : Stay c (tabsBl c inP ptP Q) shR st.data.dmem s5.data.dmem := (Y2.fit (fun _ h ↦ h) (by decide)).trans (Y35.fit (fun _ h ↦ h) (by decide))
    have hb : ∀ b ∈ c.baseB inP ptP, b ∈ tabsBl c inP ptP Q := fun _ h ↦ List.mem_append_right _ h
    have tt : ∀ {o v : Nat}, okF [(0, 16), (24, 32), (104, 136), (160, 184), (640, 656)] o 8 = true → FW c s2.data o v → FW c s5.data o v := fun h hw ↦ Y35.fw h hw
    have f5 : ∀ {o : Nat} (v : Sym) {y : BitVec 64}, (0, o + 16, v) ∈ toShC.words → v.eval _ = y → FW c s5.data o y.toNat := fun _ _ hm hy ↦ fw_of (W5.fw hm hy)
    have k5 : ∀ r ∈ [Reg64.rbx, .r13, .r15], reg s5.data r = reg s2.data r := fun r hr ↦ by
      have hr' := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      refine (W5.regs (r, .reg r) ?_).trans ((Z.regs r ?_).trans (k3 r hr)) <;> rcases hr' with rfl | rfl | rfl <;> simp [toShC, same]
    have v5 : FW c s5.data 104 c.X.T := by
      have := f5 (o := 104) (.reg .r15) (by simp [toShC]) (((Z.regs .r15 (by simp)).trans (k3 .r15 (by simp))).trans b15)
      rwa [nat64 (by omega)] at this
    refine cont s5 σ2 sl ?_ A5.pc (YY.fit hb (by decide)) (r2.trans (W3.reach.trans (r4.trans W5.reach)))
    exact
      { body := A5.body
        r12 := (W5.regs (.r12, .reg .r12) (by simp [toShC, same])).trans ((Z.regs .r12 (by simp)).trans ((W3.regs _ (m3 (.r12, .load 0 64 8) (by simp))).trans ((ev_loadV it2.at).trans (by simp))))
        r13 := (k5 _ (by simp)).trans b13
        rbx := (k5 _ (by simp)).trans bx2
        r15 := (k5 _ (by simp)).trans b15
        kept := Kp0.keep hrl YY hb (by decide)
        tabs := T0.keep YY (fun _ h ↦ List.mem_append_left _ h) (by decide)
        it := YY.fw (by decide) w4
        steps := YY.fw (by decide) w5
        own := ⟨Y5'.fw (by decide) o4, Y5'.fw (by decide) n4⟩
        view := ⟨f5 (.var 0) (by simp [toShC]) rfl, f5 (.lit 1) (y := 1#64) (by simp [toShC]) rfl, v5⟩
        env := ⟨f5 (.ptr 0 104) (by simp [toShC]) ((ev_ptrV 104).trans (of_eq c 88).symm), f5 (.ptr 0 344) (by simp [toShC]) ((ev_ptrV 344).trans (of_eq c 328).symm)⟩
        clo := ⟨tt rfl e1.1, tt rfl e1.2⟩
        caps := ⟨tt rfl e2.1, tt rfl e2.2.1, tt rfl e2.2.2⟩
        task := ⟨tt rfl e3.1, tt rfl e3.2.1, tt rfl e3.2.2.1, tt rfl e3.2.2.2.1, tt rfl e3.2.2.2.2.1, tt rfl e3.2.2.2.2.2⟩
        none := fun w hw ↦ (Z.none w hw).of_agree fun u hu ↦ by
          rw [Prove.add_add_ofNat]
          exact Y5'.bl (sl, 128 * c.X.T) (List.mem_cons_self ..) _ (inRange_of_lt _ (by omega)) }
  refine A2.goB hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 2014)).toBitVec (known := []) (dead := []) (walkOk.ex okshB) trivial trivial ap_nil trivial trivial trivial trivial trivial trivial ⟨rfl, rfl, trivial, trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩
    ⟨fun s3 W3 _ ↦ absurd (W3.conds (rfC, true) (by simp [toShE])) ?_, fun s3 W3 _ ↦ absurd (W3.conds (nlC 104, true) (by simp [toShE])) ?_, fun s3 W3 _ ↦ absurd (W3.conds (shZ, true) (by simp [toShN])) (sh_some b15 hT1 (by omega)),
      fun s3 W3 B3 ↦ fin W3 (.inl ⟨⟨B3, W3.stop⟩, ?_, ?_, ?_⟩), fun s3 W3 B3 ↦ fin W3 (.inr ⟨⟨B3, W3.stop⟩, ?_⟩), trivial⟩
  · show ¬(!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0)) = true
    rw [eax0, decide_eq_true hax]; decide
  · show ¬decide ((Sym.load 0 104 8).eval _ &&& (Sym.load 0 104 8).eval _ = BitVec.ofNat 64 0) = true
    rw [q', BitVec.and_self, decide_eq_true_eq]; exact hne
  · have := sm.symm.trans (W3.conds (shSm, true) (by simp [toSh4]))
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    omega
  · refine (W3.regs (.rdx, .bin .add .W64 (.load 0 104 8) (.lit 384)) (by simp [toSh4])).trans ?_
    show (Sym.load 0 104 8).eval _ + BitVec.ofNat 64 384 = _
    rw [q']
  · refine (W3.regs (.rsi, .bin .and .W64 (.lit 144115188075855868) (.reg .r15)) (by simp [toSh4])).trans ?_
    show BitVec.ofNat 64 144115188075855868 &&& reg s2.data .r15 = _
    rw [b15, BitVec.and_comm, and_mask4 (by omega)]
  · have := sm.symm.trans (W3.conds (shSm, false) (by simp [toSh4]))
    simp only [Bool.not_eq_false', decide_eq_true_eq] at this
    omega

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slices_head
