module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.ScanRow
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.ScanRow
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# The first weighted slot (x86-64)

`first_scan`: from directive `73` the code goes over the slots of the inputs' weights. It comes to `100` when no slot has a nonzero weight, and to `250` at the first one that has.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverAsm.Model.KeccakGkr (slotW slotsUpto slotsUpto_succ slotsUpto_zero slotW_false_iff slotW_true_iff)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- `slice_index_fail`, which the code calls when a slice would be out of range. -/
abbrev sliceFail : Label := "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail"

/-- At `slice_index_fail`, with the condition that led there. -/
def toSlice (n : Nat) (cs : List (SBool × Bool)) : To where
  stop := .call sliceFail n
  rsp := 8
  conds := cs

/-- At the slot's loop. -/
def toRowA : To where
  stop := .at 79
  regs := (.rdx, .lit 0) :: (.rbp, .bin .add .W64 (.reg .r14) (.lit 1)) :: same [.rax, .rbx, .rcx, .r8, .r14, .r15]

/-- At the next slot; past the last. -/
def toNextA (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := (.rcx, .bin .add .W64 (.lit 1536) (.reg .rcx)) :: (.r14, .reg .rbp) :: (.r13, .var 0) :: (.rbp, .var 1) :: (.rbx, .lit 64) :: same [.rax, .r8, .r15]
  conds := [(.not (.cmp .eq .W64 (.reg .rbp) (.lit 64)), b)]

/-- **The registers of the scan** at slot `s`. -/
structure ScReg (inP : BitVec 64) (s : Nat) (m : MachineData) : Prop where
  r8 : reg m .r8 = inP
  r15 : reg m .r15 = BitVec.ofNat 64 4096
  rbx : reg m .rbx = BitVec.ofNat 64 64
  rax : reg m .rax = BitVec.ofNat 64 65
  rcx : reg m .rcx = inP + BitVec.ofNat 64 (1536 * s + 40)
  r14 : reg m .r14 = BitVec.ofNat 64 s

/-- **No slot has a weight** (directive `100`). -/
structure At100 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines [] inP σc 100 st
  r13 : reg st.data .r13 = c.ea
  rbp : reg st.data .rbp = c.ia
  vec : FWs c st.data.dmem [(104, 0), (112, 8), (120, 0)]
  none : slotsUpto c.inputsT 64 = []

/-- **The first slot with a weight**, `s` (directive `250`). -/
structure At250 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (s : Nat) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines [] inP σc 250 st
  lt : s < 64
  rg : ScReg inP s st.data
  rbp : reg st.data .rbp = BitVec.ofNat 64 (s + 1)
  vec : FWs c st.data.dmem [(104, 0), (112, 8), (120, 0)]
  slots : slotsUpto c.inputsT (s + 1) = [s]

end

public section

sym_walk kHA := run code jumpTargets [79] 73 (vS [] [] ((.rsp, .ptr 0 16) :: []) [] [] [])
theorem okHA : ∃ lv, run code jumpTargets [79] 73 (vS [] [] ((.rsp, .ptr 0 16) :: []) [] [] []) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toSlice 3230 [(.cmp .eq .W64 (.reg .r14) (.reg .rax), true)], toRowA].any (·.ok lf)) = true := ⟨_, kHA, by heavy_decide⟩

sym_walk kNA := run code jumpTargets [73, 100] 93 (gS0 [8, 8, 8] [1, 2, 3] [(.rbx, .lit 64)] [⟨2, 0, 8, .var 0⟩, ⟨3, 0, 8, .var 1⟩] (argAl 1))
theorem okNA : ∃ lv, run code jumpTargets [73, 100] 93 (gS0 [8, 8, 8] [1, 2, 3] [(.rbx, .lit 64)] [⟨2, 0, 8, .var 0⟩, ⟨3, 0, 8, .var 1⟩] (argAl 1)) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toNextA 73 true, toNextA 100 false].any (·.ok lf)) = true := ⟨_, kNA, by heavy_decide⟩

theorem scK_rowK : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r14, .r15], r ∈ rowK := fun r hr ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {inP : BitVec 64} {σc : RtState} {st : MachineState} {R : MachineState → Prop}

omit [Host] in
/-- Small numbers are equal as words when they are equal. -/
theorem cmp_eq_small {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h ↦ by have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this, fun h ↦ h ▸ rfl⟩

omit [Host] in
theorem add_small (a b : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_add _ _).symm

/-- **The scan from slot `s` on**, the slots below without a weight. -/
theorem first_scan (hp : Placed code k) (he : OEntry c) (n : Nat) : ∀ {s : Nat} {st : MachineState}, n + s = 63 → InAt k c lines [] inP σc 73 st → ScReg inP s st.data → FWs c st.data.dmem [(104, 0), (112, 8), (120, 0)] →
    slotsUpto c.inputsT s = [] → Eventually (step1 Host.exe) (fun st' ↦ At100 k c lines inP σc st' ∨ ∃ s, At250 k c lines inP s σc st') st := by
  have key : ∀ {s : Nat} {st : MachineState}, s < 64 → InAt k c lines [] inP σc 73 st → ScReg inP s st.data → FWs c st.data.dmem [(104, 0), (112, 8), (120, 0)] → slotsUpto c.inputsT s = [] →
      (∀ st', InAt k c lines [] inP σc (if s + 1 = 64 then 100 else 73) st' → ScReg inP (s + 1) st'.data → FWs c st'.data.dmem [(104, 0), (112, 8), (120, 0)] → slotsUpto c.inputsT (s + 1) = [] → reg st'.data .r13 = c.ea → reg st'.data .rbp = c.ia →
        Eventually (step1 Host.exe) (fun st' ↦ At100 k c lines inP σc st' ∨ ∃ s, At250 k c lines inP s σc st') st') →
      Eventually (step1 Host.exe) (fun st' ↦ At100 k c lines inP σc st' ∨ ∃ s, At250 k c lines inP s σc st') st := by
    intro s st hs hI hr hv h0 cont
    refine hI.at_.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 3230)).toBitVec (known := []) okHA trivial trivial (ap_ro (by simp)) trivial trivial trivial trivial trivial ⟨rfl, trivial, trivial⟩
      ⟨(fun q h ↦ absurd h (heap0 rfl)), (fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st1 W _ ↦ ?_, fun st1 W _ ↦ ?_, trivial⟩
    · exfalso
      have h := W.conds (.cmp .eq .W64 (.reg .r14) (.reg .rax), true) (by simp [toSlice])
      have h : CmpOp.apply .eq .W64 (reg st.data .r14) (reg st.data .rax) = true := h
      rw [hr.r14, hr.rax, cmp_eq_small (by omega) (by decide), decide_eq_true_eq] at h
      omega
    have H1 := W.at he hI.at_ (fun q h ↦ absurd h (heap0 rfl)) (.inl rfl) rfl
    have K1 : Ke c [.rax, .rbx, .rcx, .r8, .r14, .r15] [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st1 := W.kf fun r hr ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hr))
    have I1 := hI.keep he K1 (bl' := []) H1 fun _ _ _ _ ↦ ⟨id, id⟩
    have b1 : reg st1.data .rbp = BitVec.ofNat 64 (s + 1) := (W.regs (.rbp, .bin .add .W64 (.reg .r14) (.lit 1)) (by simp [toRowA])).trans (by show BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 1) = _; rw [hr.r14, add_small])
    refine row_scan hp he rowA (bl := [] ++ inB inP :: c.mv.taken) (by simp) (f := fun i ↦ c.inputsT.getD i 0) hs 32 (m := 0) rfl H1 I1.ins ((K1.regs .rcx (by simp)).trans hr.rcx)
      (W.regs (.rdx, .lit 0) (by simp [toRowA])) (fun i h ↦ absurd h (by omega)) (fun st2 H2 K2 hz ↦ ?_) fun st2 H2 K2 hz ↦ ?_
    · -- the slot has no weight
      have I2 := I1.keep he K2 (bl' := []) H2 fun _ _ _ _ ↦ ⟨id, id⟩
      have g : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r14, .r15], reg st2.data r = reg st.data r := fun r hr ↦ (K2.regs r (scK_rowK r hr)).trans (K1.regs r hr)
      have hA := H2.run.arg_regs he
      have hsl : slotsUpto c.inputsT (s + 1) = [] := by rw [slotsUpto_succ, h0, (slotW_false_iff _ _).mpr hz]; rfl
      have b2 : reg st2.data .rbp = BitVec.ofNat 64 (s + 1) := (K2.regs .rbp (by simp)).trans b1
      have hv2 := K2.fw (K1.fw hv)
      have fin : ∀ (j : Nat) (b : Bool) st3, AtL k c lines ([] ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc j st3 → j = (if s + 1 = 64 then 100 else 73) → Went k c lines ([] ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc
          (VEnv st2.data c.dc c.argRs [1, 2, 3] (vals [c.ea, c.ia])) (toNextA j b) st2 st3 → Eventually (step1 Host.exe) (fun st' ↦ At100 k c lines inP σc st' ∨ ∃ s, At250 k c lines inP s σc st') st3 := fun j b st3 H3 hj W3 ↦ by
        have K3 : Ke c [.rax, .r8, .r15] [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st2 st3 := W3.kf fun r hr ↦ by simp only [toNextA, List.mem_cons, same, List.mem_map]; exact .inr (.inr (.inr (.inr (.inr ⟨r, by simpa using hr, rfl⟩))))
        subst hj
        refine cont st3 (I2.keep he K3 H3 fun _ _ _ _ ↦ ⟨id, id⟩) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (K3.fw hv2) hsl (W3.regs (.r13, .var 0) (by simp [toNextA])) (W3.regs (.rbp, .var 1) (by simp [toNextA]))
        · exact (K3.regs .r8 (by simp)).trans ((g .r8 (by simp)).trans hr.r8)
        · exact (K3.regs .r15 (by simp)).trans ((g .r15 (by simp)).trans hr.r15)
        · exact W3.regs (.rbx, .lit 64) (by simp [toNextA])
        · exact (K3.regs .rax (by simp)).trans ((g .rax (by simp)).trans hr.rax)
        · refine (W3.regs (.rcx, .bin .add .W64 (.lit 1536) (.reg .rcx)) (by simp [toNextA])).trans ?_
          show BinOp.apply .add .W64 (BitVec.ofNat 64 1536) (reg st2.data .rcx) = _
          rw [g .rcx (by simp), hr.rcx]
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [BitVec.add_comm, Prove.add_add_ofNat]
          congr 2
        · exact (W3.regs (.r14, .reg .rbp) (by simp [toNextA])).trans b2
      refine H2.goW hp he c.argRs (vals [c.ea, c.ia]) okNA ⟨rfl, rfl, rfl, trivial⟩ rfl ⟨hA _ (by simp [OCall.argRs]), hA _ (by simp [OCall.argRs]), hA _ (by simp [OCall.argRs]), trivial⟩ (ap_ro (by simp [OCall.argRs]; decide))
        ⟨(g .rbx (by simp)).trans hr.rbx, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨argAl_ok0 c, argAl_ok c 8, argAl_ok c 16, trivial⟩ trivial trivial trivial
        ⟨(fun q h ↦ absurd h (heap0 rfl)), (fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st3 H3 W3 ↦ ?_, fun st3 H3 W3 ↦ ?_, trivial⟩
      · show WordAt _ (c.argP + 8#64 + BitVec.ofNat 64 0) 8 _
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact (H2.run.arg_words he).2.1
      · show WordAt _ (c.argP + 16#64 + BitVec.ofNat 64 0) 8 _
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact (H2.run.arg_words he).2.2
      all_goals
        have h := W3.conds (.not (.cmp .eq .W64 (.reg .rbp) (.lit 64)), _) (by simp [toNextA]; rfl)
        have h : (!CmpOp.apply .eq .W64 (reg st2.data .rbp) (BitVec.ofNat 64 64)) = _ := h
        rw [b2, cmp_eq_small (by omega) (by decide)] at h
      · exact fin 73 true st3 H3 (by rw [ite_eq_right (by simpa using h)]) W3
      · exact fin 100 false st3 H3 (by rw [ite_eq_left (by simpa using h)]) W3
    · -- the first weight
      have I2 := I1.keep he K2 (bl' := []) H2 fun _ _ _ _ ↦ ⟨id, id⟩
      have g : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r14, .r15], reg st2.data r = reg st.data r := fun r hr ↦ (K2.regs r (scK_rowK r hr)).trans (K1.regs r hr)
      exact .done _ (.inr ⟨s, I2, hs, ⟨(g .r8 (by simp)).trans hr.r8, (g .r15 (by simp)).trans hr.r15, (g .rbx (by simp)).trans hr.rbx, (g .rax (by simp)).trans hr.rax, (g .rcx (by simp)).trans hr.rcx, (g .r14 (by simp)).trans hr.r14⟩,
        (K2.regs .rbp (by simp)).trans b1, K2.fw (K1.fw hv), by rw [slotsUpto_succ, h0, (slotW_true_iff _ _).mpr hz]; rfl⟩)
  induction n with
  | zero =>
    intro s st hn hI hr hv h0
    have e : s + 1 = 64 := by omega
    refine key (by omega) hI hr hv h0 fun st' hI' _ hv' h0' h13 hbp ↦ .done _ (.inl ⟨?_, h13, hbp, hv', by rw [← e]; exact h0'⟩)
    rwa [ite_eq_left e] at hI'
  | succ n ih =>
    intro s st hn hI hr hv h0
    refine key (by omega) hI hr hv h0 fun st' hI' hr' hv' h0' _ _ ↦ ih (by omega) ?_ hr' hv' h0'
    rwa [ite_eq_right (by omega)] at hI'

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.first_scan
