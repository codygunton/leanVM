module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.ScanFirst
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Realloc
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.ScanFirst
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# The vector of the weighted slots (x86-64)

- `SlV`: the weighted slots below `i` in the block at `vP`, of `C` words;
- `At280`: the scan goes on at slot `i` with them; `At368`: all slots are scanned;
- `push_first`: from the first weighted slot, `malloc` makes the block of `4` words and the code writes the slot.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverAsm.Model.KeccakGkr (slotW slotsUpto slotsUpto_succ slotsUpto_zero)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **The weighted slots below `i`** at `vP`, in a block of `C` words. -/
structure SlV (c : OCall) (vP : BitVec 64) (C i : Nat) (d : DataMem) : Prop where
  cap : C ∈ [4, 8, 16, 32, 64]
  le : (slotsUpto c.inputsT i).length ≤ C
  ne : slotsUpto c.inputsT i ≠ []
  vals : Arr 8 d vP (slotsUpto c.inputsT i).length fun j ↦ (slotsUpto c.inputsT i).getD j 0

/-- The empty vector of groups. -/
abbrev noGrp : List (Nat × BitVec 64) := [(104, 0), (112, 8), (120, 0)]

/-- **The scan at slot `i`**, with a weighted slot below (directive `280`). -/
structure At280 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP vP : BitVec 64) (C i : Nat) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines [(vP, 8 * C)] inP σc 280 st
  lt : i < 64
  v : SlV c vP C i st.data.dmem
  r8 : reg st.data .r8 = vP
  r9 : reg st.data .r9 = inP + BitVec.ofNat 64 40
  r10 : reg st.data .r10 = c.l + BitVec.ofNat 64 272
  r11 : reg st.data .r11 = BitVec.ofNat 64 1152921504606846975
  r12 : reg st.data .r12 = BitVec.ofNat 64 (slotsUpto c.inputsT i).length
  r14 : reg st.data .r14 = BitVec.ofNat 64 1
  r15 : reg st.data .r15 = BitVec.ofNat 64 4096
  rbx : reg st.data .rbx = BitVec.ofNat 64 64
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  ws : FWs c st.data.dmem ([(56, vP), (64, BitVec.ofNat 64 C)] ++ noGrp)

/-- **All slots are scanned**, and one has a weight (directive `368`). -/
structure At368 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP vP : BitVec 64) (C : Nat) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines [(vP, 8 * C)] inP σc 368 st
  v : SlV c vP C 64 st.data.dmem
  r12 : reg st.data .r12 = BitVec.ofNat 64 (slotsUpto c.inputsT 64).length
  ws : FWs c st.data.dmem ([(80, vP), (32, BitVec.ofNat 64 C)] ++ noGrp)

/-- At `malloc`. -/
def toMal : To where
  stop := .call "malloc" 254
  rsp := 8
  regs := (.rdi, .lit 32) :: (.r13, .reg .r8) :: same [.r14, .r15, .rbx, .rbp]

/-- After the first push: done; the scan goes on. -/
def toPu1 : To where
  stop := .at 368
  regs := [(.r12, .lit 1)]
  words := [(0, 80, .ptr 1 0), (0, 32, .lit 4), (1, 0, .reg .r14)]
  fr := [(32, 40), (80, 88)]
  hp := [(1, [(0, 8)])]
  conds := [(.not (.cmp .ult .W64 (.reg .rbp) (.reg .rbx)), true)]

def toPu2 : To where
  stop := .at 280
  regs := [(.r12, .lit 1), (.r8, .ptr 1 0), (.r14, .lit 1), (.r11, .lit 1152921504606846975), (.r10, .ptr 0 272), (.r9, .bin .add .W64 (.lit 40) (.reg .r13)), (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r15, .reg .r15)]
  words := [(0, 56, .ptr 1 0), (0, 64, .lit 4), (1, 0, .reg .r14)]
  fr := [(56, 72)]
  hp := [(1, [(0, 8)])]
  conds := [(.not (.cmp .ult .W64 (.reg .rbp) (.reg .rbx)), false)]

/-- The leaf of a null block, which does not occur. -/
def toNull : To where
  stop := .call hErrL 3752
  rsp := 8
  conds := [(.cmp .eq .W64 (.bin .and .W64 (.ptr 1 0) (.ptr 1 0)) (.lit 0), true)]

abbrev puS : SState := vS [32] [] ((.rsp, .ptr 0 16) :: [(.rax, .ptr 1 0)]) [] [] []

end

public section

theorem callMal : (253, some "malloc@GOTPCREL") ∈ callsIn code 0 code.length := by decide +kernel

sym_walk kMal := run code jumpTargets [] 250 (vS [8] [1] ((.rsp, .ptr 0 16) :: []) [⟨1, 0, 8, .label "malloc"⟩] [] [(.label "malloc@GOTPCREL", 1, 0)])
theorem okMal : ∃ lv, run code jumpTargets [] 250 (vS [8] [1] ((.rsp, .ptr 0 16) :: []) [⟨1, 0, 8, .label "malloc"⟩] [] [(.label "malloc@GOTPCREL", 1, 0)]) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toMal].any (·.ok lf)) = true :=
  ⟨_, kMal, by heavy_decide⟩

sym_walk kMalE := run code jumpTargets [] 254 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] [])
theorem okMalE : ∃ lv, run code jumpTargets [] 254 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 3752 8].any (·.ok lf)) = true := ⟨_, kMalE, by heavy_decide⟩

sym_walk kPu := run code jumpTargets [280, 368] 254 puS
theorem okPu : ∃ lv, run code jumpTargets [280, 368] 254 puS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toNull, toPu1, toPu2].any (·.ok lf)) = true := ⟨_, kPu, by heavy_decide⟩

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {inP : BitVec 64} {σc : RtState} {st : MachineState} {S s : Nat}

/-- **The first weighted slot is pushed.** -/
theorem push_first (L : Lib c S) (hp : Placed code k) (he : OEntry c) (H : At250 k c lines inP s σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ vP σ, At368 k c lines inP vP 4 σ st' ∨ At280 k c lines inP vP 4 (s + 1) σ st') st := by
  have hI := H.in_
  have g := hI.at_.got he (f := "malloc") (by decide)
  refine hI.at_.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 254)).toBitVec (known := []) okMal ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial
    ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he hI.at_ (ours0 rfl) (l := "malloc") (j := 254) rfl rfl
  have hws : FWs c st1.data.dmem (inWs c inP) := W1.fwKeep hI.ws
  have hv1 : FWs c st1.data.dmem noGrp := W1.fwKeep H.vec
  have hb1 : BlSame [inB inP] st.data.dmem st1.data.dmem := W1.blocks he hI.at_.run (fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp) fun _ _ _ _ ↦ heap0 rfl
  refine H1.malloc L hp he W1.reach (n := 32) (by rw [W1.regs (.rdi, .lit 32) (by simp [toMal])]; rfl) (by decide) callMal (v := 8) (by decide) okMalE fun st2 σ2 H2 hne K2 hborn hbl hre2 ↦ ?_
  have hpB : (reg st2.data .rax, 32) ∈ (reg st2.data .rax, 32) :: ([] ++ inB inP :: c.mv.taken) := List.mem_cons_self ..
  have hsv : ∀ r ∈ [Reg64.r14, .r15, .rbx, .rbp], calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr hc ↦ (K2.regs r hc).trans ((W1.regs (r, .reg r) (by
    simp only [toMal, List.mem_cons, same, List.mem_map]; exact .inr (.inr ⟨r, by simpa using hr, rfl⟩))).trans rfl)
  have h13 : reg st2.data .r13 = inP := (K2.regs .r13 rfl).trans ((W1.regs (.r13, .reg .r8) (by simp [toMal])).trans H.rg.r8)
  have hbp := (hsv .rbp (by simp) rfl).trans H.rbp
  have hbx := (hsv .rbx (by simp) rfl).trans H.rg.rbx
  have hOurs : ∀ (T : To), T.hp = [(1, [(0, 8)])] → ∀ q, T.Heap (VEnv st2.data c.dc [(reg st2.data .rax, 32)] [] (fun _ ↦ 0) (Host.addrOf (k + 3752)).toBitVec) q → Ours c ((reg st2.data .rax, 32) :: ([] ++ inB inP :: c.mv.taken)) q :=
    fun T hT q hq ↦ .inr ⟨_, hpB, heap1 hT (b := reg st2.data .rax) (n := 32) rfl hq⟩
  have hcmp : ∀ b, (SBool.not (.cmp .ult .W64 (.reg .rbp) (.reg .rbx))).eval (VEnv st2.data c.dc [(reg st2.data .rax, 32)] [] (fun _ ↦ 0) (Host.addrOf (k + 3752)).toBitVec) = b → b = !decide (s + 1 < 64) := fun b h ↦ by
    have h : (!CmpOp.apply .ult .W64 (reg st2.data .rbp) (reg st2.data .rbx)) = b := h
    rw [hbp, hbx] at h
    rw [← h]
    have := H.lt
    congr 1
    simp only [CmpOp.apply, low_W64]
    show BitVec.ult (n := 64) _ _ = _
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)]
  -- What both ends have.
  have fin : ∀ (T : To) st3, T.hp = [(1, [(0, 8)])] → (1, 0, Sym.reg .r14) ∈ T.words → Went k c lines ((reg st2.data .rax, 32) :: ([] ++ inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σ2
      (VEnv st2.data c.dc [(reg st2.data .rax, 32)] [] (fun _ ↦ 0) (Host.addrOf (k + 3752)).toBitVec) T st2 st3 →
      EsF st3.data.dmem inP 4096 (fun i ↦ c.inputsT.getD i 0) ∧ SlV c (reg st2.data .rax) 4 (s + 1) st3.data.dmem ∧ BlSame c.mv.taken c.m0.dmem st3.data.dmem := fun T st3 hT hw W ↦ by
    have hb3 : BlSame [inB inP] st2.data.dmem st3.data.dmem := W.blocks he H2.run (fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp) fun b hb q hq hq' ↦ by
      rw [List.mem_singleton.mp hb] at hq
      exact H2.run.head_off he (b' := inB inP) (by simp) hq (heap1 hT (b := reg st2.data .rax) (n := 32) rfl hq')
    refine ⟨EsF.same (m := 98304) hI.ins ((hb1.trans (hbl.sub fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp)).trans hb3) (List.mem_singleton_self _) (show 24 * 4096 ≤ 98304 by decide), ⟨by simp, by rw [H.slots]; exact (by decide : 1 ≤ 4), by rw [H.slots]; simp, ?_⟩,
      hI.held.trans (((W1.blocks he hI.at_.run (fun b hb ↦ List.mem_cons_of_mem _ hb) fun _ _ _ _ ↦ heap0 rfl).trans (hbl.sub fun b hb ↦ List.mem_cons_of_mem _ hb)).trans
        (W.blocks he H2.run (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) fun b hb q hq hq' ↦ H2.run.head_off he (b' := b) (List.mem_cons_of_mem _ hb) hq (heap1 hT (b := reg st2.data .rax) (n := 32) rfl hq')))⟩
    rw [H.slots]
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    have h := W.words _ hw
    have e : (Sym.reg .r14).eval (VEnv st2.data c.dc [(reg st2.data .rax, 32)] [] (fun _ ↦ 0) (Host.addrOf (k + 3752)).toBitVec) = BitVec.ofNat 64 s := (hsv .r14 (by simp) rfl).trans H.rg.r14
    rw [show (1, 0, Sym.reg .r14).2.2 = Sym.reg .r14 from rfl, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := H.lt; omega)] at h
    exact h
  refine H2.go hp he [(reg st2.data .rax, 32)] [] (fun _ ↦ 0) (Host.addrOf (k + 3752)).toBitVec (known := [(.rax, .ptr 1 0)]) okPu ⟨rfl, trivial⟩ ⟨H2.run.block_reg he hpB, trivial⟩ (ap_one _ _) ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial trivial
    ⟨rfl, trivial, trivial, trivial⟩ ⟨ours0 rfl, hOurs _ rfl, hOurs _ rfl, trivial⟩ ⟨fun st3 W _ ↦ ?_, fun st3 W _ ↦ ?_, fun st3 W _ ↦ ?_, trivial⟩
  · exfalso
    have h := W.conds _ (List.mem_singleton_self _)
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .rax + BitVec.ofInt 64 0) (reg st2.data .rax + BitVec.ofInt 64 0)) 0 = true := h
    rw [and_self_ap, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at h
    exact hne h
  · have H3 := W.at he H2 (hOurs _ rfl) (.inl rfl) rfl
    have h64 : s + 1 = 64 := by have := hcmp _ (W.conds _ (List.mem_singleton_self _)); have h0 := H.lt; simp at this; omega
    obtain ⟨e1, e2, e3⟩ := fin _ st3 rfl (by simp [toPu1]) W
    have hw := W.fws [(80, .ptr 1 0, reg st2.data .rax), (32, .lit 4, BitVec.ofNat 64 4)] (by simp [toPu1]) ⟨BitVec.add_zero _, rfl, trivial⟩
    rw [h64] at e2
    refine .done _ (.inl ⟨_, σ2, .inl ⟨⟨H3, W.fwKeep (hws.keep K2.lst (offW_of rfl)), e1, hI.al, e3⟩, e2, ?_, hw.append (W.fwKeep (hv1.keep K2.lst (offW_of rfl)))⟩⟩)
    have hs64 : slotsUpto c.inputsT 64 = [s] := by have := H.slots; rwa [h64] at this
    rw [hs64]
    exact W.regs (.r12, .lit 1) (by simp [toPu1])
  · have H3 := W.at he H2 (hOurs _ rfl) (.inl rfl) rfl
    have h64 : s + 1 < 64 := by have := hcmp _ (W.conds _ (List.mem_singleton_self _)); simpa using this
    obtain ⟨e1, e2, e3⟩ := fin _ st3 rfl (by simp [toPu2]) W
    have hw := W.fws [(56, .ptr 1 0, reg st2.data .rax), (64, .lit 4, BitVec.ofNat 64 4)] (by simp [toPu2]) ⟨BitVec.add_zero _, rfl, trivial⟩
    have rg : ∀ r v, (r, v) ∈ toPu2.regs → reg st3.data r = v.eval _ := fun r v h ↦ W.regs (r, v) h
    refine .done _ (.inl ⟨_, σ2, .inr ⟨⟨H3, W.fwKeep (hws.keep K2.lst (offW_of rfl)), e1, hI.al, e3⟩, h64, e2, (rg .r8 (.ptr 1 0) (by simp [toPu2])).trans (BitVec.add_zero _), ?_, rg .r10 (.ptr 0 272) (by simp [toPu2]),
      rg .r11 (.lit 1152921504606846975) (by simp [toPu2]), ?_, rg .r14 (.lit 1) (by simp [toPu2]), (rg .r15 (.reg .r15) (by simp [toPu2])).trans ((hsv .r15 (by simp) rfl).trans H.rg.r15),
      (rg .rbx (.reg .rbx) (by simp [toPu2])).trans hbx, (rg .rbp (.reg .rbp) (by simp [toPu2])).trans hbp, hw.append (W.fwKeep (hv1.keep K2.lst (offW_of rfl)))⟩⟩)
    · refine (rg .r9 (.bin .add .W64 (.lit 40) (.reg .r13)) (by simp [toPu2])).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (reg st2.data .r13) = _
      rw [h13]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · rw [H.slots]
      exact rg .r12 (.lit 1) (by simp [toPu2])

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.push_first
