module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.ScanPush
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.ScanPush
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# The scan after the first weighted slot (x86-64)

- `ScG`: what the scan keeps, at a directive; `At286`: before slot `i`'s weights; `At317`: slot `s` has a weight;
- `scan_slot`: from `286` over one slot; `push_next`: the slot is pushed, in place or after `realloc` has made the block twice as large;
- `scan_rest`: from directive `280` to `368`, where the block at `vP` has all weighted slots.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverAsm.Model.KeccakGkr (slotW slotsUpto slotsUpto_succ slotsUpto_zero slotW_false_iff slotW_true_iff slotsUpto_length_le)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The registers that the scan keeps. -/
abbrev scR : List Reg64 := [.r8, .r9, .r10, .r11, .r12, .r14, .r15, .rbx]

/-- **What the scan keeps** at directive `j`, with the weighted slots below `i`. -/
structure ScG [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP vP : BitVec 64) (C i j : Nat) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines [(vP, 8 * C)] inP σc j st
  v : SlV c vP C i st.data.dmem
  r8 : reg st.data .r8 = vP
  r9 : reg st.data .r9 = inP + BitVec.ofNat 64 40
  r10 : reg st.data .r10 = c.l + BitVec.ofNat 64 272
  r11 : reg st.data .r11 = BitVec.ofNat 64 1152921504606846975
  r12 : reg st.data .r12 = BitVec.ofNat 64 (slotsUpto c.inputsT i).length
  r14 : reg st.data .r14 = BitVec.ofNat 64 1
  r15 : reg st.data .r15 = BitVec.ofNat 64 4096
  rbx : reg st.data .rbx = BitVec.ofNat 64 64
  ws : FWs c st.data.dmem ([(56, vP), (64, BitVec.ofNat 64 C)] ++ noGrp)

/-- **Before slot `i`'s weights** (directive `286`). -/
structure At286 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP vP : BitVec 64) (C i : Nat) (σc : RtState) (st : MachineState) : Prop where
  g : ScG k c lines inP vP C i 286 σc st
  lt : i < 64
  rcx : reg st.data .rcx = inP + BitVec.ofNat 64 (1536 * i + 40)
  r13 : reg st.data .r13 = BitVec.ofNat 64 i

/-- **Slot `s` has a weight** (directive `317`). -/
structure At317 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP vP : BitVec 64) (C s : Nat) (σc : RtState) (st : MachineState) : Prop where
  g : ScG k c lines inP vP C s 317 σc st
  lt : s < 64
  rbp : reg st.data .rbp = BitVec.ofNat 64 (s + 1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 s
  w : slotW c.inputsT s = true

/-- From `280` to the loop over the slots. -/
def toHd : To where
  stop := .at 286
  regs := (.rcx, .bin .add .W64 (.reg .r9) (.bin .shl .W64 (.bin .add .W64 (.var 0) (.bin .mul .W64 (.var 0) (.lit 2))) (.lit 9))) :: (.r13, .var 0) :: same scR

/-- To the loop over the slot's weights. -/
def toRowB : To where
  stop := .at 297
  regs := (.rbp, .bin .add .W64 (.var 0) (.lit 1)) :: (.rdx, .lit 0) :: (.r13, .var 0) :: (.r15, .lit 4096) :: same [.r8, .r9, .r10, .r11, .r12, .r14, .rbx, .rcx]

/-- Where a slice would be out of range. -/
abbrev sl6 : Sym := .bin .shl .W64 (.var 0) (.lit 6)
def toSl1 : To := toSlice 3222 [(.cmp .ult .W64 (.lit 4096) sl6, true)]
def toSl2 : To := toSlice 3222 [(.or (.cmp .ult .W64 (.bin .sub .W64 (.lit 4096) sl6) (.lit 63)) (.cmp .eq .W64 (.bin .sub .W64 (.lit 4096) sl6) (.lit 63)), true)]

/-- After a slot without a weight: the next slot; the last. -/
def toNx1 : To where
  stop := .at 286
  regs := (.rcx, .bin .add .W64 (.lit 1536) (.reg .rcx)) :: (.r13, .reg .rbp) :: same scR
  conds := [(.not (.cmp .eq .W64 (.reg .rbp) (.reg .rbx)), true)]

def toNx2 : To where
  stop := .at 368
  regs := same [.r12]
  words := [(0, 32, .var 1), (0, 80, .var 2)]
  fr := [(32, 40), (80, 88)]
  conds := [(.not (.cmp .eq .W64 (.reg .rbp) (.reg .rbx)), false)]

/-- Is the block full? -/
def toFull (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := (.rdx, .var 1) :: (.r13, .reg .r13) :: (.rbp, .reg .rbp) :: same scR
  conds := [(.not (.cmp .eq .W64 (.reg .r12) (.var 1)), b)]

/-- After a push in place. -/
def toIn (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := (.r12, .bin .add .W64 (.reg .r12) (.lit 1)) :: (.r8, .var 2) :: same [.r9, .r10, .r11, .r14, .r15, .rbx, .rbp]
  words := [(1, 0, .reg .r13), (0, 32, .reg .rdx), (0, 80, .var 2)]
  fr := [(32, 40), (80, 88)]
  hp := [(1, [(0, 8)])]
  conds := [(.not (.cmp .ult .W64 (.reg .rbp) (.reg .rbx)), b)]

/-- At `realloc`, for twice the capacity `C`. -/
def toReal (C : Nat) : To where
  stop := .call "realloc" 338
  rsp := 8
  regs := (.rdi, .var 2) :: (.rsi, .lit (16 * C)) :: same [.r12, .r13, .r15, .rbx, .rbp]
  words := [(0, 32, .lit (2 * C)), (0, 144, .reg .r9), (0, 152, .lit 1152921504606846975)]
  fr := [(32, 40), (144, 160)]

/-- After a push into the new block. -/
def toRe (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := (.r12, .bin .add .W64 (.reg .r12) (.lit 1)) :: (.r8, .var 2) :: (.r14, .lit 1) :: (.r9, .var 3) :: (.r10, .ptr 0 272) :: (.r11, .var 4) :: same [.r15, .rbx, .rbp]
  words := [(1, 0, .reg .r13), (0, 56, .var 2), (0, 64, .var 1), (0, 80, .var 2)]
  fr := [(56, 72), (80, 88)]
  hp := [(1, [(0, 8)])]
  conds := [(.cmp .ult .W64 (.reg .rbp) (.reg .rbx), b)]

/-- The leaf of a null block, which does not occur. -/
def toNullR : To where
  stop := .call hErrL 420
  rsp := 8
  fr := [(0, 840)]
  conds := [(.not (.cmp .eq .W64 (.bin .and .W64 (.var 2) (.var 2)) (.lit 0)), false)]

/-- The place `r8 + 8 r12` of the next slot, by either order. -/
abbrev puAl : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 2) (.bin .mul .W64 (.reg .r12) (.lit 8)), 1, 0), (.bin .add .W64 (.bin .mul .W64 (.reg .r12) (.lit 8)) (.var 2), 1, 0)]

/-- The walk to `realloc`, from the capacity `C`. -/
abbrev reS (C : Nat) : SState := vS [8] [1] [(.rsp, .ptr 0 16), (.rdx, .lit C), (.r14, .lit 1), (.r11, .lit 1152921504606846975)] [⟨0, 56, 8, .var 2⟩, ⟨1, 0, 8, .label "realloc"⟩] [] [(.label "realloc@GOTPCREL", 1, 0)]
def ReW (C : Nat) : Prop := ∃ lv, run code jumpTargets [343] 321 (reS C) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toReal C].any (·.ok lf)) = true

end

public section

sym_walk kHd := run code jumpTargets [286] 280 (gS0 [] [] [(.rbp, .var 0)] [])
theorem okHd : ∃ lv, run code jumpTargets [286] 280 (gS0 [] [] [(.rbp, .var 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toHd].any (·.ok lf)) = true := ⟨_, kHd, by heavy_decide⟩

sym_walk kRb := run code jumpTargets [297] 286 (vS [] [] [(.rsp, .ptr 0 16), (.r13, .var 0), (.r15, .lit 4096)] [])
theorem okRb : ∃ lv, run code jumpTargets [297] 286 (vS [] [] [(.rsp, .ptr 0 16), (.r13, .var 0), (.r15, .lit 4096)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSl1, toSl2, toRowB].any (·.ok lf)) = true := ⟨_, kRb, by heavy_decide⟩

sym_walk kNx := run code jumpTargets [286, 368] 310 (gS0 [] [] [] [⟨0, 64, 8, .var 1⟩, ⟨0, 56, 8, .var 2⟩])
theorem okNx : ∃ lv, run code jumpTargets [286, 368] 310 (gS0 [] [] [] [⟨0, 64, 8, .var 1⟩, ⟨0, 56, 8, .var 2⟩]) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toNx1, toNx2].any (·.ok lf)) = true := ⟨_, kNx, by heavy_decide⟩

sym_walk kFu := run code jumpTargets [272, 321] 317 (gS0 [] [] [] [⟨0, 64, 8, .var 1⟩])
theorem okFu : ∃ lv, run code jumpTargets [272, 321] 317 (gS0 [] [] [] [⟨0, 64, 8, .var 1⟩]) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toFull 272 true, toFull 321 false].any (·.ok lf)) = true := ⟨_, kFu, by heavy_decide⟩

sym_walk kIn := run code jumpTargets [280, 368] 272 (gS0 [8] [] [(.r8, .var 2)] [⟨0, 56, 8, .var 2⟩] puAl)
theorem okIn : ∃ lv, run code jumpTargets [280, 368] 272 (gS0 [8] [] [(.r8, .var 2)] [⟨0, 56, 8, .var 2⟩] puAl) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toIn 280 false, toIn 368 true].any (·.ok lf)) = true := ⟨_, kIn, by heavy_decide⟩

sym_walk kR4 := run code jumpTargets [343] 321 (reS 4)
sym_walk kR8 := run code jumpTargets [343] 321 (reS 8)
sym_walk kR16 := run code jumpTargets [343] 321 (reS 16)
sym_walk kR32 := run code jumpTargets [343] 321 (reS 32)
theorem okR4 : ReW 4 := ⟨_, kR4, by heavy_decide⟩
theorem okR8 : ReW 8 := ⟨_, kR8, by heavy_decide⟩
theorem okR16 : ReW 16 := ⟨_, kR16, by heavy_decide⟩
theorem okR32 : ReW 32 := ⟨_, kR32, by heavy_decide⟩

sym_walk kRr := run code jumpTargets [280, 368] 338 (vS [8] [] [(.rsp, .ptr 0 16), (.rax, .var 2)] [⟨0, 32, 8, .var 1⟩, ⟨0, 144, 8, .var 3⟩, ⟨0, 152, 8, .var 4⟩] [] puAl)
theorem okRr : ∃ lv, run code jumpTargets [280, 368] 338 (vS [8] [] [(.rsp, .ptr 0 16), (.rax, .var 2)] [⟨0, 32, 8, .var 1⟩, ⟨0, 144, 8, .var 3⟩, ⟨0, 152, 8, .var 4⟩] [] puAl) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toNullR, toRe 280 true, toRe 368 false].any (·.ok lf)) = true := ⟨_, kRr, by heavy_decide⟩

sym_walk kReE := run code jumpTargets [] 338 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] [])
theorem okReE : ∃ lv, run code jumpTargets [] 338 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 420 8].any (·.ok lf)) = true := ⟨_, kReE, by heavy_decide⟩

theorem callRe : (337, some "realloc@GOTPCREL") ∈ callsIn code 0 code.length := by decide +kernel

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {inP vP : BitVec 64} {σc : RtState} {st st' : MachineState} {S C s i j : Nat}

omit [Host] in
/-- The weighted slots stay where the block does. -/
theorem SlV.same {d d' : DataMem} (h : SlV c vP C i d) (hb : BlSame [(vP, 8 * C)] d d') : SlV c vP C i d' :=
  ⟨h.cap, h.le, h.ne, h.vals.agree fun j hj ↦ hb _ (List.mem_singleton_self _) _ (inRange_of_lt _ (by have := h.le; show j < 8 * C; omega))⟩

omit [Host] in
theorem cap_lt {C : Nat} (h : C ∈ [4, 8, 16, 32, 64]) : 0 < 8 * C ∧ C ≤ 64 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- **Across a stretch that writes nothing.** -/
theorem ScG.keep (he : OEntry c) (h : ScG k c lines inP vP C i j σc st) {rs : List Reg64} {j' : Nat} (K : Ke c rs [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st') (hr : ∀ r ∈ scR, r ∈ rs)
    (H : AtL k c lines ([(vP, 8 * C)] ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc j' st') : ScG k c lines inP vP C i j' σc st' where
  in_ := h.in_.keep he K H fun _ _ _ _ ↦ ⟨id, id⟩
  v := h.v.same (K.blk he h.in_.at_.run (fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp) fun _ _ _ _ ↦ ⟨id, id⟩)
  r8 := (K.regs .r8 (hr _ (by simp))).trans h.r8
  r9 := (K.regs .r9 (hr _ (by simp))).trans h.r9
  r10 := (K.regs .r10 (hr _ (by simp))).trans h.r10
  r11 := (K.regs .r11 (hr _ (by simp))).trans h.r11
  r12 := (K.regs .r12 (hr _ (by simp))).trans h.r12
  r14 := (K.regs .r14 (hr _ (by simp))).trans h.r14
  r15 := (K.regs .r15 (hr _ (by simp))).trans h.r15
  rbx := (K.regs .rbx (hr _ (by simp))).trans h.rbx
  ws := K.fw h.ws

/-- **To the loop over the slots.** -/
theorem to_286 (hp : Placed code k) (he : OEntry c) (H : At280 k c lines inP vP C i σc st) : Eventually (step1 Host.exe) (At286 k c lines inP vP C i σc) st := by
  have hi := H.lt
  refine H.in_.at_.goW hp he [] (fun _ ↦ BitVec.ofNat 64 i) okHd trivial rfl trivial (ap_ro (by simp)) ⟨H.rbp, trivial⟩ trivial trivial trivial trivial trivial ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩
    ⟨fun st1 H1 W ↦ .done _ ⟨ScG.keep (j := 280) he ⟨H.in_, H.v, H.r8, H.r9, H.r10, H.r11, H.r12, H.r14, H.r15, H.rbx, H.ws⟩ (W.kf fun r hr ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hr))) (fun _ h ↦ h) H1, hi, ?_,
      W.regs (.r13, .var 0) (by simp [toHd])⟩, trivial⟩
  refine (W.regs _ (List.mem_cons_self ..)).trans ?_
  show BinOp.apply .add .W64 (reg st.data .r9) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 9)) = _
  rw [(by decide +kernel : ∀ i < 64, BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 9) = BitVec.ofNat 64 (1536 * i)) i hi, H.r9, addp_apply,
    Nat.add_comm]

/-- **One slot of the scan.** -/
theorem scan_slot (hp : Placed code k) (he : OEntry c) (H : At286 k c lines inP vP C s σc st) :
    Eventually (step1 Host.exe) (fun st' ↦ At286 k c lines inP vP C (s + 1) σc st' ∨ At368 k c lines inP vP C σc st' ∨ At317 k c lines inP vP C s σc st') st := by
  have hs := H.lt
  refine H.g.in_.at_.go hp he [] [] (fun _ ↦ BitVec.ofNat 64 s) (Host.addrOf (k + 3222)).toBitVec (known := [(.r13, .var 0), (.r15, .lit 4096)]) okRb trivial trivial (ap_ro (by simp)) ⟨H.r13, H.g.r15, trivial⟩ trivial trivial trivial trivial
    ⟨rfl, rfl, trivial, trivial⟩ ⟨(fun q h ↦ absurd h (heap0 rfl)), (fun q h ↦ absurd h (heap0 rfl)), (fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st1 W _ ↦ ?_, fun st1 W _ ↦ ?_, fun st1 W _ ↦ ?_, trivial⟩
  · exact absurd (W.conds _ (List.mem_singleton_self _)) ((by decide +kernel : ∀ s < 64, CmpOp.apply .ult .W64 (BitVec.ofNat 64 4096) (BinOp.apply .shl .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 6)) ≠ true) s hs)
  · exact absurd (W.conds _ (List.mem_singleton_self _)) ((by decide +kernel : ∀ s < 64, (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 4096) (BinOp.apply .shl .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 63) ||
      CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 4096) (BinOp.apply .shl .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 63)) ≠ true) s hs)
  have H1 := W.at he H.g.in_.at_ (fun q h ↦ absurd h (heap0 rfl)) (.inl rfl) rfl
  have h15 : reg st1.data .r15 = reg st.data .r15 := (W.regs (.r15, .lit 4096) (by simp [toRowB])).trans H.g.r15.symm
  have K1 : Ke c (.rcx :: scR) [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st1 := ⟨fun r hr ↦ by
    by_cases h : r = .r15
    · rw [h]; exact h15
    · exact W.regs (r, .reg r) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h | simp [toRowB, same]),
    (W.kf (rs := []) fun r hr ↦ absurd hr List.not_mem_nil).lst⟩
  have G1 := H.g.keep he K1 (fun r hr ↦ List.mem_cons_of_mem _ hr) H1
  have b1 : reg st1.data .rbp = BitVec.ofNat 64 (s + 1) := (W.regs (.rbp, .bin .add .W64 (.var 0) (.lit 1)) (by simp [toRowB])).trans (add_small s 1)
  have c1 : reg st1.data .r13 = BitVec.ofNat 64 s := W.regs (.r13, .var 0) (by simp [toRowB])
  have hsc : ∀ r ∈ scR, r ∈ rowK := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine row_scan hp he rowB (bl := [(vP, 8 * C)] ++ inB inP :: c.mv.taken) (by simp) (f := fun i ↦ c.inputsT.getD i 0) hs 32 (m := 0) rfl H1 G1.in_.ins ((K1.regs .rcx (by simp)).trans H.rcx)
    (W.regs (.rdx, .lit 0) (by simp [toRowB])) (fun i h ↦ absurd h (by omega)) (fun st2 H2 K2 hz ↦ ?_) fun st2 H2 K2 hz ↦ ?_
  · -- the slot has no weight
    have G2 := G1.keep he K2 hsc H2
    have hsl : slotsUpto c.inputsT (s + 1) = slotsUpto c.inputsT s := by rw [slotsUpto_succ, (slotW_false_iff _ _).mpr hz]; simp
    have b2 : reg st2.data .rbp = BitVec.ofNat 64 (s + 1) := (K2.regs .rbp (by simp)).trans b1
    have hc : ∀ b, (SBool.not (.cmp .eq .W64 (.reg .rbp) (.reg .rbx))).eval (VEnv st2.data c.dc [] [] (vals [0, BitVec.ofNat 64 C, vP])) = b → b = !decide (s + 1 = 64) := fun b h ↦ by
      have h : (!CmpOp.apply .eq .W64 (reg st2.data .rbp) (reg st2.data .rbx)) = b := h
      rw [b2, G2.rbx, cmp_eq_small (by omega) (by decide)] at h
      exact h.symm
    refine H2.goW hp he [] (vals [0, BitVec.ofNat 64 C, vP]) okNx trivial rfl trivial (ap_ro (by simp)) trivial ⟨by exact G2.ws.get 1 rfl, by exact G2.ws.get 0 rfl, trivial⟩ trivial trivial trivial trivial
      ⟨(fun q h ↦ absurd h (heap0 rfl)), (fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st3 H3 W3 ↦ .done _ (.inl ?_), fun st3 H3 W3 ↦ .done _ (.inr (.inl ?_)), trivial⟩
    · have h := hc _ (W3.conds _ (List.mem_singleton_self _))
      have G3 := G2.keep he (W3.kf (rs := scR) fun r hr ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hr))) (fun _ h ↦ h) H3
      refine ⟨⟨G3.in_, ⟨G3.v.cap, hsl ▸ G3.v.le, hsl ▸ G3.v.ne, hsl ▸ G3.v.vals⟩, G3.r8, G3.r9, G3.r10, G3.r11, hsl ▸ G3.r12, G3.r14, G3.r15, G3.rbx, G3.ws⟩, by simp at h; omega, ?_, (W3.regs (.r13, .reg .rbp) (by simp [toNx1])).trans b2⟩
      refine (W3.regs (.rcx, .bin .add .W64 (.lit 1536) (.reg .rcx)) (by simp [toNx1])).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 1536) (reg st2.data .rcx) = _
      rw [K2.regs .rcx (by simp), K1.regs .rcx (by simp), H.rcx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, Prove.add_add_ofNat]
      congr 2
    · have h := hc _ (W3.conds _ (List.mem_singleton_self _))
      have h64 : s + 1 = 64 := by simpa using h
      have K3 := W3.ke (rs := [.r12]) rfl (fun r hr ↦ List.mem_map_of_mem hr)
      have hb : BlSame [(vP, 8 * C)] st2.data.dmem st3.data.dmem := W3.blocks he H2.run (fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp) fun _ _ _ _ ↦ heap0 rfl
      have V3 := G2.v.same hb
      have e64 : slotsUpto c.inputsT 64 = slotsUpto c.inputsT s := h64 ▸ hsl
      refine ⟨G2.in_.keep he K3 H3 (fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩), ⟨V3.cap, e64 ▸ V3.le, e64 ▸ V3.ne, e64 ▸ V3.vals⟩, e64 ▸ (K3.regs .r12 (by simp)).trans G2.r12, ?_⟩
      exact (W3.fws [(80, .var 2, vP), (32, .var 1, BitVec.ofNat 64 C)] (by simp [toNx2]) ⟨rfl, rfl, trivial⟩).append (W3.fwKeep (G2.ws.sub fun p hp' ↦ List.mem_append_right _ hp'))
  · have G2 := G1.keep he K2 hsc H2
    exact .done _ (.inr (.inr ⟨G2, hs, (K2.regs .rbp (by simp)).trans b1, (K2.regs .r13 (by simp)).trans c1, (slotW_true_iff _ _).mpr hz⟩))

omit [Host] in
theorem reW {C : Nat} (h : C ∈ [4, 8, 16, 32]) : ReW C := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  exacts [okR4, okR8, okR16, okR32]

omit [Host] in
/-- The unsigned order of small numbers. -/
theorem cmp_ult_small {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64]
  show BitVec.ult (n := 64) _ _ = _
  rw [Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

omit [Host] in
/-- The bytes that `realloc` copied. -/
theorem copied {d d' : DataMem} {a b : BitVec 64} {N j : Nat} (h : BytesAt d' b (NativeRustcX64.bytesOf d a N)) (hj : j < N) (hm : (d.get? (a + BitVec.ofNat 64 j)).isSome) :
    d'.get? (b + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j) := by
  rw [h j (by simpa [NativeRustcX64.bytesOf] using hj)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
  rw [hv]
  rfl

omit [Host] in
/-- **Slot `s` is pushed**: the old words stay, and the next is `s`. -/
theorem SlV.push {d : DataMem} {p : BitVec 64} (hc : C ∈ [4, 8, 16, 32, 64]) (hl : (slotsUpto c.inputsT s).length + 1 ≤ C) (hw : slotW c.inputsT s = true) (hs : s < 2 ^ 64)
    (ho : Arr 8 d p (slotsUpto c.inputsT s).length fun j ↦ (slotsUpto c.inputsT s).getD j 0) (hn : WordAt d (p + BitVec.ofNat 64 (8 * (slotsUpto c.inputsT s).length) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 s).toNat) :
    SlV c p C (s + 1) d ∧ (slotsUpto c.inputsT (s + 1)).length = (slotsUpto c.inputsT s).length + 1 := by
  have e : slotsUpto c.inputsT (s + 1) = slotsUpto c.inputsT s ++ [s] := by rw [slotsUpto_succ, hw]; rfl
  refine ⟨⟨hc, by rw [e]; simpa using hl, by rw [e]; simp, ?_⟩, by rw [e]; simp⟩
  rw [e, List.length_append, List.length_singleton]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at hn
  refine Arr.push (Arr.congr ho fun i hi ↦ ?_) ?_ fun _ _ ↦ rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · simpa [List.getD_eq_getElem?_getD] using hn

/-- **Slot `s` is pushed**, in place or after `realloc`. -/
theorem push_next (L : Lib c S) (hre : ReallocSpec c.rt S) (hp : Placed code k) (he : OEntry c) (H : At317 k c lines inP vP C s σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ vP C σ, At368 k c lines inP vP C σ st' ∨ At280 k c lines inP vP C (s + 1) σ st') st := by
  have hs := H.lt
  have hlen := slotsUpto_length_le c.inputsT s
  generalize hn : (slotsUpto c.inputsT s).length = n at hlen
  have hC := cap_lt H.g.v.cap
  have hle := H.g.v.le
  rw [hn] at hle
  refine withReach (P := fun st' ↦ ScG k c lines inP vP C s (if n = C then 321 else 272) σc st' ∧ reg st'.data .rdx = BitVec.ofNat 64 C ∧ reg st'.data .r13 = BitVec.ofNat 64 s ∧ reg st'.data .rbp = BitVec.ofNat 64 (s + 1))
    (fun R hR ↦ H.g.in_.at_.goW hp he [] (fun _ ↦ BitVec.ofNat 64 C) okFu trivial rfl trivial (ap_ro (by simp)) trivial ⟨by exact H.g.ws.get 1 rfl, trivial⟩ trivial trivial trivial trivial
      ⟨(fun q h ↦ absurd h (heap0 rfl)), (fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ?_) ?_
  · have key : ∀ (j : Nat) (b : Bool) st1, AtL k c lines ([(vP, 8 * C)] ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc j st1 →
        Went k c lines ([(vP, 8 * C)] ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc (VEnv st.data c.dc [] [] fun _ ↦ BitVec.ofNat 64 C) (toFull j b) st st1 → j = (if b then 272 else 321) → Eventually (step1 Host.exe) R st1 := fun j b st1 H1 W hj ↦ by
      have h := W.conds _ (List.mem_singleton_self _)
      have h : (!CmpOp.apply .eq .W64 (reg st.data .r12) (BitVec.ofNat 64 C)) = b := h
      rw [H.g.r12, hn, cmp_eq_small (by omega) (by omega)] at h
      have G1 := H.g.keep he (W.kf (rs := scR) fun r hr ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hr)))) (fun _ h ↦ h) H1
      refine hR st1 ⟨?_, W.regs (.rdx, .var 1) (by simp [toFull]), (W.regs (.r13, .reg .r13) (by simp [toFull])).trans H.r13, (W.regs (.rbp, .reg .rbp) (by simp [toFull])).trans H.rbp⟩
      subst hj
      by_cases e : n = C <;> simp [e] at h ⊢ <;> subst h <;> exact G1
    exact ⟨fun st1 H1 W ↦ key 272 true st1 H1 W rfl, fun st1 H1 W ↦ key 321 false st1 H1 W rfl, trivial⟩
  rintro st1 ⟨G, hdx, h13, hbp⟩ hre1
  have hcmp : ∀ d : MachineData, reg d .rbp = BitVec.ofNat 64 (s + 1) → reg d .rbx = BitVec.ofNat 64 64 → CmpOp.apply .ult .W64 (reg d .rbp) (reg d .rbx) = decide (s + 1 < 64) := fun d h1 h2 ↦ by
    rw [h1, h2, cmp_ult_small (by omega) (by decide)]
  by_cases hfull : n = C
  · -- the block is full
    rw [ite_eq_left hfull] at G
    have hC4 : C ∈ [4, 8, 16, 32] := by
      have := G.v.cap
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
    have g := G.in_.at_.got he (f := "realloc") (by decide)
    refine G.in_.at_.go hp he [(gotAddr "realloc", 8)] [1] (vals [0, 0, vP]) (Host.addrOf (k + 338)).toBitVec (known := [(.rdx, .lit C), (.r14, .lit 1), (.r11, .lit 1152921504606846975)]) (reW hC4) ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp))
      ⟨hdx, G.r14, G.r11, trivial⟩ ⟨by exact G.ws.get 0 rfl, g.2, trivial⟩ trivial ⟨got_al "realloc" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st2 W2 _ ↦ ?_, trivial⟩
    have H2 := W2.call he G.in_.at_ (ours0 rfl) (l := "realloc") (j := 338) rfl rfl
    have hw2 := W2.fws [(32, .lit (2 * C), BitVec.ofNat 64 (2 * C)), (144, .reg .r9, inP + BitVec.ofNat 64 40), (152, .lit 1152921504606846975, BitVec.ofNat 64 1152921504606846975)] (by simp [toReal]) ⟨rfl, G.r9, rfl, trivial⟩
    have hk2 : ∀ r ∈ [Reg64.r12, .r13, .r15, .rbx, .rbp], reg st2.data r = reg st1.data r := fun r hr ↦ W2.regs (r, .reg r) (by
      simp only [toReal, List.mem_cons, same, List.mem_map]; exact .inr (.inr ⟨r, by simpa using hr, rfl⟩))
    refine H2.realloc hre L.fits hp he (hre1.trans W2.reach) (b := (vP, 8 * C)) (W2.regs (.rdi, .var 2) (by simp [toReal])) (by simp) (bl' := inB inP :: c.mv.taken) (List.sublist_cons_self ..)
      (fun hm ↦ ?_) (n := 8 * (2 * C)) (by rw [W2.regs (.rsi, .lit (16 * C)) (by simp [toReal]), show (Sym.lit (16 * C)).eval _ = BitVec.ofNat 64 (16 * C) from rfl, BitVec.toNat_ofNat]; omega) (by omega) callRe (v := 8) (by decide) okReE
      fun st3 σ3 H3 hne K3 _ hby hbl3 hre3 ↦ ?_
    · have h2 := H2.run.blApart
      have := (List.pairwise_cons.mp h2).1 _ hm
      have hr := H2.run.block_reg he (b := (vP, 8 * C)) (by simp)
      have h3 := hr.2.2.1
      unfold Apart at this
      unfold NoWrap at h3
      simp only at this h3
      omega
    have hb2 : BlSame [inB inP, (vP, 8 * C)] st1.data.dmem st2.data.dmem := W2.blocks he G.in_.at_.run (fun b hb ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> simp) fun _ _ _ _ ↦ heap0 rfl
    have V2 := G.v.same (hb2.sub (by simp))
    have hpB : (reg st3.data .rax, 8 * (2 * C)) ∈ (reg st3.data .rax, 8 * (2 * C)) :: (inB inP :: c.mv.taken) := List.mem_cons_self ..
    have hArr3 : Arr 8 st3.data.dmem (reg st3.data .rax) n fun j ↦ (slotsUpto c.inputsT s).getD j 0 := by
      have h := V2.vals
      rw [hn] at h
      refine h.move fun j hj ↦ copied hby (by rw [Nat.min_eq_left (by omega)]; show j < 8 * C; omega) ?_
      exact ((H2.run.block_reg he (b := (vP, 8 * C)) (by simp)).2.1 j (by show j < 8 * C; omega))
    have hk3 : ∀ r ∈ [Reg64.r12, .r13, .r15, .rbx, .rbp], reg st3.data r = reg st1.data r := fun r hr ↦ (K3.regs r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hk2 r hr)
    have hw3 := K3.fw hw2
    have e12 : reg st3.data .r12 = BitVec.ofNat 64 n := (hk3 .r12 (by simp)).trans (G.r12.trans (by rw [hn]))
    have hrS : Reg1 c.dc st3.data (reg st3.data .rax + BitVec.ofNat 64 (8 * n), 8) := (H3.run.block_reg he hpB).sub (by decide) (by show 8 * n + 8 ≤ 8 * (2 * C); omega)
    have hmul : BinOp.apply .mul .W64 (reg st3.data .r12) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * n) := by rw [e12, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
    have hOurs : ∀ (T : To), T.hp = [(1, [(0, 8)])] → ∀ q, T.Heap (VEnv st3.data c.dc [(reg st3.data .rax + BitVec.ofNat 64 (8 * n), 8)] [] (vals [0, BitVec.ofNat 64 (2 * C), reg st3.data .rax, inP + BitVec.ofNat 64 40, BitVec.ofNat 64 1152921504606846975]) (Host.addrOf (k + 420)).toBitVec) q →
        InRange (reg st3.data .rax) (8 * (2 * C)) q := fun T hT q hq ↦ inRange_sub (heap1 hT (b := reg st3.data .rax + BitVec.ofNat 64 (8 * n)) (n := 8) rfl hq) (by omega)
    have hws3 : FWs c st3.data.dmem (inWs c inP) := K3.fw (W2.fwKeep G.in_.ws)
    have hng3 : FWs c st3.data.dmem noGrp := K3.fw (W2.fwKeep (G.ws.sub fun p hp' ↦ List.mem_append_right _ hp'))
    have hin3 : EsF st3.data.dmem inP 4096 (fun i ↦ c.inputsT.getD i 0) := (G.in_.ins.same (m := 98304) hb2 (by simp) (by decide)).same (m := 98304) hbl3 (by simp) (by decide)
    have fin : ∀ (j : Nat) (b : Bool) st4, Went k c lines ((reg st3.data .rax, 8 * (2 * C)) :: (inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σ3
        (VEnv st3.data c.dc [(reg st3.data .rax + BitVec.ofNat 64 (8 * n), 8)] [] (vals [0, BitVec.ofNat 64 (2 * C), reg st3.data .rax, inP + BitVec.ofNat 64 40, BitVec.ofNat 64 1152921504606846975]) (Host.addrOf (k + 420)).toBitVec) (toRe j b) st3 st4 →
        InAt k c lines [(reg st3.data .rax, 8 * (2 * C))] inP σ3 j st4 ∧ SlV c (reg st3.data .rax) (2 * C) (s + 1) st4.data.dmem ∧ reg st4.data .r12 = BitVec.ofNat 64 (slotsUpto c.inputsT (s + 1)).length ∧
          FWs c st4.data.dmem ([(56, reg st3.data .rax), (64, BitVec.ofNat 64 (2 * C)), (80, reg st3.data .rax), (32, BitVec.ofNat 64 (2 * C))] ++ noGrp) ∧ b = decide (s + 1 < 64) := fun j b st4 W ↦ by
      have H4 := W.at he H3 (j := j) (fun q hq ↦ .inr ⟨_, hpB, hOurs _ rfl q hq⟩) (.inl rfl) rfl
      have hb4 : BlSame [inB inP] st3.data.dmem st4.data.dmem := W.blocks he H3.run (fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp) fun b hb q hq hq' ↦ by
        rw [List.mem_singleton.mp hb] at hq
        exact H3.run.head_off he (b' := inB inP) (by simp) hq (hOurs _ rfl q hq')
      have hV := SlV.push (c := c) (C := 2 * C) (s := s) (p := reg st3.data .rax) (d := st4.data.dmem) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC4 ⊢; omega) (by omega) H.w (by omega)
        (hn.symm ▸ hArr3.agree fun t ht ↦ W.off he H3.run hpB (Sub.refl _) rfl (r := 1) (o := 8 * n) (m := 8) rfl (by show 8 * n + 8 ≤ 8 * (2 * C); omega) (by show t < 8 * (2 * C); omega) (.inl ht)) (by
          have h := W.words (1, 0, .reg .r13) (by simp [toRe, same])
          rw [show (1, 0, Sym.reg .r13).2.2 = Sym.reg .r13 from rfl, show (Sym.reg .r13).eval _ = reg st3.data .r13 from rfl, hk3 .r13 (by simp), h13] at h
          rw [hn]; exact h)
      refine ⟨⟨H4, W.fwKeep hws3, hin3.same (m := 98304) hb4 (by simp) (by decide), G.in_.al,
        G.in_.held.trans (((W2.blocks he G.in_.at_.run (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) fun _ _ _ _ ↦ heap0 rfl).trans (hbl3.sub fun b hb ↦ List.mem_cons_of_mem _ hb)).trans
          (W.blocks he H3.run (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) fun b hb q hq hq' ↦ H3.run.head_off he (b' := b) (List.mem_cons_of_mem _ hb) hq (hOurs _ rfl q hq')))⟩, hV.1, ?_, ((W.fws [(56, .var 2, reg st3.data .rax), (64, .var 1, BitVec.ofNat 64 (2 * C)), (80, .var 2, reg st3.data .rax)] (by simp [toRe, same]) ⟨rfl, rfl, rfl, trivial⟩).append
        (W.fwKeep (hw3.sub (ws' := [(32, BitVec.ofNat 64 (2 * C))]) (by simp)))).append (W.fwKeep hng3), ?_⟩
      · rw [hV.2, hn]
        refine (W.regs (.r12, .bin .add .W64 (.reg .r12) (.lit 1)) (by simp [toRe, same])).trans ?_
        show BinOp.apply .add .W64 (reg st3.data .r12) (BitVec.ofNat 64 1) = _
        rw [e12, add_small]
      · have h := W.conds _ (List.mem_singleton_self _)
        exact h.symm.trans (hcmp st3.data ((hk3 .rbp (by simp)).trans hbp) ((hk3 .rbx (by simp)).trans G.rbx))
    refine H3.go hp he [(reg st3.data .rax + BitVec.ofNat 64 (8 * n), 8)] [] (vals [0, BitVec.ofNat 64 (2 * C), reg st3.data .rax, inP + BitVec.ofNat 64 40, BitVec.ofNat 64 1152921504606846975]) (Host.addrOf (k + 420)).toBitVec (known := [(.rax, .var 2)]) okRr
      ⟨rfl, trivial⟩ ⟨hrS, trivial⟩ (ap_one _ _) ⟨rfl, trivial⟩ ⟨by exact hw3.get 0 rfl, by exact hw3.get 1 rfl, by exact hw3.get 2 rfl, trivial⟩ trivial ⟨?_, ?_, trivial⟩ trivial ⟨rfl, trivial, trivial, trivial⟩
      ⟨ours0 rfl, (fun q hq ↦ .inr ⟨_, hpB, hOurs _ rfl q hq⟩), (fun q hq ↦ .inr ⟨_, hpB, hOurs _ rfl q hq⟩), trivial⟩ ⟨fun st4 W _ ↦ ?_, fun st4 W _ ↦ ?_, fun st4 W _ ↦ ?_, trivial⟩
    · show BinOp.apply .add .W64 (reg st3.data .rax) (BinOp.apply .mul .W64 (reg st3.data .r12) (BitVec.ofNat 64 8)) = reg st3.data .rax + BitVec.ofNat 64 (8 * n) + BitVec.ofInt 64 0
      rw [hmul, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (reg st3.data .r12) (BitVec.ofNat 64 8)) (reg st3.data .rax) = reg st3.data .rax + BitVec.ofNat 64 (8 * n) + BitVec.ofInt 64 0
      rw [hmul, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · exfalso
      have h := W.conds _ (List.mem_singleton_self _)
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st3.data .rax) (reg st3.data .rax)) 0) = false := h
      rw [and_self_ap] at h
      simp only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at h
      exact hne h
    · obtain ⟨a1, a2, a3, a4, a5⟩ := fin _ _ st4 W
      have rg : ∀ r v, (r, v) ∈ (toRe 280 true).regs → reg st4.data r = v.eval _ := fun r v h ↦ W.regs (r, v) h
      exact .done _ (.inl ⟨_, _, σ3, .inr ⟨a1, by simpa using a5.symm, a2, rg .r8 (.var 2) (by simp [toRe, same]), rg .r9 (.var 3) (by simp [toRe, same]), rg .r10 (.ptr 0 272) (by simp [toRe, same]), rg .r11 (.var 4) (by simp [toRe, same]), a3, rg .r14 (.lit 1) (by simp [toRe, same]),
        (rg .r15 (.reg .r15) (by simp [toRe, same])).trans ((hk3 _ (by simp)).trans G.r15), (rg .rbx (.reg .rbx) (by simp [toRe, same])).trans ((hk3 _ (by simp)).trans G.rbx), (rg .rbp (.reg .rbp) (by simp [toRe, same])).trans ((hk3 _ (by simp)).trans hbp),
        a4.sub (by simp)⟩⟩)
    · obtain ⟨a1, a2, a3, a4, a5⟩ := fin _ _ st4 W
      have h64 : s + 1 = 64 := by simp at a5; omega
      rw [h64] at a2 a3
      exact .done _ (.inl ⟨_, _, σ3, .inl ⟨a1, a2, a3, a4.sub (by simp)⟩⟩)
  · -- there is room
    rw [ite_eq_right hfull] at G
    have hpB : (vP, 8 * C) ∈ [(vP, 8 * C)] ++ inB inP :: c.mv.taken := by simp
    have e12 : reg st1.data .r12 = BitVec.ofNat 64 n := by rw [G.r12, hn]
    have hrS : Reg1 c.dc st1.data (vP + BitVec.ofNat 64 (8 * n), 8) := (G.in_.at_.run.block_reg he hpB).sub (by decide) (by show 8 * n + 8 ≤ 8 * C; omega)
    have hmul : BinOp.apply .mul .W64 (reg st1.data .r12) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * n) := by rw [e12, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
    have hOurs : ∀ (T : To), T.hp = [(1, [(0, 8)])] → ∀ q, T.Heap (VEnv st1.data c.dc [(vP + BitVec.ofNat 64 (8 * n), 8)] [] (vals [0, 0, vP])) q → InRange vP (8 * C) q :=
      fun T hT q hq ↦ inRange_sub (heap1 hT (b := vP + BitVec.ofNat 64 (8 * n)) (n := 8) rfl hq) (by omega)
    have fin : ∀ (j : Nat) (b : Bool) st4, AtL k c lines ([(vP, 8 * C)] ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc j st4 → Went k c lines ([(vP, 8 * C)] ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc
        (VEnv st1.data c.dc [(vP + BitVec.ofNat 64 (8 * n), 8)] [] (vals [0, 0, vP])) (toIn j b) st1 st4 →
        InAt k c lines [(vP, 8 * C)] inP σc j st4 ∧ SlV c vP C (s + 1) st4.data.dmem ∧ reg st4.data .r12 = BitVec.ofNat 64 (slotsUpto c.inputsT (s + 1)).length ∧
          FWs c st4.data.dmem ([(80, vP), (32, BitVec.ofNat 64 C)] ++ ([(56, vP), (64, BitVec.ofNat 64 C)] ++ noGrp)) ∧ b = !decide (s + 1 < 64) := fun j b st4 H4 W ↦ by
      have hb4 : BlSame [inB inP] st1.data.dmem st4.data.dmem := W.blocks he G.in_.at_.run (fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp) fun b hb q hq hq' ↦ by
        rw [List.mem_singleton.mp hb] at hq
        exact G.in_.at_.run.head_off he (b' := inB inP) (by simp) hq (hOurs _ rfl q hq')
      have hA := G.v.vals
      rw [hn] at hA
      have hV := SlV.push (c := c) (C := C) (s := s) (p := vP) (d := st4.data.dmem) G.v.cap (by omega) H.w (by omega)
        (hn.symm ▸ hA.agree fun t ht ↦ W.off he G.in_.at_.run hpB (Sub.refl _) rfl (r := 1) (o := 8 * n) (m := 8) rfl (by show 8 * n + 8 ≤ 8 * C; omega) (by show t < 8 * C; omega) (.inl ht)) (by
          have h := W.words (1, 0, .reg .r13) (by simp [toIn, same])
          rw [show (1, 0, Sym.reg .r13).2.2 = Sym.reg .r13 from rfl, show (Sym.reg .r13).eval _ = reg st1.data .r13 from rfl, h13] at h
          rw [hn]; exact h)
      refine ⟨⟨H4, W.fwKeep G.in_.ws, G.in_.ins.same (m := 98304) hb4 (by simp) (by decide), G.in_.al,
        G.in_.held.trans (W.blocks he G.in_.at_.run (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) fun b hb q hq hq' ↦ G.in_.at_.run.head_off he (b' := b) (List.mem_cons_of_mem _ hb) hq (hOurs _ rfl q hq'))⟩, hV.1, ?_, (W.fws [(80, .var 2, vP), (32, .reg .rdx, BitVec.ofNat 64 C)] (by simp [toIn, same]) ⟨rfl, hdx, trivial⟩).append (W.fwKeep G.ws), ?_⟩
      · rw [hV.2, hn]
        refine (W.regs (.r12, .bin .add .W64 (.reg .r12) (.lit 1)) (by simp [toIn, same])).trans ?_
        show BinOp.apply .add .W64 (reg st1.data .r12) (BitVec.ofNat 64 1) = _
        rw [e12, add_small]
      · have h := W.conds _ (List.mem_singleton_self _)
        exact h.symm.trans (congrArg (! ·) (hcmp st1.data hbp G.rbx))
    refine G.in_.at_.goW hp he [(vP + BitVec.ofNat 64 (8 * n), 8)] (vals [0, 0, vP]) okIn ⟨rfl, trivial⟩ rfl ⟨hrS, trivial⟩ (ap_one _ _) ⟨G.r8, trivial⟩ ⟨by exact G.ws.get 0 rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
      ⟨(fun q hq ↦ .inr ⟨_, hpB, hOurs _ rfl q hq⟩), (fun q hq ↦ .inr ⟨_, hpB, hOurs _ rfl q hq⟩), trivial⟩ ⟨fun st4 H4 W ↦ ?_, fun st4 H4 W ↦ ?_, trivial⟩
    · show BinOp.apply .add .W64 vP (BinOp.apply .mul .W64 (reg st1.data .r12) (BitVec.ofNat 64 8)) = vP + BitVec.ofNat 64 (8 * n) + BitVec.ofInt 64 0
      rw [hmul, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (reg st1.data .r12) (BitVec.ofNat 64 8)) vP = vP + BitVec.ofNat 64 (8 * n) + BitVec.ofInt 64 0
      rw [hmul, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · obtain ⟨a1, a2, a3, a4, a5⟩ := fin _ _ st4 H4 W
      have rg : ∀ r v, (r, v) ∈ (toIn 280 false).regs → reg st4.data r = v.eval _ := fun r v h ↦ W.regs (r, v) h
      exact .done _ (.inl ⟨_, _, σc, .inr ⟨a1, by simpa using a5.symm, a2, rg .r8 (.var 2) (by simp [toIn, same]), (rg .r9 (.reg .r9) (by simp [toIn, same])).trans G.r9, (rg .r10 (.reg .r10) (by simp [toIn, same])).trans G.r10, (rg .r11 (.reg .r11) (by simp [toIn, same])).trans G.r11, a3,
        (rg .r14 (.reg .r14) (by simp [toIn, same])).trans G.r14, (rg .r15 (.reg .r15) (by simp [toIn, same])).trans G.r15, (rg .rbx (.reg .rbx) (by simp [toIn, same])).trans G.rbx, (rg .rbp (.reg .rbp) (by simp [toIn, same])).trans hbp, a4.sub (by simp)⟩⟩)
    · obtain ⟨a1, a2, a3, a4, a5⟩ := fin _ _ st4 H4 W
      have h64 : s + 1 = 64 := by simp at a5; omega
      rw [h64] at a2 a3
      exact .done _ (.inl ⟨_, _, σc, .inl ⟨a1, a2, a3, a4.sub (by simp)⟩⟩)

/-- **The rest of the scan**: from slot `i`, all weighted slots are in the block. -/
theorem scan_rest (L : Lib c S) (hre : ReallocSpec c.rt S) (hp : Placed code k) (he : OEntry c) (n : Nat) : ∀ {i C : Nat} {vP : BitVec 64} {σc : RtState} {st : MachineState}, n + i = 64 → At286 k c lines inP vP C i σc st →
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ vP C σ, At368 k c lines inP vP C σ st') st := by
  induction n with
  | zero => intro i C vP σc st hn H; have := H.lt; omega
  | succ n ih =>
    intro i C vP σc st hn H
    refine bindR ((scan_slot hp he H).mono fun _ h ↦ .inl h) fun st1 h1 _ ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih (by omega) h1
    · exact .done _ (.inl ⟨_, _, _, h1⟩)
    · refine bindR (push_next L hre hp he h1) fun st2 ⟨vP', C', σ', h2⟩ _ ↦ ?_
      rcases h2 with h2 | h2
      · exact .done _ (.inl ⟨_, _, _, h2⟩)
      · exact bindR ((to_286 hp he h2).mono fun _ h ↦ .inl h) fun st3 h3 _ ↦ ih (by omega) h3

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.scan_rest
