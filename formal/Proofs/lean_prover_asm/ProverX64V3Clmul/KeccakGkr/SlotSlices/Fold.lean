module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Cols
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Tail
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColExec
import ProverAsm.Heavy

/-!
# `slot_slices`' task: the fold of the columns

`BitFold::fold_columns` of 32 columns, inlined, on the frame's columns: per limb the two halves' column loops and their transposes. The values are
`fold_group`'s (`FoldGroup.colStep`, `columnAcc`, `trByte`, `wb`); the accumulators here are YMM7 down to YMM0, the mask YMM14.
`fold_limbs`: the frame's word buffer holds the three limbs of the 64 sums (`WordsAt`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1 ProverX64V3Clmul.KeccakGkr.FoldGroup

@[expose] public section

/-- The register of accumulator `i`. -/
def accE (i : Nat) : RegMm := [.mm7, .mm6, .mm5, .mm4, .mm3, .mm2, .mm1, .mm0].getD i .mm0

def accsE : List RegMm := (List.range 8).map accE

/-- Accumulator `i` after a pass, symbolic. -/
def colE (i : Nat) : List Sym :=
  stepTwin (atomsL .mm14) (ldL 0 0) (fun t ↦ if t = 2 then ldL 1 (32 * (2 * i)) else ldL 1 (32 * (2 * i + 1))) (fun _ ↦ atomsL (accE i)) 1

/-- The start of a pass of the first half's loop, and of the second's: the column's 32 bytes, the tables' 512. -/
def foldS0 : SState := withAtoms (((initRo [0, 1] [32, 512]).withAlias (.bin .add .W64 (.reg .rsp) (.reg .rdx)) 0 (-3272)).withAlias (.reg .rcx) 1 480) (.mm14 :: accsE)
def foldS1 : SState := withAtoms (((initRo [0, 1] [32, 512]).withAlias (.reg .rdx) 0 0).withAlias (.bin .add .W64 (.reg .r13) (.reg .rcx)) 1 480) (.mm14 :: accsE)

/-- The start of a transpose: 256 bytes of the word buffer. -/
def trS (o : Nat) : SState := withAtoms ((initRo [] [256]).withAlias (.bin .add .W64 (.reg .rsp) (.reg .rax)) 0 (-(o : Int))) (.mm14 :: accsE)

/-- The bits that a transpose stores. -/
def trF (q b : Nat) : Bit := (.vreg (accE (b / 8)) (q / 8), 8 * (q % 8) + b % 8)

def headF : SState := withAtoms (init []) [.mm14]

end

public section

/-- The checks of a column loop's end state: it wrote nothing, advanced RCX and RDX, kept the other registers and the mask, and added a column. -/
@[expose] def foldEnd (S : SState) : Bool :=
  keepsR S [.rcx, .rdx] && writesWithin S [] && ((List.range 8).all fun i ↦ S.vreg (accE i) == some (colE i)) && S.vreg .mm14 == some (atomsL .mm14) &&
    S.reg .rcx == some (.bin .add .W64 (.lit 1536) (.reg .rcx)) && S.reg .rdx == some (.bin .add .W64 (.lit 64) (.reg .rdx))

/-- The check of a column loop's pass: back to its head `i` while `c`, then to `i'`. -/
@[expose] def foldOk (i i' : Nat) (c : SBool) : Option (List Leaf) → Bool
  | some [⟨[(c1, true)], S, .at a⟩, ⟨[(c2, false)], S', .at b⟩] => c1 == c && c2 == c && a == i && b == i' && foldEnd S && foldEnd S'
  | _ => false

/-- The conditions of the two loops. -/
@[expose] def cnd0 : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 64) (.reg .rdx)) (.lit 2048))
@[expose] def cnd1 : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 1536) (.reg .rcx)) (.lit 49152))

theorem fold0_ok : foldOk 202 259 cnd0 (run ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code jt [202, 259] 202 foldS0) = true := by heavy_decide
theorem fold1_ok : foldOk 309 366 cnd1 (run ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code jt [309, 366] 309 foldS1) = true := by heavy_decide

/-- The accumulators after `j` columns. -/
@[expose] def accN (nibs : Nat → Nat → Nat → UInt8) (cols : Nat → Nat → UInt8) (kk h j : Nat) : Nat → BitVec 256 :=
  forRange j (columnStep nibs cols kk h) fun _ ↦ 0

/-- The accumulators' registers. -/
@[expose] def AccAt (m : MachineData) (A : Nat → BitVec 256) : Prop := ∀ i < 8, m.zmms.get512 (accE i) = (A i).setWidth 512

/-- The nibbles' mask. -/
abbrev Mask14 (m : MachineData) : Prop := VLit m .mm14 (List.replicate 4 0x0f0f0f0f0f0f0f0f)

theorem mask_lane : ∀ j < 4, BitVec.ofNat 64 ((List.replicate 4 0x0f0f0f0f0f0f0f0f).getD j 0) = lane64 nibbleMask j := by decide +kernel

theorem mask14 {m : MachineData} (h : Mask14 m) : (m.zmms.get512 .mm14).setWidth 256 = nibbleMask := by
  refine ProverAsm.Lanes.eq_of_lane_eq 64 4 fun j hj ↦ ?_
  rw [← lane64_eq_lane, ← lane64_eq_lane]
  have e : lane64 ((m.zmms.get512 .mm14).setWidth 256) j = lane64 (m.zmms.get512 .mm14) j := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [lane64, hi, show 64 * j + i < 256 by omega]
  rw [e, h j (by omega)]
  exact mask_lane j hj

section
variable [Kraken.Labels]

theorem acc_vec {env : Env} {m : MachineData} (hz : env.zmms = m.zmms.get512) {r : RegMm} {A : BitVec 256} (h : m.zmms.get512 r = A.setWidth 512) :
    VecOk env (atomsL r) A :=
  vecOk_of_setWidth (y := m.zmms.get512 r) (by rw [h, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]) (hz ▸ vecOk_vreg r)

/-- **A pass adds a column.** -/
theorem acc_pass {env : Env} {S : SState} {m m' : MachineData} (hm : Match env S m') (hz : env.zmms = m.zmms.get512)
    (hS : ((List.range 8).all fun i ↦ S.vreg (accE i) == some (colE i)) = true) (h14 : Mask14 m) {nibs : Nat → Nat → Nat → UInt8} {cols : Nat → Nat → UInt8}
    {kk h j : Nat} (hacc : AccAt m (accN nibs cols kk h j)) (hcol : ∀ p < 32, env.mem0.get? (env.base 0 + BitVec.ofNat 64 p) = some (cols j (32 * h + p)))
    (htab : ∀ t < 16, ∀ p < 32, env.mem0.get? (env.base 1 + BitVec.ofNat 64 (32 * t + p)) = some (nibs (24 * j + 8 * kk + t / 2) (t % 2) p)) :
    AccAt m' (accN nibs cols kk h (j + 1)) := fun i hi ↦ by
  have hv := beq_iff_eq.1 (List.all_eq_true.1 hS i (List.mem_range.2 hi))
  rw [accN, forRange_succ, columnStep_apply _ _ _ _ _ _ hi]
  have hl : (colE i).length = 4 := by unfold colE stepTwin v4; simp [mkLanes]
  refine eq_setWidth_of_vecOk (by rw [hl]) (hm.vregs _ _ hv) (vecOk_stepTwin (i := 1) (vecOk_of_setWidth (mask14 h14) (hz ▸ vecOk_vreg .mm14))
    (vecOk_ldL fun p hp ↦ by rw [Nat.zero_add]; exact hcol p hp) ?_ ?_ (acc_vec hz (hacc i hi)))
  · refine vecOk_ldL (f := fun p ↦ nibs (24 * j + 8 * kk + i) 0 p) fun p hp ↦ ?_
    have := htab (2 * i) (by omega) p hp
    rwa [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega] at this
  · refine vecOk_ldL (f := fun p ↦ nibs (24 * j + 8 * kk + i) 1 p) fun p hp ↦ ?_
    have := htab (2 * i + 1) (by omega) p hp
    rwa [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega] at this

/-- **A transpose stores the accumulators.** -/
theorem tr_bytes {env : Env} {S : SState} {m m' : MachineData} (hm : Match env S m') (hz : env.zmms = m.zmms.get512) {a : BitVec 64}
    (hr : env.regions[0]? = some (a, 256)) (hS : wordsOk S.mem 0 256 trF = true) {A : Nat → BitVec 256} (hacc : AccAt m A) :
    ∀ o < 256, m'.dmem.get? (a + BitVec.ofNat 64 o) = some (trByte A o) := fun o ho ↦ by
  obtain ⟨y, hy, hb⟩ := written_bits hm hr (by decide) hS ho
  rw [hy]
  refine congrArg some (u8_ext fun b hb' ↦ ?_)
  rw [hb b hb', trF, show (8 * (o % 8) + b) / 8 = o % 8 by omega, show (8 * (o % 8) + b) % 8 = b by omega]
  have hv := acc_vec hz (hacc (o % 8) (Nat.mod_lt _ (by decide))) (o / 8 / 8) (by omega)
  unfold atomsL at hv
  rw [vlaneAt_mkLanes, ite_eq_left (by omega)] at hv
  show ((Sym.vreg (accE (o % 8)) (o / 8 / 8)).eval env).getLsbD _ = _
  rw [← hv, trByte, UInt8.toNat_ofBitVec, BitVec.testBit_toNat, getLsbD_lane64]
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hb', decide_true, Bool.true_and, show 8 * (o / 8 % 8) + b < 64 by omega]
  congr 1
  omega

end

section
variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

/-- **A column loop's code**: its passes walk from `S0` to `S`, back to its head `i` while `c`, then to `S'` at `i'`. -/
structure FoldCode (i i' : Nat) (S0 S S' : SState) (c : SBool) : Prop where
  walk : run code jt [i, i'] i S0 = some [⟨[(c, true)], S, .at i⟩, ⟨[(c, false)], S', .at i'⟩]
  back : foldEnd S = true
  out : foldEnd S' = true

omit [Host] in
theorem foldEnd_spec {S : SState} (h : foldEnd S = true) : keepsR S [.rcx, .rdx] = true ∧ writesWithin S [] = true ∧
    ((List.range 8).all fun i ↦ S.vreg (accE i) == some (colE i)) = true ∧ S.vreg .mm14 = some (atomsL .mm14) ∧
    S.reg .rcx = some (.bin .add .W64 (.lit 1536) (.reg .rcx)) ∧ S.reg .rdx = some (.bin .add .W64 (.lit 64) (.reg .rdx)) := by
  unfold foldEnd at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, beq_iff_eq.1 h4, beq_iff_eq.1 h5, beq_iff_eq.1 h6⟩

omit [Host] in
theorem foldCode_of {i i' : Nat} {S0 : SState} {c : SBool} (h : foldOk i i' c (run code jt [i, i'] i S0) = true) : ∃ S S', FoldCode i i' S0 S S' c := by
  generalize hw : run code jt [i, i'] i S0 = w at h
  unfold foldOk at h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    cases beq_iff_eq.1 h1; cases beq_iff_eq.1 h2; cases beq_iff_eq.1 h3; cases beq_iff_eq.1 h4
    exact ⟨_, _, hw, h5, h6⟩
  · cases h

/-- The state of a column loop after `j` passes, from `s0`: RCX and RDX from `rc` and `rd`. -/
structure PassAt (k i : Nat) (nibs : Nat → Nat → Nat → UInt8) (cols : Nat → Nat → UInt8) (kk h : Nat) (rc rd : BitVec 64) (s0 : MachineState) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  stp : Stp [.rcx, .rdx] (fun _ ↦ False) s0 st
  rcx : reg st.data .rcx = rc + BitVec.ofNat 64 (1536 * j)
  rdx : reg st.data .rdx = rd + BitVec.ofNat 64 (64 * j)
  mask : Mask14 st.data
  accs : AccAt st.data (accN nibs cols kk h j)

/-- **A column loop**: with the column windows at `cw + 64 j` and the tables' at `nw + 1536 j`. -/
theorem fold_loop (hp : Placed code k) {i i' : Nat} {S0 S S' : SState} {c : SBool} (C : FoldCode i i' S0 S S' c) {nibs : Nat → Nat → Nat → UInt8}
    {cols : Nat → Nat → UInt8} {kk h : Nat} {rc rd cw nw : BitVec 64} {s0 : MachineState}
    (hcw : ∀ j < 32, WinOk x bs s0.data.dmem (cw + BitVec.ofNat 64 (64 * j), 32)) (hnw : ∀ j < 32, WinOk x bs s0.data.dmem (nw + BitVec.ofNat 64 (1536 * j), 512))
    (hcol : ∀ j < 32, ∀ p < 32, s0.data.dmem.get? (cw + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 p) = some (cols j (32 * h + p)))
    (htab : ∀ j < 32, ∀ t < 16, ∀ p < 32, s0.data.dmem.get? (nw + BitVec.ofNat 64 (1536 * j) + BitVec.ofNat 64 (32 * t + p)) = some (nibs (24 * j + 8 * kk + t / 2) (t % 2) p))
    (hmt : ∀ j < 32, ∀ st, PassAt k i nibs cols kk h rc rd s0 j st →
      Match (wenv st.data [(cw + BitVec.ofNat 64 (64 * j), 32), (nw + BitVec.ofNat 64 (1536 * j), 512)] [0, 1]) S0 st.data ∧
        c.eval (wenv st.data [(cw + BitVec.ofNat 64 (64 * j), 32), (nw + BitVec.ofNat 64 (1536 * j), 512)] [0, 1]) = !decide (j + 1 = 32))
    (hpc : s0.pc = Host.addrOf (k + i)) (hrc : reg s0.data .rcx = rc) (hrd : reg s0.data .rdx = rd) (h14 : Mask14 s0.data) (hacc : AccAt s0.data fun _ ↦ 0) :
    Eventually (x.tr bs) (PassAt k i' nibs cols kk h rc rd s0 32) s0 := by
  refine iter (N := 32) (I := PassAt k i nibs cols kk h rc rd s0) (fun j st hj H ↦ ?_) 31 0 s0 rfl
    ⟨hpc, .refl _, by rw [hrc]; exact (BitVec.add_zero _).symm, by rw [hrd]; exact (BitVec.add_zero _).symm, h14, hacc⟩
  have same : ∀ q, st.data.dmem.get? q = s0.data.dmem.get? q := fun q ↦ H.stp.same q id
  have hW : Wins x bs st.data.dmem [(cw + BitVec.ofNat 64 (64 * j), 32), (nw + BitVec.ofNat 64 (1536 * j), 512)] [0, 1] := by
    refine ⟨fun r hr ↦ ?_, fun i r hi ↦ .inl ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hcw j hj).kept H.stp.kept
      · exact (hnw j hj).kept H.stp.kept
    · have := (List.getElem?_eq_some_iff.1 hi).1
      simp only [List.length_cons, List.length_nil] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  obtain ⟨hm, hc⟩ := hmt j hj st H
  have post : ∀ st' i'' T, foldEnd T = true → Match (wenv st.data [(cw + BitVec.ofNat 64 (64 * j), 32), (nw + BitVec.ofNat 64 (1536 * j), 512)] [0, 1]) T st'.data →
      st'.pc = Host.addrOf (k + i'') → PassAt k i'' nibs cols kk h rc rd s0 (j + 1) st' := fun st' i'' T hT h1 h3 ↦ by
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := foldEnd_spec hT
    refine ⟨h3, H.stp.trans (hW.stp_nil h1 t1 t2) (by regs_sub) fun q hq ↦ hq.elim id id, ?_, ?_, ?_,
      acc_pass h1 rfl t3 H.mask H.accs (fun p hp ↦ (same _).trans (hcol j hj p hp)) fun t ht p hp ↦ (same _).trans (htab j hj t ht p hp)⟩
    · refine (h1.regs .rcx _ t5).trans ?_
      show BitVec.ofNat 64 1536 + reg st.data .rcx = _
      rw [H.rcx, BitVec.add_comm, BitVec.add_assoc, cnt_eq (n := 1536 * (j + 1)) (by omega)]
    · refine (h1.regs .rdx _ t6).trans ?_
      show BitVec.ofNat 64 64 + reg st.data .rdx = _
      rw [H.rdx, BitVec.add_comm, BitVec.add_assoc, cnt_eq (n := 64 * (j + 1)) (by omega)]
    · intro i hi
      rw [eq_of_vecOk_atoms (h1.vregs .mm14 _ t4)]
      exact H.mask i hi
  refine hW.walk hp C.walk H.pc hm ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨h1, c, h3⟩ ↦ .done _ ?_, fun st' ⟨h1, c, h3⟩ ↦ .done _ ?_, trivial⟩
  · have := hc.symm.trans c.1
    rw [ite_eq_right (by simpa using this)]
    exact post st' _ _ C.back h1 h3
  · have := hc.symm.trans c.1
    have e : j + 1 = 32 := by simpa using this
    rw [ite_eq_left e]
    exact e ▸ post st' _ _ C.out h1 h3

end

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
