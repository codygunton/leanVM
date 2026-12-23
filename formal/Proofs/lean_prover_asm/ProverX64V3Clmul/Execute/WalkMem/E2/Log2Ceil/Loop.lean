module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.DlogStep
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord

/-!
# `walk::<Mem>`'s `Log2Ceil` handler (x86-64): the word's loop

`for j in 0..nbits { if !m.get(b + j).is_zero() { word |= 1u128 << j } }`, `Mem::get` inlined:

| directive | what |
|---|---|
| `1241` (`.LBB484_204`) | the setup: `used` in RDI, the pages' pointer in R8 and count in RSI, `nbits` in R9, `b` in R10; `j`, the word `0` (`setup_step`) |
| `1259` (`.LBB484_206`) | the head (`AtHead j`): the cell `b + j` in R11, against `used` |
| `1263`, `1275` | its page's entry and address (a hit), or `Cell::UNWRITTEN` (a miss) |
| `1282` (`.LBB484_211`) | the word's test (`cell_step`): `1 << j` or'ed into RDX:RAX if not `0`; `j + 1`, back at `1259` or on at `1116` |

Every leaf writes nothing, so the loop stays at `bits_base`'s state `s1` (`Inv`). `loop_run`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (cellAddr pageCells cellBytes)
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open ProverAsm.Model.Execute (Mem maxCells)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval word_of_lt word_of_ge)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (trunc_eval sNone)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (k_eq_zero)
open ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow (keeps reg_of_keeps)

@[expose] public section

/-- **At the loop's head** (`.LBB484_206`, 1259), bit `j < nb` next: `Inv` at `s1`, RBP the
`Mem`; RCX `j`, the word of the first `j` bits in RDX (low) and RAX (high); RDI `used`, R8 the
pages' pointer, RSI their count, R9 `nb`, R10 `b`. -/
def AtHead [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (h : BitVec 64)
    (b nb : Nat) (s1 : LS) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1259) ∧ j < nb ∧ Inv c s L m h s1 st.data ∧ reg st.data .rbp = c.ma ∧
    reg st.data .rcx = BitVec.ofNat 64 j ∧
    reg st.data .rdx = BitVec.ofNat 64 (bitsWord s1.mem b j % 2 ^ 64) ∧
    reg st.data .rax = BitVec.ofNat 64 (bitsWord s1.mem b j / 2 ^ 64) ∧
    reg st.data .rdi = BitVec.ofNat 64 s1.mem.used ∧ reg st.data .r8 = s1.hm.pt.ptr ∧
    reg st.data .rsi = BitVec.ofNat 64 s1.mem.pages ∧ reg st.data .r9 = BitVec.ofNat 64 nb ∧
    reg st.data .r10 = BitVec.ofNat 64 b

/-! ## The words -/

/-- **A word is `0`** exactly when its three lanes are. -/
theorem word_eq_zero (v : E) :
    v = 0 ↔ v.c0.lane.toNat = 0 ∧ v.c1.lane.toNat = 0 ∧ v.c2.lane.toNat = 0 := by
  rw [← k_eq_zero, ← k_eq_zero, ← k_eq_zero]
  obtain ⟨a, b, d⟩ := v
  show E.ofLimbs a b d = E.ofLimbs 0 0 0 ↔ _
  simp only [E.ofLimbs.injEq]

section
variable [Kraken.Labels] {env : Env}

/-- **The word's test** at 1282: its lanes (region `5`) or'ed are `0`. -/
theorem zeroWC_eval {v : E} (h0 : env.load 5 0 8 = BitVec.ofNat 64 v.c0.lane.toNat)
    (h8 : env.load 5 8 8 = BitVec.ofNat 64 v.c1.lane.toNat)
    (h16 : env.load 5 16 8 = BitVec.ofNat 64 v.c2.lane.toNat) :
    zeroWC.eval env = decide (v = 0) := by
  have l0 := v.c0.lane.toNat_lt
  have l1 := v.c1.lane.toNat_lt
  have l2 := v.c2.lane.toNat_lt
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .or .W64 (env.load 5 8 8)
    (env.load 5 0 8)) (env.load 5 16 8)) (BitVec.ofNat 64 0) = _
  rw [h0, h8, h16, or_apply l1 l0, or_apply (Nat.or_lt_two_pow l1 l0) l2]
  have hlt := Nat.or_lt_two_pow (Nat.or_lt_two_pow l1 l0) l2
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, word_eq_zero, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.zero_mod, Nat.or_eq_zero_iff,
    Nat.or_eq_zero_iff]
  tauto

/-- **The last bit**: `j + 1 = nb`. -/
theorem lastC_eval {j nb : Nat} (h9 : env.regs .r9 = BitVec.ofNat 64 nb)
    (hc : env.regs .rcx = BitVec.ofNat 64 j) (hj : j + 1 < 2 ^ 64) (hnb : nb < 2 ^ 64) :
    lastC.eval env = decide (nb = j + 1) := by
  show CmpOp.apply .eq .W64 (env.regs .r9) (BinOp.apply .add .W64 (env.regs .rcx)
    (BitVec.ofNat 64 1)) = _
  rw [h9, hc]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnb, Nat.mod_eq_of_lt hj]

/-- **The cell `b + j`** below `2^32`. -/
theorem cellJ_eval {b j : Nat} (h10 : env.regs .r10 = BitVec.ofNat 64 b)
    (hc : env.regs .rcx = BitVec.ofNat 64 j) (hlt : b + j < 2 ^ 32) :
    cellJ.eval env = BitVec.ofNat 64 (b + j) :=
  trunc_eval (add_eval (e1 := .reg .r10) (e2 := .reg .rcx) h10 hc) hlt

/-- **`used ≤ b + j`.** -/
theorem missC_eval {used a : Nat} (hu : env.regs .rdi = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : cellJ.eval env = BitVec.ofNat 64 a) (hcl : a < 2 ^ 64) :
    missC.eval env = decide (used ≤ a) := by
  show (CmpOp.apply .ult .W64 (env.regs .rdi) (cellJ.eval env) ||
    CmpOp.apply .eq .W64 (env.regs .rdi) (cellJ.eval env)) = _
  rw [hc, hu]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
    Nat.mod_eq_of_lt hcl]
  by_cases h : used = a
  · subst h; simp
  · have hne : (BitVec.ofNat 64 used == BitVec.ofNat 64 a) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
        Nat.mod_eq_of_lt hcl] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

/-- **The page's entry**: the pages' pointer (R8) plus `8 · (cell >> 16)`. -/
theorem ptL_eval {ptr : BitVec 64} {a : Nat} (h8 : env.regs .r8 = ptr)
    (h11 : env.regs .r11 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    ptL.eval env = ptr + BitVec.ofNat 64 (8 * (a / pageCells)) := by
  show BinOp.apply .add .W64 (env.regs .r8)
    (BinOp.apply .mul .W64 ((Sym.bin .shr .W32 (.un .trunc .W32 (.reg .r11)) (.lit 16)).eval env)
      (BitVec.ofNat 64 8)) = _
  rw [h8, E3.pageS_eval h11 ha]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- The address test of a non-null cell. -/
theorem nonNullC_eval {a : BitVec 64} (h : cellL.eval env = a) (ha : a ≠ 0) :
    nonNullC.eval env = true := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (cellL.eval env) (cellL.eval env))
    (BitVec.ofNat 64 0)) = true
  rw [h]
  simp [CmpOp.apply, BinOp.apply]
  exact ha

end

/-- The word with bit `j` set, its two words. -/
theorem or_words {w j : Nat} (hw : w < 2 ^ 128) (hj : j < 128) :
    BinOp.apply .or .W64 (BitVec.ofNat 64 (w % 2 ^ 64)) (BitVec.ofNat 64 (2 ^ j % 2 ^ 64)) =
      BitVec.ofNat 64 ((w ||| 2 ^ j) % 2 ^ 64) ∧
    BinOp.apply .or .W64 (BitVec.ofNat 64 (w / 2 ^ 64)) (BitVec.ofNat 64 (2 ^ j / 2 ^ 64)) =
      BitVec.ofNat 64 ((w ||| 2 ^ j) / 2 ^ 64) := by
  have hj' : 2 ^ j < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) hj
  refine ⟨?_, ?_⟩
  · rw [or_apply (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), Nat.or_mod_two_pow]
  · rw [or_apply (by omega) (by omega), Nat.or_div_two_pow]

/-! ## The steps -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **`Inv` at another machine** of the same memory, RSP and direction flag. -/
theorem Inv.quiet {h : BitVec 64} {s1 : LS} {d d' : MachineData} (hon0 : On c s L m)
    (hI : Inv c s L m h s1 d) (hd : d'.dmem = d.dmem) (hr : rspOf d' = rspOf d)
    (hdf : d'.df = d.df) : Inv c s L m h s1 d' := by
  obtain ⟨hon, hstep, kl, hr', hsame, w96⟩ := hI
  exact ⟨hon.congr hd hr hdf, Step.trans hon0 hon hstep (Step.of_fixed hon
    (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd])
    (fun _ hp ↦ hp.elim)), fun p hp ↦ by rw [hd]; exact kl p hp, hr', hsame, by rw [hd]; exact w96⟩

/-- **The setup** (1241): the head at bit `0`. -/
theorem setup_step (hpl : Placed ExecuteMem.code k) (hon0 : On c s L m) {x0 : Mem GPow}
    {h : BitVec 64} {b nb : Nat} (hnb : nb ≠ 0) (hbb : b + nb ≤ maxCells) {st : MachineState}
    (hA : AtSetup c k s L m x0 h b nb st) :
    ∃ s1, s1.mem = x0 ∧ Eventually (step1 Host.exe) (AtHead c k s L m h b nb s1 0) st := by
  obtain ⟨hpc, ⟨s1, hx0, hI, hrbp⟩, hrax, hrbx⟩ := hA
  refine ⟨s1, hx0, ?_⟩
  have hon := hI.1
  have Hh := hon.held
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sMem st.data := by
    refine hon.handler_match (regs := [(.rbp, .ptr 2 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact hrbp.trans ptr2_eval.symm
  obtain ⟨hmem, hrsp, hax, hcx, hdx, hdi, hr8, hsi, hr9, hr10, hbp⟩ := w1241_leaf
  refine walk_then hpl w1241 hwf ⟨trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨hd1, hr1, hdf1, -⟩ := hon.leaf_quiet hwf hm1 hmem hrsp
  have h32 : b < 2 ^ 32 ∧ nb < 2 ^ 32 := by unfold maxCells at hbb; omega
  refine ⟨hpc1, Nat.pos_of_ne_zero hnb, hI.quiet hon0 hd1 hr1 hdf1,
    (hm1.regs .rbp _ hbp).trans ptr2_eval, hm1.regs .rcx _ hcx, ?_, ?_,
    (hm1.regs .rdi _ hdi).trans (E3.mem_load (o := 736) Hh.mem.mem.used),
    (hm1.regs .r8 _ hr8).trans ((E3.mem_load (o := 8) Hh.mem.mem.pages.hdr.2).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])),
    (hm1.regs .rsi _ hsi).trans (E3.mem_load (o := 16) Hh.mem.mem.pages.len),
    (hm1.regs .r9 _ hr9).trans (trunc_eval (show env.regs .rbx = _ from hrbx) h32.2),
    (hm1.regs .r10 _ hr10).trans (trunc_eval (show env.regs .rax = _ from hrax) h32.1)⟩
  · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx, hx0]; simp [bitsWord]; rfl
  · rw [show reg st1.data .rax = _ from hm1.regs .rax _ hax, hx0]; simp [bitsWord]; rfl

/-- **Past the bit's step**: the head at `j + 1`, `cl`'s block, or a stop. -/
def Next (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (h : BitVec 64) (b nb : Nat)
    (s1 : LS) (j : Nat) (st : MachineState) : Prop :=
  AtHead c k s L m h b nb s1 (j + 1) st ∨ AtTail c k s L m s1.mem h b nb st ∨ AtStop st

/-- **The word's test** (1282): R11 the address `a` of the word `v` of cell `b + j` (24 bytes,
mapped, apart from the fixed regions), the head's registers but R11, the next bit's state. -/
theorem cell_step (hpl : Placed ExecuteMem.code k) (hon0 : On c s L m) {h : BitVec 64}
    {b nb j : Nat} {s1 : LS} (hnb : nb ≤ 128) (hj : j < nb) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 1282)) (hI : Inv c s L m h s1 st.data)
    (hrbp : reg st.data .rbp = c.ma) (hcx : reg st.data .rcx = BitVec.ofNat 64 j)
    (hdx : reg st.data .rdx = BitVec.ofNat 64 (bitsWord s1.mem b j % 2 ^ 64))
    (hax : reg st.data .rax = BitVec.ofNat 64 (bitsWord s1.mem b j / 2 ^ 64))
    (hdi : reg st.data .rdi = BitVec.ofNat 64 s1.mem.used) (hr8 : reg st.data .r8 = s1.hm.pt.ptr)
    (hsi : reg st.data .rsi = BitVec.ofNat 64 s1.mem.pages)
    (hr9 : reg st.data .r9 = BitVec.ofNat 64 nb) (hr10 : reg st.data .r10 = BitVec.ofNat 64 b)
    {a : BitVec 64} (ha : reg st.data .r11 = a)
    (hok : (Mapped st.data.dmem a 24 ∧ NoWrap a 24) ∧ ∀ r ∈ c.fixedRegs, Apart a 24 r.1 r.2)
    (hv : WordE st.data.dmem a (s1.mem.word (b + j))) :
    Eventually (step1 Host.exe) (Next c k s L m h b nb s1 j) st := by
  have hon := hI.1
  set env := c.env st.data [(a, 24)] [5] 0 with henv
  have hb5 : env.regions[5]? = some (a, 24) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; exact hok)
    (fun j hj ↦ by simp at hj; subst hj; simp)
  have hm : Match env sCell st.data := by
    refine hon.handler_match (regs := [(.r11, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact ha.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
  have hsucc := bitsWord_succ s1.mem b j
  set v := s1.mem.word (b + j) with hvdef
  have hl : ∀ {o w : Nat}, WordAt st.data.dmem (a + BitVec.ofNat 64 o) 8 w →
      env.load 5 o 8 = BitVec.ofNat 64 w := fun hw ↦ load_of_wordAt (Env.base_eq hb5) hw
  have h0 : env.load 5 0 8 = BitVec.ofNat 64 v.c0.lane.toNat :=
    hl (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv.1)
  have hz := zeroWC_eval h0 (hl hv.2.1) (hl hv.2.2)
  have hlast := lastC_eval (env := env) hr9 hcx (by omega) (by omega)
  have hw128 : bitsWord s1.mem b j < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (bitsWord_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hS, hk0, hdx1, hax1⟩ := w1282_leaf
  have h14 : ∀ st1 : MachineState, Match env w1282.S0 st1.data ∨ Match env w1282.S1 st1.data →
      reg st1.data .r14 = h := by
    rintro st1 (hm1 | hm1) <;>
    · rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ (hS _ (by simp)).2.2.2.1,
        show (Sym.load 0 104 8).eval env = _ from E3.slot_load (o := 96) hI.2.2.2.2.2,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- Every leaf: quiet, `j + 1`, the loop's registers kept.
  have common : ∀ S ∈ [w1282.S0, w1282.S1], ∀ st1 : MachineState, Match env S st1.data →
      Inv c s L m h s1 st1.data ∧ reg st1.data .rbp = c.ma ∧
      reg st1.data .rcx = BitVec.ofNat 64 (j + 1) ∧
      reg st1.data .rdi = BitVec.ofNat 64 s1.mem.used ∧ reg st1.data .r8 = s1.hm.pt.ptr ∧
      reg st1.data .rsi = BitVec.ofNat 64 s1.mem.pages ∧ reg st1.data .r9 = BitVec.ofNat 64 nb ∧
      reg st1.data .r10 = BitVec.ofNat 64 b := by
    intro S hS' st1 hm1
    obtain ⟨hmem, hrsp, hcx1, -, hk⟩ := hS S hS'
    obtain ⟨hd1, hr1, hdf1, -⟩ := hon.leaf_quiet hwf hm1 hmem hrsp
    have kr : ∀ x ∈ bitRegs, reg st1.data x = reg st.data x := fun x hx ↦ reg_of_keeps hm1 hk hx
    refine ⟨hI.quiet hon0 hd1 hr1 hdf1, (kr .rbp (by simp [bitRegs])).trans hrbp, ?_,
      (kr .rdi (by simp [bitRegs])).trans hdi, (kr .r8 (by simp [bitRegs])).trans hr8,
      (kr .rsi (by simp [bitRegs])).trans hsi, (kr .r9 (by simp [bitRegs])).trans hr9,
      (kr .r10 (by simp [bitRegs])).trans hr10⟩
    rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ hcx1]
    exact add_eval (e1 := .reg .rcx) (e2 := .lit 1) hcx rfl
  -- The new words: the bit set unless the word is `0`.
  have w0 : ∀ st1 : MachineState, Match env w1282.S0 st1.data → v = 0 →
      reg st1.data .rdx = BitVec.ofNat 64 (bitsWord s1.mem b (j + 1) % 2 ^ 64) ∧
      reg st1.data .rax = BitVec.ofNat 64 (bitsWord s1.mem b (j + 1) / 2 ^ 64) := by
    intro st1 hm1 hv0
    simp only [hsucc, hv0, ite_true]
    exact ⟨(reg_of_keeps hm1 hk0 (by simp)).trans hdx, (reg_of_keeps hm1 hk0 (by simp)).trans hax⟩
  have w1 : ∀ st1 : MachineState, Match env w1282.S1 st1.data → v ≠ 0 →
      reg st1.data .rdx = BitVec.ofNat 64 (bitsWord s1.mem b (j + 1) % 2 ^ 64) ∧
      reg st1.data .rax = BitVec.ofNat 64 (bitsWord s1.mem b (j + 1) / 2 ^ 64) := by
    intro st1 hm1 hv0
    simp only [hsucc, hv0, ite_false]
    obtain ⟨hlo, hhi⟩ := bit_eval (env := env) hcx (by omega)
    obtain ⟨e1, e2⟩ := or_words hw128 (show j < 128 by omega)
    refine ⟨?_, ?_⟩
    · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx1]
      show BinOp.apply .or .W64 (env.regs .rdx) (bitLo.eval env) = _
      rw [show env.regs .rdx = _ from hdx, hlo, e1]
    · rw [show reg st1.data .rax = _ from hm1.regs .rax _ hax1]
      show BinOp.apply .or .W64 (env.regs .rax) (bitHi.eval env) = _
      rw [show env.regs .rax = _ from hax, hhi, e2]
  refine walk_then hpl w1282 hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hl1, hz1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hl1, hz1, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hl1, hz1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hl1, hz1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · have hv0 : v = 0 := by
      have h' : zeroWC.eval env = true := hz1; rw [hz] at h'; exact of_decide_eq_true h'
    have he : nb = j + 1 := by
      have h' : lastC.eval env = true := hl1; rw [hlast] at h'; exact of_decide_eq_true h'
    obtain ⟨hI1, hbp1, -⟩ := common _ (by simp) st1 hm1
    obtain ⟨hd1, ha1⟩ := w0 st1 hm1 hv0
    subst he
    exact .done _ (.inr (.inl ⟨hpc1, ⟨s1, rfl, hI1, hbp1⟩, hd1, ha1, h14 st1 (.inl hm1)⟩))
  · have hv0 : v = 0 := by
      have h' : zeroWC.eval env = true := hz1; rw [hz] at h'; exact of_decide_eq_true h'
    have he : nb ≠ j + 1 := by
      have h' : lastC.eval env = false := hl1; rw [hlast] at h'; exact of_decide_eq_false h'
    obtain ⟨hI1, hbp1, hcx1, hdi1, hr81, hsi1, hr91, hr101⟩ := common _ (by simp) st1 hm1
    obtain ⟨hd1, ha1⟩ := w0 st1 hm1 hv0
    exact .done _ (.inl ⟨hpc1, by omega, hI1, hbp1, hcx1, hd1, ha1, hdi1, hr81, hsi1, hr91, hr101⟩)
  · have hv0 : v ≠ 0 := by
      have h' : zeroWC.eval env = false := hz1; rw [hz] at h'; exact of_decide_eq_false h'
    have he : nb = j + 1 := by
      have h' : lastC.eval env = true := hl1; rw [hlast] at h'; exact of_decide_eq_true h'
    obtain ⟨hI1, hbp1, -⟩ := common _ (by simp) st1 hm1
    obtain ⟨hd1, ha1⟩ := w1 st1 hm1 hv0
    subst he
    exact .done _ (.inr (.inl ⟨hpc1, ⟨s1, rfl, hI1, hbp1⟩, hd1, ha1, h14 st1 (.inr hm1)⟩))
  · have hv0 : v ≠ 0 := by
      have h' : zeroWC.eval env = false := hz1; rw [hz] at h'; exact of_decide_eq_false h'
    have he : nb ≠ j + 1 := by
      have h' : lastC.eval env = false := hl1; rw [hlast] at h'; exact of_decide_eq_false h'
    obtain ⟨hI1, hbp1, hcx1, hdi1, hr81, hsi1, hr91, hr101⟩ := common _ (by simp) st1 hm1
    obtain ⟨hd1, ha1⟩ := w1 st1 hm1 hv0
    exact .done _ (.inl ⟨hpc1, by omega, hI1, hbp1, hcx1, hd1, ha1, hdi1, hr81, hsi1, hr91, hr101⟩)

#guard_axioms setup_step
#guard_axioms cell_step

/-- **The loop's head** (1259): the cell `b + j` read (a hit, 1263, or a miss, 1275), then
`cell_step`. -/
theorem head_step (hpl : Placed ExecuteMem.code k) (hon0 : On c s L m) {h : BitVec 64}
    {b nb j : Nat} {s1 : LS} (hnb : nb ≤ 128) (hbb : b + nb ≤ maxCells) {st : MachineState}
    (hA : AtHead c k s L m h b nb s1 j st) :
    Eventually (step1 Host.exe) (Next c k s L m h b nb s1 j) st := by
  obtain ⟨hpc, hj, hI, hrbp, hcx, hdx, hax, hdi, hr8, hsi, hr9, hr10⟩ := hA
  have hon := hI.1
  have Hh := hon.held
  have hcl : b + j < 2 ^ 32 := by unfold maxCells at hbb; omega
  have hul : s1.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hcell := cellJ_eval (env := env) hr10 hcx hcl
  have hmiss := missC_eval (env := env) hdi hul hcell (by omega)
  obtain ⟨hmem0, hrsp0, hr110, hk0⟩ := w1259_leaf
  -- The registers a quiet leaf keeping `loopRegs` keeps.
  have keepAll : ∀ {d d' : MachineData}, Inv c s L m h s1 d → d'.dmem = d.dmem →
      rspOf d' = rspOf d → d'.df = d.df → (∀ x ∈ loopRegs, reg d' x = reg d x) →
      (∀ x ∈ loopRegs, reg d x = reg st.data x) →
      Inv c s L m h s1 d' ∧ ∀ x ∈ loopRegs, reg d' x = reg st.data x :=
    fun hI' hd hr hdf hk hk' ↦ ⟨hI'.quiet hon0 hd hr hdf, fun x hx ↦ (hk x hx).trans (hk' x hx)⟩
  -- The word's test, from a leaf at 1282 keeping the head's registers.
  have toCell : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 1282) →
      Inv c s L m h s1 st2.data → (∀ x ∈ loopRegs, reg st2.data x = reg st.data x) →
      ∀ {a : BitVec 64}, reg st2.data .r11 = a →
      ((Mapped st2.data.dmem a 24 ∧ NoWrap a 24) ∧ ∀ r ∈ c.fixedRegs, Apart a 24 r.1 r.2) →
      WordE st2.data.dmem a (s1.mem.word (b + j)) →
      Eventually (step1 Host.exe) (Next c k s L m h b nb s1 j) st2 := by
    intro st2 hpc2 hI2 hk2 a ha hok hv
    have kr : ∀ x, x ∈ loopRegs → reg st2.data x = reg st.data x := hk2
    exact cell_step hpl hon0 hnb hj hpc2 hI2 ((kr .rbp (by simp [loopRegs])).trans hrbp)
      ((kr .rcx (by simp [loopRegs])).trans hcx) ((kr .rdx (by simp [loopRegs])).trans hdx)
      ((kr .rax (by simp [loopRegs])).trans hax) ((kr .rdi (by simp [loopRegs])).trans hdi)
      ((kr .r8 (by simp [loopRegs])).trans hr8) ((kr .rsi (by simp [loopRegs])).trans hsi)
      ((kr .r9 (by simp [loopRegs])).trans hr9) ((kr .r10 (by simp [loopRegs])).trans hr10) ha hok hv
  refine walk_then hpl w1259 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hon.leaf_quiet hwf hm1 hmem0 hrsp0
    obtain ⟨hI1, hk1⟩ := keepAll hI hd1 hr1 hdf1 (fun x hx ↦ reg_of_keeps hm1 hk0 hx)
      (fun _ _ ↦ rfl)
    have h11 : reg st1.data .r11 = BitVec.ofNat 64 (b + j) := (hm1.regs .r11 _ hr110).trans hcell
  · -- A miss: `Cell::UNWRITTEN`'s word.
    have hge : s1.mem.used ≤ b + j := by
      have h' : missC.eval env = true := hc1; rw [hmiss] at h'; exact of_decide_eq_true h'
    set env1 := c.env st1.data [] [] 0 with henv1
    have hwf1 : env1.WFRo := hon1.env_wf (by simp) (by simp) (by simp)
    have hm1' : Match env1 sNone st1.data :=
      hon1.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨hmemM, hrspM, hr11M, hkM⟩ := w1275_leaf
    refine walk_then hpl w1275 hwf1 ⟨trivial, trivial⟩ hpc1 hm1'
      ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    obtain ⟨hd2, hr2, hdf2, hon2⟩ := hon1.leaf_quiet hwf1 hm2 hmemM hrspM
    obtain ⟨hI2, hk2⟩ := keepAll hI1 hd2 hr2 hdf2 (fun x hx ↦ reg_of_keeps hm2 hkM hx) hk1
    have hz11 : reg st2.data .r11 = addrOf zeroWordLabel := hm2.regs .r11 _ hr11M
    refine toCell st2 hpc2 hI2 hk2 hz11 (hon2.roData_ok zeroWord_mem_roData) ?_
    rw [word_of_ge hge]
    refine wordE_of_lanes fun i hi ↦ ?_
    have := hon2.held.wconsts.2.2.2.2.2.2 i hi
    interval_cases i <;> simpa using this
  · -- A hit: the page's entry, then the cell's address.
    have hlu : b + j < s1.mem.used := by
      have h' : missC.eval env = false := hc1; rw [hmiss] at h'
      exact Nat.lt_of_not_le (of_decide_eq_false h')
    have Hh1 := hon1.held
    have hpg : b + j < pageCells * s1.mem.pages := Nat.lt_of_lt_of_le hlu Hh1.mem.mem.usedLe
    have hpgi : (b + j) / pageCells < s1.mem.pages := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
    obtain ⟨hcx', -, hnz⟩ := E3.On.cellEx_ok hon1 hpg
    set env1 := c.env st1.data (E3.cellEx s1.hm (b + j)) [5, 6]
      (Host.addrOf (k + 8090)).toBitVec with henv1
    have hb15 : env1.regions[5]? =
        some (s1.hm.pt.ptr + BitVec.ofNat 64 (8 * ((b + j) / pageCells)), 8) := rfl
    have hwf1 : env1.WFRo := by
      have := E3.On.cell_wf_ro hon1 hpg (ex := []) (fun e he ↦ absurd he List.not_mem_nil)
        (ro := [5, 6]) (fun j hj ↦ by simp at hj; interval_cases j <;> simp)
        (Host.addrOf (k + 8090)).toBitVec
      rwa [List.append_nil] at this
    have h11' : env1.regs .r11 = BitVec.ofNat 64 (b + j) := h11
    have hpgp : env1.load 5 0 8 = s1.hm.pg ((b + j) / pageCells) := by
      refine (load_of_wordAt (v := (s1.hm.pg ((b + j) / pageCells)).toNat) (Env.base_eq hb15)
        ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact Hh1.mem.mem.pages.ptr _ hpgi
    have hcellA : cellL.eval env1 = cellAddr s1.hm.pg (b + j) :=
      E3.cell_eval hpgp (E3.low16_eval h11') (Nat.mod_lt _ (by decide))
    have hm2 : Match env1 sHitL st1.data := by
      refine hon1.handler_match (regs := []) (ws := []) (al := [(ptL, 5, 0)]) (labs := [])
        (bd := []) (by simp) (by simp) (by simp) (by simp) ?_
      intro p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      show ptL.eval env1 = env1.base 5 + BitVec.ofInt 64 0
      rw [Env.base_eq hb15, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact ptL_eval ((hk1 .r8 (by simp [loopRegs])).trans hr8) h11' hcl
    have hnn := nonNullC_eval hcellA hnz
    obtain ⟨hmemH, hrspH, hr11H, hkH⟩ := w1263_leaf
    refine walk_then hpl w1263 hwf1 ⟨rfl, trivial, trivial, trivial⟩ hpc1 hm2
      ⟨fun st ⟨_, _, hpcP⟩ ↦ .done _ (.inr (.inr ⟨_, by simp [stopEntries], hpcP.1⟩)),
        fun st2 ⟨hm3, _, hpc2⟩ ↦ ?_, fun st2 ⟨_, ⟨hn3, _⟩, _⟩ ↦ ?_, trivial⟩
    · obtain ⟨hd2, hr2, hdf2, hon2⟩ := hon1.leaf_quiet hwf1 hm3 hmemH hrspH
      obtain ⟨hI2, hk2⟩ := keepAll hI1 hd2 hr2 hdf2 (fun x hx ↦ reg_of_keeps hm3 hkH hx) hk1
      have hcell' := Hh1.mem.mem.pages.cell (b + j) hpg
      refine toCell st2 hpc2 hI2 hk2 ((hm3.regs .r11 _ hr11H).trans hcellA) ?_ ?_
      · obtain ⟨⟨hmap, hnw⟩, hap⟩ := hcx' _ (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only at hmap hnw hap
        rw [hd2]
        exact ⟨⟨fun i hi ↦ hmap i (by omega), by unfold NoWrap at hnw ⊢; omega⟩, fun r hr ↦ by
          have := hap r hr; unfold Apart at this ⊢; omega⟩
      · rw [hd2, word_of_lt hlu]; exact ⟨hcell'.c0, hcell'.c1, hcell'.c2⟩
    · have h' : nonNullC.eval env1 = false := hn3
      rw [hnn] at h'
      exact absurd h' (by decide)

/-- **The word's loop runs to its end**: from the head at bit `j`, `cl`'s block or a stop. -/
theorem loop_run (hpl : Placed ExecuteMem.code k) (hon0 : On c s L m) {h : BitVec 64}
    {b nb : Nat} {s1 : LS} (hnb : nb ≤ 128) (hbb : b + nb ≤ maxCells) :
    ∀ j st, AtHead c k s L m h b nb s1 j st →
      Eventually (step1 Host.exe) (fun st' ↦ AtTail c k s L m s1.mem h b nb st' ∨ AtStop st') st := by
  suffices H : ∀ d j st, nb - j = d → AtHead c k s L m h b nb s1 j st →
      Eventually (step1 Host.exe) (fun st' ↦ AtTail c k s L m s1.mem h b nb st' ∨ AtStop st') st from
    fun j st ↦ H _ j st rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j st hd hA
    have hj := hA.2.1
    refine (head_step hpl hon0 hnb hbb hA).bind fun st' h' ↦ ?_
    rcases h' with h' | h' | h'
    · exact ih (nb - (j + 1)) (by omega) (j + 1) st' rfl h'
    · exact .done _ (.inl h')
    · exact .done _ (.inr h')

#guard_axioms head_step
#guard_axioms loop_run

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil
