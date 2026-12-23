module

public import ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell

/-!
# `walk::<Mem>`'s `DigitDecomposeExp` handler (x86-64): the loop's body

From the loop's head (`AtLoop t`, 2672): `digit_step` takes `from = s + digit_bits · t`, `n >>> from`
masked (`DigitArith`), and `g_pow`'s loop (`ExpPow.pow_run`) to digit `t`'s word in RBP (2731,
`AtPut`); `put_step` stages it at `1024(%rsp)` (`0` at `1032` and `1040`), goes to the put's lookup
(2740, the cell `bb + t` below `used`) or its `Mem::grow` (2795); the inlined put (`put_cell` of
`putD`) ends in a stop, the error exit, or a continuation (2772, R14 reloaded, or 2811), whose walk
counts `t + 1` (`next_step`). `body_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open ProverAsm.Model.Execute (Mem maxCells putEach)
open LeanVM.Parameters (E K g ofK)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval Match.slotWord)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval sHint sNone
  slot_off144 putEach_error_le)
open ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow (pow_run)
open ProverX64V3Clmul.Execute.GPowLoop (keeps reg_of_keeps powAcc_lane)
open ProverX64V3Clmul.Pool.GPowers (powAcc)
open ProverX64V3Clmul.Execute.DigitArith (shr128_lo shr128_hi notMask_apply and_mask_apply)

@[expose] public section

/-- **The hint's words the loop reads**: at every `HintInv` machine, the hint's environment is
well formed and `digit_bits` (the hint's `16`) is `db`, as a byte and as a `u32`. -/
def DigHint [Host] (c : Ctx) (s : LS) (L : Nat) (m : MachineData) (D : Dig) : Prop :=
  ∀ {d : MachineData} {s1 : LS}, HintInv c s L m D.h s1 d →
    (c.env d [(D.h, 40)] [5] 0).WFRo ∧
    (c.env d [(D.h, 40)] [5] 0).load 5 16 1 = BitVec.ofNat 64 D.db ∧
    (c.env d [(D.h, 40)] [5] 0).load 5 16 4 = BitVec.ofNat 64 D.db

section
variable [Kraken.Labels] {env : Env}

/-- A product, below `2^64`. -/
theorem mul64_eval {e1 e2 : Sym} {a b : Nat} (h1 : e1.eval env = BitVec.ofNat 64 a)
    (h2 : e2.eval env = BitVec.ofNat 64 b) :
    (Sym.bin .mul .W64 e1 e2).eval env = BitVec.ofNat 64 (a * b) := by
  show BinOp.apply .mul .W64 (e1.eval env) (e2.eval env) = _
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat,
    ← Nat.mul_mod]

/-- `from` past `127`. -/
theorem bigC_eval {a : Nat} (h : frS.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) :
    bigC.eval env = decide (127 < a) := by
  show (!CmpOp.apply .ult .W64 (frS.eval env) (BitVec.ofNat 64 127) &&
    !CmpOp.apply .eq .W64 (frS.eval env) (BitVec.ofNat 64 127)) = _
  rw [h]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  by_cases h1 : a = 127
  · subst h1; decide
  · have hne : (BitVec.ofNat 64 a == BitVec.ofNat 64 127) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
      exact h1 this
    rw [hne]
    simp only [Bool.not_false, Bool.and_true]
    rcases (show a < 127 ∨ 127 < a by omega) with h2 | h2
    · have h3 : ¬ 127 < a := by omega
      simp [h2, h3]
    · have h3 : ¬ a < 127 := by omega
      simp [h2, h3]

/-- `used ≤ a`, the cell `cellD`. -/
theorem growD_eval {used a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : cellD.eval env = BitVec.ofNat 64 a) (hcl : a < 2 ^ 64) :
    growD.eval env = decide (used ≤ a) := by
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) (cellD.eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) (cellD.eval env)) = _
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

omit [Kraken.Labels] in
/-- A word is `0`. -/
theorem eq0_apply {v : Nat} (hv : v < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 0) = decide (v = 0) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h0 : v = 0
  · subst h0; decide
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega

end

/-- `from`'s bit `6`, `from < 128`. -/
theorem bit6_apply {fr : Nat} (hf : fr < 128) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 fr) (BitVec.ofNat 64 64))
      (BitVec.ofNat 64 0) = decide (fr < 64) :=
  (by decide +kernel : ∀ x : Fin 128, CmpOp.apply .eq .W8 (BinOp.apply .and .W8
    (BitVec.ofNat 64 x.val) (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0) = decide (x.val < 64))
    ⟨fr, hf⟩

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **One digit's word**: from the loop's head at digit `t`, `AtPut t`. -/
theorem digit_step (hpl : Placed ExecuteMem.code k) (hon0 : On c s L m) {pc steps fp : Nat}
    (hit : IterLocals c pc steps fp m.dmem) {D : Dig} (hH : DigHint c s L m D) (hdb : D.db ≤ 64)
    (hnv : D.nv < 2 ^ 128) (hsv : D.sv < 2 ^ 32) (hnd : D.nd < 2 ^ 32) {t : Nat} {st : MachineState} (hA : AtLoop c k s L m D t st) :
    Eventually (step1 Host.exe) (AtPut c k s L m D t) st := by
  obtain ⟨hpc, ht, hC⟩ := hA
  obtain ⟨s', hI, -, w112, w720, w424, w1000, -, -, h14, h15⟩ := id hC
  obtain ⟨hwf, -, hdb4⟩ := hH hI
  have hon := hI.1
  set env := c.env st.data [(D.h, 40)] [5] 0 with henv
  have hb5 : env.regions[5]? = some (D.h, 40) := rfl
  have hm : Match env sHint st.data := by
    refine hon.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact h14.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
  have hfrl : D.sv + D.db * t < 2 ^ 64 := by
    have : D.db * t ≤ 64 * 2 ^ 32 := Nat.mul_le_mul hdb (by omega)
    omega
  have hfr : frS.eval env = BitVec.ofNat 64 (D.sv + D.db * t) :=
    add_eval (E3.slot_load w424) (mul64_eval hdb4 (show (Sym.reg .r15).eval env = _ from h15))
  set fr := D.sv + D.db * t with hfr_def
  set dv := D.nv >>> fr &&& (2 ^ D.db - 1) with hdv_def
  have hf_eq : D.f t = ofK (g ^ if 128 ≤ fr then 0 else dv) := rfl
  have hmask : 2 ^ D.db - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hdb; omega
  have hdvl : dv < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_right hmask
  have hbig := bigC_eval hfr hfrl
  have hsh : fr < 128 → shrS.eval env = BitVec.ofNat 64 ((D.nv >>> fr) % 2 ^ 64) := by
    intro hf
    show (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (frS.eval env) (BitVec.ofNat 64 64))
        (BitVec.ofNat 64 0) then
      TernOp.apply .shrd .W64 (env.load 0 120 8) (env.load 0 728 8) (frS.eval env)
      else BinOp.apply .shr .W64 (env.load 0 728 8) (frS.eval env)) = _
    rw [hfr, E3.slot_load w112, E3.slot_load w720, bit6_apply hf]
    by_cases h64 : fr < 64
    · simp only [h64, decide_true, ↓reduceIte]
      exact shr128_lo _ _ h64
    · simp only [h64, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact shr128_hi _ _ hnv (by omega) hf
  have hdig : fr < 128 → digS.eval env = BitVec.ofNat 64 dv := by
    intro hf
    show BinOp.apply .and .W64 (UnOp.apply .not .W64 (env.load 0 1008 8)) (shrS.eval env) = _
    have hn : UnOp.apply .not .W64 (BitVec.ofNat 64 (maskV D.db)) =
        BitVec.ofNat 64 (2 ^ D.db - 1) := notMask_apply ⟨D.db, by omega⟩
    rw [E3.slot_load w1000, hsh hf, hn, and_mask_apply (Nat.mod_lt _ (by decide)) hdb]
    congr 1
    rw [Nat.and_two_pow_sub_one_eq_mod, hdv_def, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hdb)]
  have hzero : fr < 128 → zeroDC.eval env = decide (dv = 0) := fun hf ↦ by
    show CmpOp.apply .eq .W64 (digS.eval env) (BitVec.ofNat 64 0) = _
    rw [hdig hf, eq0_apply hdvl]
  obtain ⟨hS, hax2, hcx2, hdx2⟩ := w2672_leaf
  -- `Core` at a leaf.
  have core : ∀ S ∈ [w2672.S0, w2672.S1, w2672.S2], ∀ st1 : MachineState, Match env S st1.data →
      Core c s L m D t st1.data := fun S hS' st1 hm1 ↦ by
    obtain ⟨hmem, hrsp, -, hr14S, hk⟩ := hS S hS'
    obtain ⟨hd1, hr1, hdf1, -⟩ := hon.leaf_quiet hwf hm1 hmem hrsp
    exact Core.quiet hon0 hC hd1 hr1 hdf1 (reg_of_keeps hm1 hk (by simp))
      (((hm1.regs .r14 _ hr14S).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _))).trans h14.symm)
      (reg_of_keeps hm1 hk (by simp))
  have rbp1 : ∀ S ∈ [w2672.S0, w2672.S1, w2672.S2], ∀ st1 : MachineState, Match env S st1.data →
      reg st1.data .rbp = BitVec.ofNat 64 1 := fun S hS' st1 hm1 ↦
    hm1.regs .rbp _ (hS S hS').2.2.1
  refine walk_then hpl w2672 hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hcb, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcz, hcb, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hcz, hcb, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `from` past `127`: `g^0`.
    have h' : bigC.eval env = true := hcb
    rw [hbig] at h'
    have hb : 128 ≤ fr := by have := of_decide_eq_true h'; omega
    refine .done _ ⟨hpc1, ht, core _ (by simp) st1 hm1, ?_⟩
    rw [rbp1 _ (by simp) st1 hm1, hf_eq]
    simp only [hb, ↓reduceIte]
    rfl
  · -- The digit `0`: `g^0`.
    have h' : bigC.eval env = false := hcb
    rw [hbig] at h'
    have hb : fr < 128 := by have := of_decide_eq_false h'; omega
    have hz' : zeroDC.eval env = true := hcz
    rw [hzero hb] at hz'
    have h0 : dv = 0 := of_decide_eq_true hz'
    refine .done _ ⟨hpc1, ht, core _ (by simp) st1 hm1, ?_⟩
    rw [rbp1 _ (by simp) st1 hm1, hf_eq]
    simp only [show ¬ 128 ≤ fr by omega, ↓reduceIte, h0]
    rfl
  · -- `g_pow`'s loop from `1`, the base `2`.
    have h' : bigC.eval env = false := hcb
    rw [hbig] at h'
    have hb : fr < 128 := by have := of_decide_eq_false h'; omega
    have hz' : zeroDC.eval env = false := hcz
    rw [hzero hb] at hz'
    have hne0 : dv ≠ 0 := of_decide_eq_false hz'
    have hC1 := core _ (by simp) st1 hm1
    obtain ⟨s1, hI1, -⟩ := id hC1
    have hit1 := IterLocals.keep hit hI1.2.2.1
    refine (pow_run hpl powD_walks _ st1 hI1.1 hit1 hpc1 hne0 hdvl
      ((hm1.regs .rax _ hax2).trans (hdig hb)) (hm1.regs .rcx _ hcx2)).mono
      fun st2 ⟨hpc2, hd2, hr2, hdf2, hres2, hks2⟩ ↦ ⟨hpc2, ht, ?_, ?_⟩
    · exact Core.quiet hon0 hC1 hd2 hr2 hdf2 (hks2 .r13 (by simp [powD]))
        (hks2 .r14 (by simp [powD])) (hks2 .r15 (by simp [powD]))
    · have hres2' : reg st2.data .rbp = powAcc (reg st1.data .rbp) (reg st1.data .rdx) dv := hres2
      rw [hres2', rbp1 _ (by simp) st1 hm1, show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx2]
      show powAcc (BitVec.ofNat 64 1) (BitVec.ofNat 64 2) dv = _
      rw [← powAcc_lane, hf_eq]
      simp only [show ¬ 128 ≤ fr by omega, ↓reduceIte]

/-- **A digit's put**: from `AtPut t`, the head at `t + 1` or the handler's end. -/
theorem put_step (hputc : PutCellOk) (hpl : Placed ExecuteMem.code k)
    (hG : MemGrowSpec c.rt c.S) (hCf : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hon0 : On c s L m) {D : Dig} (hbb : D.bb + D.nd ≤ maxCells) {t : Nat} {st1 : MachineState}
    (hA : AtPut c k s L m D t st1) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m D (t + 1) st' ∨
      EndAt c k s L m (putEach D.x0 D.bb D.nd D.f) st') st1 := by
  obtain ⟨hpc1, ht, hC1, hrbp1⟩ := hA
  obtain ⟨s', ⟨hon, hstep, kl, hr, hsame, w96⟩, hput, w112, w720, w424, w1000, w1008, h13, h14,
    h15⟩ := id hC1
  have hnd : D.nd < 2 ^ 32 := by unfold maxCells at hbb; omega
  have hnw := hon.frame_noWrap
  have Hh := hon.held
  set a := D.bb + t with ha
  have haM : a < maxCells := by omega
  have ha32 : a < 2 ^ 32 := by unfold maxCells at haM; omega
  have hul : s'.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  set env := c.env st1.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st1.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hcell : cellD.eval env = BitVec.ofNat 64 a := by
    have := trunc_eval (add_eval (env := env) (e1 := .reg .r15) (e2 := .reg .r13)
      (show env.regs .r15 = _ from h15) (show env.regs .r13 = _ from h13))
      (show t + D.bb < 2 ^ 32 by omega)
    rw [show t + D.bb = a by omega] at this
    exact this
  have hgrow := growD_eval (E3.mem_load (o := 736) Hh.mem.mem.used) hul hcell (by omega)
  obtain ⟨hww, hff, hw0, hw8, hw16, hrsp2, hrbx2, hr142, hk2⟩ := w2731_leaf
  have e1 : (D.f t).c1.lane.toNat = 0 := rfl
  have e2 : (D.f t).c2.lane.toNat = 0 := rfl
  have hh : BitVec.ofNat 64 D.h.toNat = D.h := by simp
  -- At the put's start (2740 or 2795).
  have key : ∀ st2 : MachineState, Match env w2731.S0 st2.data →
      ((st2.pc = Host.addrOf (k + putD.iL) ∧ a < s'.mem.used) ∨
        (st2.pc = Host.addrOf (k + putD.iG) ∧ s'.mem.used ≤ a)) →
      Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m D (t + 1) st' ∨
        EndAt c k s L m (putEach D.x0 D.bb D.nd D.f) st') st2 := by
    rintro ⟨d1, pc1⟩ hm1 hi
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp2 hww hff
    have hv : WordE d1.dmem (c.slot putD.q) (D.f t) := by
      refine ⟨?_, ?_, ?_⟩
      · have := Match.slotWord hm1 hb0 (o := 1024) (by decide) hw0
        rwa [show (Sym.reg .rbp).eval env = _ from hrbp1, E1.toNat_ofNat_lt (UInt64.toNat_lt _)]
          at this
      · have := Match.slotWord hm1 hb0 (o := 1032) (by decide) hw8
        rw [show putD.q = 1024 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          BitDecompose.slot_add' c 1024 8, e1]; exact this
      · have := Match.slotWord hm1 hb0 (o := 1040) (by decide) hw16
        rw [show putD.q = 1024 from rfl, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          BitDecompose.slot_add' c 1024 16, e2]; exact this
    have hrbx : reg d1 .rbx = BitVec.ofNat 64 a := (hm1.regs _ _ hrbx2).trans hcell
    have hr14 : reg d1 .r14 = c.ma := (hm1.regs _ _ hr142).trans ((eval_ptr
      (c.env_base_fixed st1.data [] [] 0 (j := 2) rfl) 0).trans (BitVec.add_zero _))
    have hrbp : reg d1 .rbp = BitVec.ofNat 64 (D.f t).c0.lane.toNat :=
      (reg_of_keeps hm1 hk2 (by simp)).trans hrbp1
    have hr13 : reg d1 .r13 = BitVec.ofNat 64 D.bb := (reg_of_keeps hm1 hk2 (by simp)).trans h13
    have hr15 : reg d1 .r15 = BitVec.ofNat 64 t := (reg_of_keeps hm1 hk2 (by simp)).trans h15
    have hPS : PutSt c true s L m putD.rs d1 s' d1 :=
      ⟨hon0, hon1, Step.trans hon0 hon hstep hst1, kl.trans kl1,
        ⟨hr, hsame.1, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    -- The slots the loop reads, kept by `w2731` and by the put.
    have keep1 : ∀ {o w : Nat}, o + 16 ≤ frameBytes →
        (w2731Lim.all (fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + 8 ≤ q.2.1)
          else decide (q.2.2 ≤ ((fixedSizes ++ ([] : List Region).map (·.2))[q.1]?).getD 0)) = true) →
        WordAt st1.data.dmem (c.slot o) 8 w → WordAt d1.dmem (c.slot o) 8 w :=
      fun hle hmiss hw ↦ hon.slot_kept hwf hm1 hww (by simp) hle (by decide) hmiss hw
    have keep2 : ∀ {st2 : MachineState} {s'' : LS},
        PutSt c true s L m putD.rs d1 s'' st2.data → ∀ {o w : Nat}, o + 16 ≤ frameBytes →
        (o + 8 ≤ 144 ∨ 248 ≤ o) →
        WordAt d1.dmem (c.slot o) 8 w → WordAt st2.data.dmem (c.slot o) 8 w :=
      fun {_ _} hPS2 {_ _} hle ho hw ↦ wordAt_keep hw fun p hp ↦
        hPS2.frame p (E3.slot_above hnw hle (by decide) hp) (slot_off144 hnw hle (by decide) ho hp)
    have k112 := keep1 (o := 112) (by decide) (by decide) w112
    have k720 := keep1 (o := 720) (by decide) (by decide) w720
    have k424 := keep1 (o := 424) (by decide) (by decide) w424
    have k1000 := keep1 (o := 1000) (by decide) (by decide) w1000
    have k1008 := keep1 (o := 1008) (by decide) (by decide) w1008
    have k96 := keep1 (o := 96) (by decide) (by decide) w96
    have hput1 : ∀ {i : Nat}, (i = putD.iL ∧ a < s'.mem.used) ∨
        (i = putD.iG ∧ s'.mem.used ≤ a) →
        Eventually (step1 Host.exe) (PutPost c k true s L m putD d1 s' a (D.f t))
          ⟨d1, Host.addrOf (k + i)⟩ := fun hi' ↦
      hputc k hpl c hG hCf hSp putD true putD_walks.toPutLookWalks s s' L m d1 hPS a (D.f t) haM
        hrbx hrbx (fun _ ↦ hr14) hv hrbp (by rw [e1]; rfl) (by rw [e2]; rfl) _
        (hi'.imp_right fun h ↦ ⟨h.1, h.2, putD_walks⟩)
    have hrun : Eventually (step1 Host.exe) (PutPost c k true s L m putD d1 s' a (D.f t))
        ⟨d1, pc1⟩ := by
      rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
      · simp only at h; rw [h]; exact hput1 (.inl ⟨rfl, hlt⟩)
      · simp only at h; rw [h]; exact hput1 (.inr ⟨rfl, hge⟩)
    refine hrun.bind fun st2 hpost ↦ ?_
    rcases hpost with hstop | ⟨hpc2, kl2, s'', eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩ |
      ⟨-, s'', hPS2, hputO, -, -, hld⟩
    · exact .done _ (.inr (.inr hstop))
    · refine .done _ (.inr (.inl ⟨kl2, .inr ⟨hpc2, s'', eb, f, hon2, hstep2, herr, hfresh, ?_, hks,
        hes⟩⟩))
      refine putEach_error_le D.x0 D.bb D.f (n := t + 1) ?_ (by omega)
      rw [putEach_succ, hput]
      exact hputE
    · -- A continuation: `t + 1`.
      have hput2 : putEach D.x0 D.bb (t + 1) D.f = .ok s''.mem := by
        rw [putEach_succ, hput]; exact hputO
      obtain ⟨hr2, hks2, hes2, hrh2, hhk2⟩ := hPS2.same
      have m112 := keep2 hPS2 (by decide) (by decide) k112
      have m720 := keep2 hPS2 (by decide) (by decide) k720
      have m424 := keep2 hPS2 (by decide) (by decide) k424
      have m1000 := keep2 hPS2 (by decide) (by decide) k1000
      have m1008 := keep2 hPS2 (by decide) (by decide) k1008
      have m96 := keep2 hPS2 (by decide) (by decide) k96
      have hI2 : HintInv c s L m D.h s'' st2.data :=
        ⟨hPS2.on, hPS2.step, hPS2.keeps, hr2, ⟨hks2, hes2, hrh2, hhk2⟩, m96⟩
      have h132 : reg st2.data .r13 = BitVec.ofNat 64 D.bb :=
        (hPS2.regs .r13 (by simp [putD])).trans hr13
      have h152 : reg st2.data .r15 = BitVec.ofNat 64 t :=
        (hPS2.regs .r15 (by simp [putD])).trans hr15
      obtain ⟨hS0, hS1, -, hk72, hr1411⟩ := next_leaf
      rcases hld with ⟨hpcN, hldN⟩ | hpcN2
      · have h142 : reg st2.data .r14 = D.h :=
          (hldN (.r14, 96) (by simp [putD]) D.h.toNat m96).trans hh
        exact next_step hpl w2772 (hS0 _ (by simp)) (hS1 _ (by simp)) ht hnd hpcN hon0 hI2 hput2
          m112 m720 m424 m1000 m1008 h132 h152
          fun st3 hm3 ↦ (reg_of_keeps hm3 hk72 (by simp)).trans h142
      · exact next_step hpl w2811 (hS0 _ (by simp)) (hS1 _ (by simp)) ht hnd hpcN2 hon0 hI2 hput2
          m112 m720 m424 m1000 m1008 h132 h152
          fun st3 hm3 ↦ ((hm3.regs .r14 _ hr1411).trans (E3.slot_load m96)).trans hh
  refine walk_then hpl w2731 hwf ⟨trivial, trivial, trivial⟩ hpc1 hm
    ⟨fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ key st2 hm2 (.inr ⟨hpc2, by
        have h' : growD.eval env = true := hc2
        rw [hgrow] at h'
        simpa using h'⟩),
      fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ key st2 hm2 (.inl ⟨hpc2, by
        have h' : growD.eval env = false := hc2
        rw [hgrow] at h'
        simpa using h'⟩), trivial⟩

/-- **The loop's body**: from the head at digit `t`, the head at `t + 1` or the handler's end. -/
theorem body_step (hputc : PutCellOk) (hpl : Placed ExecuteMem.code k)
    (hG : MemGrowSpec c.rt c.S) (hCf : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hon0 : On c s L m) {pc steps fp : Nat} (hit : IterLocals c pc steps fp m.dmem) {D : Dig}
    (hH : DigHint c s L m D) (hdb : D.db ≤ 64) (hnv : D.nv < 2 ^ 128) (hsv : D.sv < 2 ^ 32)
    (hbb : D.bb + D.nd ≤ maxCells) (t : Nat) (st : MachineState) (hA : AtLoop c k s L m D t st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m D (t + 1) st' ∨
      EndAt c k s L m (putEach D.x0 D.bb D.nd D.f) st') st :=
  (digit_step hpl hon0 hit hH hdb hnv hsv (by unfold maxCells at hbb; omega) hA).bind
    fun _ h ↦ put_step hputc hpl hG hCf hSp hon0 hbb h

#guard_axioms digit_step
#guard_axioms put_step
#guard_axioms body_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp
