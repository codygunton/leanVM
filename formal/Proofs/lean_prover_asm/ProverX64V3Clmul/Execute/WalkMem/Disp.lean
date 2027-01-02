module

public import ProverX64V3Clmul.Execute.WalkMem.ModelStreams
public import ProverX64V3Clmul.Execute.WalkMem.DispWalks
public import ProverX64V3Clmul.Execute.WalkMem.DispModel
public import ProverX64V3Clmul.Execute.WalkMem.DispCount
public import ProverX64V3Clmul.Execute.WalkMem.Head
public import ProverX64V3Clmul.Execute.WalkMem.Back
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.WalkMem.MemCall

/-!
# `walk::<Mem>`'s op dispatch (x86-64)

`.LBB484_544` (3251) to an op handler's entry, `Pieces.disp` (`disp_step`), from the walks of
`DispWalks.lean`:

- `wDispGrow`: `m.g_grow(max(pc + 2, fp))`, `GPow::extend` (`MemExtendSpec`, the loop's state back by
  `On.of_memCall`) where the stride is not covered, `wDispBack` back to 3262; the model's `gGrow`;
- `wDispCnt` (`cnt_step`): the pc's bytecode count one more (`On.of_cnt`, `Step.of_cnt`), the op's
  48 bytes into registers (`OpRegs`), the jump through `.LJTI484_2` to the op's handler (`OpSt`,
  the model's `opFrom`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Run Op hintStep maxSteps)
open ProverX64V3Clmul.Execute.Word (add64_eval ofNat_inj)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

@[expose] public section

/-! ## Arithmetic -/

theorem shr_ofNat {x : Nat} (hx : x < 2 ^ 64) (j : Nat) (hj : j < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (x / 2 ^ j) := by
  apply BitVec.eq_of_toNat_eq
  have hs : shiftCount .W64 (BitVec.ofNat 64 j) = j := by
    simp only [shiftCount, low, Width.bits, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 8 by omega)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, hs]
  rw [show (BitVec.ofNat 64 x).ushiftRight j = BitVec.ofNat 64 x >>> j from rfl,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem shr_eq (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 32) = x >>> 32 := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  rfl

theorem zext8_toNat {x : BitVec 64} (hx : x.toNat < 256) :
    (UnOp.apply (.zext .W8) .W32 x).toNat = x.toNat := by
  simp [UnOp.apply, ext, low, Width.bits]
  omega

/-- `(pc + 2 pc) · 16 = 48 pc`, as the code forms the op's offset. -/
theorem dOpOff_eval {pc : Nat} (hpc : pc < 2 ^ 32) :
    BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 pc)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 pc) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (48 * pc) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, hs, BitVec.toNat_shiftLeft,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show pc < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show (2 : Nat) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show pc * 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show pc + pc * 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (pc + pc * 2) * 2 ^ 4 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 48 * pc < 2 ^ 64 by omega)]
  omega

/-- A word a load from a region of `n ≤ 8` bytes reads. -/
theorem wordAt_load [Kraken.Labels] {env : Env} {r o n : Nat} {b : BitVec 64} (hb : env.base r = b)
    (hmap : Mapped env.mem0 (b + BitVec.ofNat 64 o) n) (hn : n ≤ 8) :
    WordAt env.mem0 (b + BitVec.ofNat 64 o) n (env.load r o n).toNat := by
  refine ⟨hmap, ?_⟩
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le (ProverX64V3Clmul.Trace.wordOf_lt' _ _ _)
    (by calc 256 ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hn
      _ = 2 ^ 64 := by norm_num)

/-- A byte of a range is its base plus an offset below its length. -/
theorem inRange_off_eq {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ j < n, p = a + BitVec.ofNat 64 j :=
  ⟨(p - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel⟩

/-- Four bytes written little-endian are the word, below `2 ^ 32`. -/
private theorem wordAt4_of_byteOf' {d : DataMem} {a x : BitVec 64} (hx : x.toNat < 2 ^ 32)
    (h : BytesAt d a ((List.range 4).map (NativeRustcX64.Sym.byteOf x))) : WordAt d a 4 x.toNat :=
  ProverAsm.Runtime.wordAt_of_digits (by simpa using hx) fun i hi ↦ by
    have := h i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, ProverAsm.Runtime.LibcWitness.byteOf_eq]

/-- `x ≤ y` (`y < x` false or equal) is false for `y < x`, both 64-bit. -/
theorem cmpLe_false {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hlt : y < x) :
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = false := by
  simp only [CmpOp.apply, low_W64, Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
      decide_eq_false_iff_not]
    exact Nat.not_lt.mpr hlt.le
  · rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    exact Nat.ne_of_gt hlt this

/-- `max(y, x)` as the code selects it: `x` unless `x ≤ y`, both 64-bit. -/
theorem selMax_eval {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) &&
        !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y))) = true
      then BitVec.ofNat 64 x else BitVec.ofNat 64 y) = BitVec.ofNat 64 (max y x) := by
  have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy]
  have he : CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
    simp only [CmpOp.apply, low_W64]
    by_cases h : x = y
    · subst h; simp
    · rw [decide_eq_false h, beq_eq_false_iff_ne]
      intro h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
      exact h this
  rw [hu, he]
  clear hu he hx hy
  by_cases h : y < x
  · have hc : (!decide (x < y) && !decide (x = y)) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    simp only [hc, ↓reduceIte, Nat.max_eq_right h.le]
  · have hc : (!decide (x < y) && !decide (x = y)) = false := by
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.max_eq_left (Nat.not_lt.mp h)]

/-- `x <u y` of two 64-bit values. -/
theorem ult_eval {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

/-- A local's byte is above `R`. -/
private theorem local_above' {c : Ctx} {hl : Bool} (hnw : NoWrap (c.R - 8#64) frameBytes)
    {p : BitVec 64} (hp : slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p)) :
    InRange c.R walkFrame p := by
  obtain ⟨r, hr, h1, h2⟩ := local_range hnw hp
  have hle := localRanges_le hl r hr
  have h8 : ∀ r ∈ localRanges hl, 8 ≤ r.1 := by cases hl <;> decide
  have h8r := h8 r hr
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  unfold NoWrap at hnw
  have hR8 : (c.R - 8#64).toNat + 8 = c.R.toNat := by
    have e : c.R - 8#64 + 8#64 = c.R := BitVec.sub_add_cancel _ _
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega

/-! ## The environment -/

section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

omit [Host] in
/-- An extra region's base. -/
theorem Ctx.env_base_ex [Kraken.Labels] (c : Ctx) (m : MachineData) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} {j : Nat} {r : Region} (h : ex[j]? = some r) :
    (c.env m ex ro ret).regions[5 + j]? = some r := by
  change (c.fixedRegs ++ ex)[5 + j]? = some r
  rw [List.getElem?_append_right (by simp [Ctx.fixedRegs]),
    show 5 + j - c.fixedRegs.length = j by simp [Ctx.fixedRegs], h]

/-- The dispatch's extra regions at 3262: the pc's count, the program's words `8` and `16`, the
op, the jump table. -/
def cntEx (c : Ctx) (s : LS) (pc : Nat) : List Region :=
  [(s.hc.ptr + BitVec.ofNat 64 (4 * pc), 4), (c.ph.program + 8#64, 16),
    (c.ph.ops + BitVec.ofNat 64 (48 * pc), 48), (addrOf (jtLabel 2), 24)]

end

/-! ## The count and the jump -/

section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- **From 3262**: the loop in `s1`, the model past the hints (`s`) and `g_grow`; RBX the pc, R13
`pc + 2`: the pc's count one more, the op's bytes, the jump to the op's handler (`OpSt`). -/
theorem cnt_step (hpl : Placed ExecuteMem.code k) {s0 s s1 : LS} {st : MachineState}
    (pass : Pass c a L s0)
    (hf : (c.plan.hintsAt s0.r.pc).foldlM hintStep (s0.mem, s0.r) = .ok (s.mem, s.r))
    (hm1 : s1.mem = s.mem.gGrow (max (s.r.pc + 2) s.r.fp)) (hr1 : s1.r = s.r)
    (hks : s1.ks = s0.ks) (hes : s1.es = s0.es)
    (hon : On c s1 L st.data) (hacc : Acc c a s1 [] st.data)
    (hit : IterLocals c s0.r.pc s0.r.steps s0.r.fp st.data.dmem)
    (hrbx : reg st.data .rbx = BitVec.ofNat 64 s0.r.pc)
    (hr13 : reg st.data .r13 = BitVec.ofNat 64 (s0.r.pc + 2))
    (hpc : st.pc = Host.addrOf (k + 3262)) :
    Eventually (step1 Host.exe) (OpSt k c a L s0) st := by
  set pc := s0.r.pc with hpcdef
  set m := st.data with hmdef
  have H := hon.held
  have hregs := fold_regs hf
  have hpcs : s.r.pc = pc := hregs.1
  have hco : CountsOk s.mem s.r := pass.cnt.fold hf
  have hPA := c.K.shared_plan _ _ _ _ _ H.shared
  have hpcLt : pc < c.plan.prog.size := pass.pcLt
  have hfits : c.plan.prog.size < 2 ^ 32 := hPA.fits
  obtain ⟨-, -, hpcs1, hpl1, hcnt0⟩ := H.taken
  have hpcPcs : pc < s1.pcs := by omega
  have hpcCap : pc < s1.hc.cap.toNat := by omega
  have hcap0 : s1.hc.cap ≠ 0 := fun h0 ↦ by simp [h0] at hpcCap
  -- The counts' block, the pc's count `v`.
  set b : Region := (s1.hc.ptr, 4 * s1.hc.cap.toNat) with hbdef
  have hb : b ∈ s1.hc.block 4 := by
    show b ∈ (if s1.hc.cap = 0 then [] else [(s1.hc.ptr, 4 * s1.hc.cap.toNat)])
    simp only [hcap0, ↓reduceIte, List.mem_singleton]
    exact hbdef
  have hbB : b ∈ s1.blocks := LS.mem_blocks_cnt hb
  have hnwb : NoWrap b.1 b.2 := H.disj.1 b (List.mem_append_right _ hbB)
  have hlim : s0.r.steps < maxSteps := pass.lim.2 ▸ pass.lim.1
  have hms : maxSteps < 2 ^ 32 - 1 := by
    show min (2 ^ 30 / 8) ((2 ^ 32 - 2) / 30) < 2 ^ 32 - 1; norm_num
  set v := s.r.bytecodeCount pc with hvdef
  have hv : v ≤ s0.r.steps := by have := hco.1.2.2 pc; rw [hregs.2.2] at this; exact this
  have hc0 : WordAt m.dmem (s1.hc.ptr + BitVec.ofNat 64 (4 * pc)) 4 v := by
    have := hcnt0 pc hpcPcs; rwa [hr1] at this
  -- The word `i` of the counts lies in the block; two words are apart.
  have hword : ∀ {i : Nat} {p : BitVec 64}, i < s1.hc.cap.toNat →
      InRange (s1.hc.ptr + BitVec.ofNat 64 (4 * i)) 4 p →
      InRange b.1 b.2 p ∧ p.toNat = s1.hc.ptr.toNat + 4 * i + (p.toNat - (s1.hc.ptr.toNat + 4 * i)) ∧
        s1.hc.ptr.toNat + 4 * i ≤ p.toNat ∧ p.toNat < s1.hc.ptr.toNat + 4 * i + 4 := by
    intro i p hi hp
    have hnw' := hnwb
    unfold NoWrap at hnw'
    simp only [hbdef] at hnw'
    have e : (s1.hc.ptr + BitVec.ofNat 64 (4 * i)).toNat = s1.hc.ptr.toNat + 4 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * i) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [inRange_iff (by rw [e]; omega), e] at hp
    refine ⟨?_, by omega, hp.1, hp.2⟩
    show InRange s1.hc.ptr (4 * s1.hc.cap.toNat) p
    rw [inRange_iff hnw']
    omega
  -- The op at the pc.
  set op := c.plan.prog[pc] with hop
  obtain ⟨htag, hmapOp, -⟩ := hPA.ops pc hpcLt
  obtain ⟨hnwOp, hrdOp⟩ := c.K.shared_ops _ _ _ _ _ H.shared pc hpcLt
  obtain ⟨hnwP, hrdP⟩ := c.K.shared_prog _ _ _ _ _ H.shared
  have hq8 : (addrOf (jtLabel 2), 24) ∈ roData :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨2, by simp, rfl⟩))
  -- The environment.
  set ex := cntEx c s1 pc with hex
  set env := c.env m ex [6, 7, 8] (Host.addrOf (k + 8339)).toBitVec with henv
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes) :=
    c.env_base_fixed _ _ _ _ c.fixedRegs_frame
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq hr0
  have hr5 : env.regions[5]? = some (s1.hc.ptr + BitVec.ofNat 64 (4 * pc), 4) :=
    c.env_base_ex m (j := 0) rfl
  have hr6 : env.regions[6]? = some (c.ph.program + 8#64, 16) := c.env_base_ex m (j := 1) rfl
  have hr7 : env.regions[7]? = some (c.ph.ops + BitVec.ofNat 64 (48 * pc), 48) :=
    c.env_base_ex m (j := 2) rfl
  have hr8 : env.regions[8]? = some (addrOf (jtLabel 2), 24) := c.env_base_ex m (j := 3) rfl
  have hb5 := Env.base_eq hr5
  have hb6 := Env.base_eq hr6
  have hb7 := Env.base_eq hr7
  have hb8 := Env.base_eq hr8
  -- A count byte is none of the fixed regions', the reads' or the read-only data's.
  have cntB : ∀ {p : BitVec 64}, InRange (s1.hc.ptr + BitVec.ofNat 64 (4 * pc)) 4 p →
      InRange b.1 b.2 p := fun hp ↦ (hword hpcCap hp).1
  have hcntOff := fun {p : BitVec 64} (hp : InRange (s1.hc.ptr + BitVec.ofNat 64 (4 * pc)) 4 p) ↦
    H.cnt_off hb (cntB hp)
  have hnw5 : NoWrap (s1.hc.ptr + BitVec.ofNat 64 (4 * pc)) 4 := by
    have hnw' := hnwb
    unfold NoWrap at hnw' ⊢
    simp only [hbdef] at hnw'
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * pc) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  -- The program's words: the ops' pointer and length.
  have hmapP : Mapped m.dmem (c.ph.program + 8#64) 16 := by
    intro i hi
    by_cases h8 : i < 8
    · exact hPA.opsPtr.1 i h8
    · have := hPA.opsLen.1 (i - 8) (by omega)
      rwa [show c.ph.program + 16#64 + BitVec.ofNat 64 (i - 8) =
        c.ph.program + 8#64 + BitVec.ofNat 64 i by
          rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          congr 2; omega] at this
  have hreadsOff : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n →
      (∀ j < n, c.K.reads (a + BitVec.ofNat 64 j)) → ∀ r ∈ c.fixedRegs, Apart a n r.1 r.2 :=
    fun hnw hn hr r hrm ↦ apart_of_forall hnw (hon.fixed_noWrap hrm) hn (c.fixedRegs_pos r hrm)
      fun j hj hin ↦ H.reads _ ⟨r, List.mem_append_left _ hrm, hin⟩ (hr j hj)
  -- The count's word apart from the reads and the read-only data.
  have hcntApart : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n →
      (∀ p, InRange a n p → c.K.reads p ∨ ∃ q ∈ roData, InRange q.1 q.2 p) →
      Apart (s1.hc.ptr + BitVec.ofNat 64 (4 * pc)) 4 a n :=
    fun hnw hn hr ↦ apart_of_forall hnw5 hnw (by decide) hn fun j hj hin ↦ by
      have hp := Hints.inRange_off0 (b := s1.hc.ptr + BitVec.ofNat 64 (4 * pc)) hj
      rcases hr _ hin with h | h
      · exact (hcntOff hp).2.2.1 h
      · exact (hcntOff hp).2.2.2.2.1 h
  have hPreads : ∀ p, InRange (c.ph.program + 8#64) 16 p → c.K.reads p := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off_eq hp
    exact hrdP j hj
  have hOreads : ∀ p, InRange (c.ph.ops + BitVec.ofNat 64 (48 * pc)) 48 p → c.K.reads p :=
    fun p hp ↦ by
      obtain ⟨j, hj, rfl⟩ := inRange_off_eq hp
      exact hrdOp j hj
  have hroQ := H.roOk _ hq8
  have hwf : env.WFRo := by
    refine hon.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) (fun j j' e e' hne hro hj hj' ↦ ?_)
    · simp only [hex, cntEx, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨hc0.1, hnw5⟩
      · exact ⟨hmapP, hnwP⟩
      · exact ⟨hmapOp, hnwOp⟩
      · exact ⟨hroQ.1, hroQ.2.1⟩
    · simp only [hex, cntEx, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact apart_of_forall hnw5 (hon.fixed_noWrap hr) (by simp) (c.fixedRegs_pos r hr)
          fun j hj hin ↦ (hcntOff (Hints.inRange_off0 hj)).1 r hr hin
      · exact hreadsOff hnwP (by decide) hrdP r hr
      · exact hreadsOff hnwOp (by decide) hrdOp r hr
      · exact (H.ro r (List.mem_append_left _ hr) _ hq8).symm
    · have hlt : ∀ {i : Nat} {x : Region}, ex[i]? = some x → i < 4 := fun h ↦ by
        have := (List.getElem?_eq_some_iff.mp h).1; simpa [hex, cntEx] using this
      have hj4 := hlt hj
      have hj4' := hlt hj'
      -- One of the two is the count's word, apart from the others.
      have key : ∀ {i : Nat} {x : Region}, i ≠ 0 → ex[i]? = some x →
          Apart (s1.hc.ptr + BitVec.ofNat 64 (4 * pc)) 4 x.1 x.2 := by
        intro i x hi hx
        have hi4 := hlt hx
        interval_cases i
        · exact absurd rfl hi
        · obtain rfl : x = (c.ph.program + 8#64, 16) := Option.some.inj (hx.symm.trans rfl)
          exact hcntApart (a := c.ph.program + 8#64) (n := 16) hnwP (by decide)
            fun p hp ↦ .inl (hPreads p hp)
        · obtain rfl : x = (c.ph.ops + BitVec.ofNat 64 (48 * pc), 48) :=
            Option.some.inj (hx.symm.trans rfl)
          exact hcntApart (a := c.ph.ops + BitVec.ofNat 64 (48 * pc)) (n := 48) hnwOp (by decide)
            fun p hp ↦ .inl (hOreads p hp)
        · obtain rfl : x = (addrOf (jtLabel 2), 24) := Option.some.inj (hx.symm.trans rfl)
          exact hcntApart (a := addrOf (jtLabel 2)) (n := 24) hroQ.2.1 (by decide)
            fun p hp ↦ .inr ⟨_, hq8, hp⟩
      have h0 : ∀ {x : Region}, ex[0]? = some x → x = (s1.hc.ptr + BitVec.ofNat 64 (4 * pc), 4) :=
        fun hx ↦ Option.some.inj (hx.symm.trans rfl)
      rcases hro with hro | hro <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hro
      · obtain rfl : j = 0 := by omega
        rw [h0 hj]
        exact key (Ne.symm hne) hj'
      · obtain rfl : j' = 0 := by omega
        rw [h0 hj']
        exact (key hne hj).symm
  -- The words the walk loads.
  have hsl : ∀ o, c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := fun o ↦ by
    simpa using (c.slot_add o 0).symm
  have hslot : ∀ {o v : Nat}, WordAt m.dmem (c.slot o) 8 v →
      env.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
    fun {o _} hw ↦ load_of_wordAt hb0 (by rw [hsl o]; exact hw)
  have add0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hRbx : m.regs.get64 .rbx = BitVec.ofNat 64 pc := hrbx
  have hPcs : env.load 0 (1456 + 8) 8 = BitVec.ofNat 64 s1.pcs :=
    hslot (hon.slot (w := (1456, 8, s1.pcs)) (by simp [slotWords]))
  have hCntP : env.load 0 (1376 + 8) 8 = s1.hc.ptr := by
    rw [hslot (hon.slot (w := (1376, 8, s1.hc.ptr.toNat)) (by simp [slotWords])),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hProg : env.load 0 (40 + 8) 8 = c.ph.program := by
    rw [hslot (hon.slot (w := (40, 8, c.ph.program.toNat)) (by simp [slotWords])),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hOps : env.load 6 0 8 = c.ph.ops := by
    rw [load_of_wordAt (o := 0) hb6 (by rw [add0]; exact hPA.opsPtr), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hLen : env.load 6 8 8 = BitVec.ofNat 64 c.plan.prog.size :=
    load_of_wordAt (o := 8) hb6
      (by rw [show c.ph.program + 8#64 + BitVec.ofNat 64 8 = c.ph.program + 16#64 by
            rw [BitVec.add_assoc]; rfl]; exact hPA.opsLen)
  have hV : env.load 5 0 4 = BitVec.ofNat 64 v := load_of_wordAt (o := 0) hb5 (by rw [add0]; exact hc0)
  have hTagW : WordAt m.dmem (c.ph.ops + BitVec.ofNat 64 (48 * pc) + BitVec.ofNat 64 0) 1 (opTag op) := by
    rw [add0]; exact htag
  have hTag : env.load 7 0 1 = BitVec.ofNat 64 (opTag op) := load_of_wordAt hb7 hTagW
  have htag6 : opTag op < 6 := opTag_lt op
  have hTagN : (dOpTag.eval env).toNat = opTag op := by
    show (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.zext .W8) .W32 (env.load 7 0 1))).toNat = _
    have h0 : (env.load 7 0 1).toNat = opTag op := by
      rw [hTag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [zext8_toNat (by rw [zext8_toNat (by omega), h0]; omega), zext8_toNat (by omega), h0]
  have hTagV : dOpTag.eval env = BitVec.ofNat 64 (opTag op) :=
    BitVec.eq_of_toNat_eq (by rw [hTagN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hOpOff : dOpOff.eval env = BitVec.ofNat 64 (48 * pc) := by
    show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (m.regs.get64 .rbx)
      (BinOp.apply .mul .W64 (m.regs.get64 .rbx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = _
    rw [hRbx]
    exact dOpOff_eval (by omega)
  -- The walk's state.
  have hm : Match env dCntS m := by
    refine hon.handler_match (fun l hl ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
      (fun w hw ↦ by cases hw) (fun q hq ↦ ?_)
    · simp only [List.mem_singleton] at hl
      subst hl
      exact hb8
    · simp only [List.mem_singleton] at hq
      subst hq
      show (dOpTag.eval env).toNat < 6
      rw [hTagN]; exact htag6
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show BinOp.apply .add .W64 (env.load 0 (1376 + 8) 8)
          (BinOp.apply .mul .W64 (m.regs.get64 .rbx) (BitVec.ofNat 64 4)) = env.base 5 + BitVec.ofInt 64 0
        rw [hCntP, hRbx, hb5]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [mul4]; simp
      · show env.load 0 (40 + 8) 8 = env.base 6 + BitVec.ofInt 64 (-8)
        rw [hProg, hb6, BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 0#64 by decide,
          BitVec.add_zero]
      · show BinOp.apply .add .W64 (env.load 6 0 8) (dOpOff.eval env) = env.base 7 + BitVec.ofInt 64 0
        rw [hOps, hOpOff, hb7]
        simp only [BinOp.apply, low_W64, ext_W64]
        simp
  -- The new counts.
  set f : Nat → Nat := fun i ↦ if i = pc then v + 1 else s.r.bytecodeCount i with hfdef
  have hv1 : v + 1 < 2 ^ 32 := by omega
  obtain ⟨hmem2, hr15, hr10, hr9, hrbx2, hr8, hrbp2, hr14, hrax, hrcx, hr13', hrsp2, hww, hff⟩ :=
    dispCnt_S2
  refine walk_then hpl wDispCnt hwf ⟨rfl, rfl, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_, fun st' ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_,
      fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
  · -- The counts' bound: `pc < pcs`.
    exfalso
    have hc' : (CmpOp.apply .ult .W64 (env.load 0 (1456 + 8) 8) (m.regs.get64 .rbx) ||
        CmpOp.apply .eq .W64 (env.load 0 (1456 + 8) 8) (m.regs.get64 .rbx)) = true := hc
    rw [hPcs, hRbx, cmpLe_false (by have := s1.hc.cap.isLt; omega) (by omega) hpcPcs] at hc'
    cases hc'
  · -- The ops' bound: `pc < prog.size`.
    exfalso
    have hc' : (CmpOp.apply .ult .W64 (env.load 6 8 8) (m.regs.get64 .rbx) ||
        CmpOp.apply .eq .W64 (env.load 6 8 8) (m.regs.get64 .rbx)) = true := hc
    rw [hLen, hRbx, cmpLe_false (by omega) (by omega) hpcLt] at hc'
    cases hc'
  -- The jump.
  have hk : Kept m.dmem st'.data.dmem := hm'.kept_ro hwf
  have hs : SameOutside m.dmem st'.data.dmem (limW env [(0, 1272, 1280), (5, 0, 4)]) :=
    hm'.sameOutside_within hwf hww
  have hsp := hon.spills_ok (ex := ex) (ret := (Host.addrOf (k + 8339)).toBitVec) hff
  have hnwF := hon.frame_noWrap
  have hW : ∀ p, limW env [(0, 1272, 1280), (5, 0, 4)] p →
      limW env [(0, 1272, 1280)] p ∨ InRange (s1.hc.ptr + BitVec.ofNat 64 (4 * pc)) 4 p := by
    rintro p ⟨q, hq, bb, sz, hbb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨_, List.mem_singleton_self _, bb, sz, hbb, h1, h2⟩
    · right
      dsimp only at hbb h1 h2
      rw [hr5, Option.some.injEq, Prod.mk.injEq] at hbb
      obtain ⟨rfl, rfl⟩ := hbb
      have hnw' := hnw5
      unfold NoWrap at hnw'
      rw [inRange_iff hnw']
      omega
  have hframe0 : ∀ p, limW env [(0, 1272, 1280)] p → InRange (c.R - 8#64) frameBytes p := by
    rintro p ⟨q, hq, bb, sz, hbb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    dsimp only at hbb h1 h2
    rw [hr0, Option.some.injEq, Prod.mk.injEq] at hbb
    obtain ⟨rfl, rfl⟩ := hbb
    have hnw' := hnwF
    unfold NoWrap at hnw'
    rw [inRange_iff hnw']
    have : frameBytes = 2696 := rfl
    omega
  have hfrR : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hfpc : f pc = v + 1 := by simp [hfdef]
  have hfne : ∀ i, i ≠ pc → f i = s.r.bytecodeCount i := fun _ hi ↦ by simp [hfdef, hi]
  -- The counts' words after the write: the pc's one more, the others kept.
  have hcnt : ∀ i < s1.pcs, WordAt st'.data.dmem (s1.hc.ptr + BitVec.ofNat 64 (4 * i)) 4 (f i) := by
    intro i hi
    by_cases hip : i = pc
    · rw [hip, hfpc]
      have hbw := hm'.bytesAt_write hr5 (o := 0) (n := 4) (le_refl _)
        (v := .bin .add .W32 (.load 5 0 4) (.lit 1)) (fun j hj ↦ by rw [hmem2]; interval_cases j <;> rfl)
      have he : (Sym.bin .add .W32 (.load 5 0 4) (.lit 1)).eval env = BitVec.ofNat 64 (v + 1) := by
        show BinOp.apply .add .W32 (env.load 5 0 4) (BitVec.ofNat 64 1) = _
        rw [hV, add32_one hv1]
      rw [he, add0] at hbw
      have hw4 := wordAt4_of_byteOf' (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hv1) hbw
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw4
    · have hiCap : i < s1.hc.cap.toNat := by omega
      have h0 := hcnt0 i hi
      rw [hr1] at h0
      rw [hfne i hip]
      refine wordAt_keep h0 fun p hp ↦ hs p fun hw ↦ ?_
      have hpi := hword hiCap hp
      rcases hW p hw with h0' | h5
      · exact (H.cnt_off hb hpi.1).1 c.frameReg hfrR (hframe0 p h0')
      · have hpc' := hword hpcCap h5
        exact hip (by omega)
  have hWo : ∀ p, limW env [(0, 1272, 1280), (5, 0, 4)] p →
      (InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s1 p ∧ ¬ slotBytes c p) ∨ InRange b.1 b.2 p :=
    fun p hp ↦ (hW p hp).elim (fun h0 ↦ .inl ⟨hframe0 p h0, (hsp p h0).1.2⟩) (fun h5 ↦ .inr (cntB h5))
  have hrsp' : rspOf st'.data = c.R := by
    have := hm'.regs .rsp _ hrsp2
    show st'.data.regs.get64 .rsp = c.R
    rw [this]
    exact (eval_ptr hr0 8).trans (BitVec.sub_add_cancel _ _)
  have hdf' : st'.data.df = false := hm'.df.trans hon.df
  have hon' := hon.of_cnt hrsp' hdf' hk hb hs hWo hcnt
  have hstep := Step.of_cnt hon hk hs (fun p hp ↦ (hWo p hp).elim
    (fun h ↦ ⟨c.frameReg, List.mem_append_left _ hfrR, h.1⟩)
    (fun h ↦ ⟨b, List.mem_append_right _ hbB, h⟩)) f
  have hkeepL : KeepsLocals c true m st'.data := fun p hp ↦ hs p fun hw ↦
    (hW p hw).elim (fun h0 ↦ (hsp p h0).2 hp) (fun h5 ↦ H.block_not_local hbB (cntB h5) hp)
  -- The op's bytes are kept: none of the frame's or the counts'.
  have hOpKeep : ∀ p, InRange (c.ph.ops + BitVec.ofNat 64 (48 * pc)) 48 p →
      st'.data.dmem.get? p = m.dmem.get? p := fun p hp ↦ hs p fun hw ↦ by
    have hr : c.K.reads p := hOreads p hp
    rcases hW p hw with h0 | h5
    · exact (hsp p h0).1.2.1 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hr))))))))))
    · exact (hcntOff h5).2.2.1 hr
  have opWord : ∀ {o n : Nat}, o + n ≤ 48 → n ≤ 8 →
      WordAt st'.data.dmem (c.ph.ops + BitVec.ofNat 64 (48 * pc) + BitVec.ofNat 64 o) n
        (env.load 7 o n).toNat := by
    intro o n hle hn
    have hmap : Mapped env.mem0 (c.ph.ops + BitVec.ofNat 64 (48 * pc) + BitVec.ofNat 64 o) n :=
      fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hmapOp (o + i) (by omega)
    exact wordAt_keep (wordAt_load hb7 hmap hn) fun p hp ↦
      hOpKeep p (Hints.inRange_sub hle hp)
  have hreg : ∀ {r : Reg64} {x : Sym}, wDispCnt.S2.reg r = some x → reg st'.data r = x.eval env :=
    fun h ↦ hm'.regs _ _ h
  have hlt8 : ∀ {o : Nat}, o + 1 ≤ 48 → (env.load 7 o 1).toNat < 256 := fun h ↦ by
    have := lt_of_wordAt (opWord (n := 1) h (by omega))
    simpa using this
  -- The jump's target.
  obtain ⟨-, -, hent⟩ := H.jt k hpl 2 (by decide)
  obtain ⟨w, hvw, hvt⟩ := hent (opTag op) (by simpa [jtSize] using htag6)
  have hJ : dCntJmp.eval env = (Host.addrOf (k + jtTarget 2 (opTag op))).toBitVec := by
    have hmul : (Sym.bin .mul .W64 dOpTag (.lit 4)).eval env = BitVec.ofNat 64 (4 * opTag op) := by
      show BinOp.apply .mul .W64 (dOpTag.eval env) (BitVec.ofNat 64 4) = _
      rw [hTagV]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact mul4 _
    have hld : env.load 8 (0 + (BitVec.ofNat 64 (4 * opTag op)).toNat) 4 = BitVec.ofNat 64 w.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
      exact load_of_wordAt hb8 hvw
    have hsx : UnOp.apply (.sext .W32) .W64 (BitVec.ofNat 64 w.toNat) = w.signExtend 64 := by
      show ext .W64 ((low .W32 (BitVec.ofNat 64 w.toNat)).signExtend 64) = _
      have : low .W32 (BitVec.ofNat 64 w.toNat) = w := by
        apply BitVec.eq_of_toNat_eq
        simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have := w.isLt
        omega
      rw [this, ext_W64]
    show BinOp.apply .add .W64 (Kraken.Labels.label! (jtLabel 2)).toBitVec
      (UnOp.apply (.sext .W32) .W64
        (env.load 8 (0 + ((Sym.bin .mul .W64 dOpTag (.lit 4)).eval env).toNat) 4)) = _
    rw [hmul, hld, hsx, add64_eval]
    exact hvt
  -- The loop's state at the handler's entry.
  have hpcs' : s.r.pc = pc := hpcs
  have hfeq : f = fun i ↦ if i = s.r.pc then s.r.bytecodeCount i + 1 else s.r.bytecodeCount i := by
    funext i
    rw [hpcs']
    by_cases hi : i = pc
    · rw [hi]
    · simp [hfne i hi, hi]
  have hfrom : (s1.mem, { s1.r with bytecodeCount := f }) = opFrom s.mem s.r := by
    rw [opFrom, hm1, hr1, hfeq]
  have hgetOp : c.plan.prog[s.r.pc]! = op := by
    rw [hpcs', getElem!_pos c.plan.prog pc hpcLt]
  have hcount : WordAt st'.data.dmem (c.slot 1264) 8 v := by
    have hbw := hm'.bytesAt_write hr0 (o := 1264 + 8) (n := 8) (by decide)
      (v := .load 5 0 4) (fun j hj ↦ by rw [hmem2]; interval_cases j <;> rfl)
    rw [hsl 1264, show (Sym.load 5 0 4).eval env = env.load 5 0 4 from rfl, hV] at hbw
    have := ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf hbw
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have hst0 : s.r.steps = s0.r.steps := hregs.2.2
  have hs1pc : s1.r.pc = pc := by rw [hr1, hpcs']
  refine .done _ ⟨{ s1 with r := { s1.r with bytecodeCount := f } }, s.mem, s.r, op, pass, hf,
    hgetOp, hfrom, hks, hes, ⟨hon', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hacc.step hon hstep, ?_⟩
  · show IterLocals c s1.r.pc s1.r.steps s1.r.fp st'.data.dmem
    rw [hs1pc, hr1, hst0, hregs.2.1]
    exact hit.keep hkeepL
  · show s1.r.pc < c.plan.prog.size
    rw [hs1pc]; exact hpcLt
  · show OpIns op (ProverAsm.Model.Trace.insAt c.prog s1.r.pc)
    rw [hs1pc]; exact pass.ins pc hpcLt
  · show c.plan.prog[s1.r.pc]? = some op
    rw [hs1pc]; exact Array.getElem?_eq_getElem hpcLt
  · show OpRegs st'.data.dmem c.ph.ops s1.r.pc st'.data
    rw [hs1pc]
    have w0 := opWord (o := 0) (n := 1) (by omega) (by omega)
    rw [add0] at w0
    refine ⟨by rw [hreg hrax]; exact hOps, by rw [hreg hrcx]; exact hOpOff,
      by rw [hreg hr13']; exact hr13, fun i hi ↦ hk _ (hmapOp i hi), ?_, ?_,
      by rw [hreg hr9]; exact opWord (o := 4) (n := 4) (by omega) (by omega),
      by rw [hreg hrbx2]; exact opWord (o := 8) (n := 8) (by omega) (by omega),
      by rw [hreg hr8, hreg hrbx2]; exact shr_eq _,
      by rw [hreg hrbp2]; exact opWord (o := 16) (n := 8) (by omega) (by omega),
      by rw [hreg hr14]; exact opWord (o := 24) (n := 8) (by omega) (by omega)⟩
    · rw [hreg hr15]
      show WordAt _ _ 1 (UnOp.apply (.zext .W8) .W32 (env.load 7 0 1)).toNat
      rw [zext8_toNat (hlt8 (by omega))]
      exact w0
    · rw [hreg hr10]
      show WordAt _ _ 1 (UnOp.apply (.zext .W8) .W32 (env.load 7 1 1)).toNat
      rw [zext8_toNat (hlt8 (by omega))]
      exact opWord (o := 1) (n := 1) (by omega) (by omega)
  · show NoWrap (c.ph.ops + BitVec.ofNat 64 (48 * s1.r.pc)) 48 ∧
      ∀ j < 48, c.K.reads (c.ph.ops + BitVec.ofNat 64 (48 * s1.r.pc) + BitVec.ofNat 64 j)
    rw [hs1pc]; exact ⟨hnwOp, hrdOp⟩
  · show WordAt st'.data.dmem (c.slot 1264) 8 (f s1.r.pc - 1)
    rw [hs1pc, hfpc, Nat.add_sub_cancel]
    exact hcount
  · show s1.mem.CountsLe ∧ s1.mem.counts ≤ 30 * s1.r.steps ∧ (∀ i, f i ≤ s1.r.steps + 1) ∧
      s1.r.steps < maxSteps
    rw [hm1, hr1, hst0]
    have hst := hco.1.2.1
    rw [hst0] at hst
    refine ⟨hco.1.1, by rw [counts_gGrow]; exact hst, fun i ↦ ?_, hlim⟩
    by_cases hi : i = pc
    · rw [hi, hfpc]; omega
    · rw [hfne i hi]; have := hco.1.2.2 i; omega
  · -- The counts: the hints keep them, the pc's one more.
    show s1.mem.cnt = esCnt s1.es ∧ f = cntBump (esBc s1.es) s1.r.pc
    obtain ⟨hc, -, hb⟩ := fold_counts hf
    refine ⟨by rw [hm1, ProverAsm.Model.Execute.Mem.cnt_gGrow, hc, hes, pass.rows.1], ?_⟩
    rw [hfeq, hs1pc, hes, hpcs']
    funext i
    unfold cntBump
    rw [hb, pass.rows.2]
    by_cases hi : i = pc
    · rw [hi]
    · simp [hi]
  · show s1.mem.Clean
    rw [hm1]; exact hco.2.gGrow _
  · have hz := opFrom_sizes pass.sizes hf hst0
    rw [← hfrom, ← hks] at hz
    exact hz
  · rw [hpc']
    show Int64.ofBitVec (dCntJmp.eval env) = _
    rw [hJ, Int64.ofBitVec_toBitVec]

/-! ## The g-power table's cover -/

/-- **The dispatch** (`.LBB484_544`, 3251), from `DispSt`: `g_grow(max(pc + 2, fp))`, through
`GPow::extend` where the stride is not covered, then `cnt_step` to the op's handler. -/
theorem disp_to {G : MachineState → Prop} (hpl : Placed ExecuteMem.code k) (hbaby : BabyBlocksPos) {s0 : LS} {st : MachineState} (h : DispSt k c a L s0 st)
    (hG : ∀ st, OpSt k c a L s0 st → G st)
    (hext : ∀ s : LS, (c.plan.hintsAt s0.r.pc).foldlM hintStep (s0.mem, s0.r) = .ok (s.mem, s.r) →
      s.mem.g.strides.size ≤ max (s0.r.pc + 2) s0.r.fp / ProverAsm.Model.Hints.stride →
      MemExtendSpec c.rt c.S ∧ ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → G st) :
    Eventually (step1 Host.exe) G st := by
  obtain ⟨hpc, s, pass, hf, same, hon, hit, hrbp, hacc⟩ := h
  set pc := s0.r.pc with hpcdef
  set m := st.data with hmdef
  have H := hon.held
  have hregs := fold_regs hf
  have hPA := c.K.shared_plan _ _ _ _ _ H.shared
  have hpcLt : pc < c.plan.prog.size := pass.pcLt
  have hfits : c.plan.prog.size < 2 ^ 32 := hPA.fits
  have hfpLt : s0.r.fp < 2 ^ 32 := u32_of_cell pass.fpLt
  set U := max (pc + 2) s0.r.fp with hUdef
  have hU64 : U < 2 ^ 64 := by omega
  have hUI : U < ProverAsm.Model.Hints.maxIndex := Nat.max_lt.mpr
    ⟨Nat.lt_trans (Nat.add_lt_add_right hpcLt 2) (c.K.shared_size _ _ _ _ _ H.shared),
      Nat.lt_of_lt_of_le pass.fpLt ProverAsm.Model.Execute.maxCells_le_maxIndex⟩
  set N := s.mem.g.strides.size with hNdef
  -- The environment.
  set env := c.env m [] [] (Host.addrOf (k + 6636)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes) :=
    c.env_base_fixed _ _ _ _ c.fixedRegs_frame
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq hr0
  have hb2 : env.base 2 = c.ma := Env.base_eq (c.env_base_fixed m [] [] _ (j := 2) rfl)
  have hsl : ∀ o, c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := fun o ↦ by
    simpa using (c.slot_add o 0).symm
  have hslot : ∀ {o v : Nat}, WordAt m.dmem (c.slot o) 8 v →
      env.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
    fun {o _} hw ↦ load_of_wordAt hb0 (by rw [hsl o]; exact hw)
  have h432 := hit.2.2.1
  have h48 := hit.2.2.2.2.1
  have hLpc : env.load 0 (432 + 8) 8 = BitVec.ofNat 64 pc := hslot h432
  have hLfp : env.load 0 (48 + 8) 8 = BitVec.ofNat 64 s0.r.fp := hslot h48
  have hLN : env.load 2 64 8 = BitVec.ofNat 64 N :=
    load_of_wordAt hb2 (by
      rw [show c.ma + BitVec.ofNat 64 64 = c.ma + 48#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
      exact H.mem.gpow.1.2.2.1)
  have hNlt : N < 2 ^ 64 := by
    have := lt_of_wordAt H.mem.gpow.1.2.2.1; simpa using this
  have hPc2 : dPc2.eval env = BitVec.ofNat 64 (pc + 2) := by
    show BinOp.apply .add .W64 (env.load 0 (432 + 8) 8) (BitVec.ofNat 64 2) = _
    rw [hLpc]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have hUpto : dUpto.eval env = BitVec.ofNat 64 U := by
    show (if (!(CmpOp.apply .ult .W64 (env.load 0 (48 + 8) 8) (dPc2.eval env)) &&
        !(CmpOp.apply .eq .W64 (env.load 0 (48 + 8) 8) (dPc2.eval env))) = true
      then env.load 0 (48 + 8) 8 else dPc2.eval env) = _
    rw [hLfp, hPc2]
    exact selMax_eval (by omega) (by omega)
  have hExt : dExt.eval env = !decide (U / 64 < N) := by
    show (!(CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (dUpto.eval env) (BitVec.ofNat 64 6))
      (env.load 2 64 8))) = _
    rw [hUpto, hLN, shr_ofNat hU64 6 (by omega), ult_eval (by omega) hNlt]
    rfl
  have hptr2 : (Sym.ptr 2 0).eval env = c.ma := by
    show env.base 2 + BitVec.ofInt 64 0 = c.ma
    rw [hb2]; simp
  have hm : Match env (handlerS [] [] [(.rbp, .ptr 2 0)] []) m :=
    hon.handler_match (by simp) (by simp) (fun q hq ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      exact hrbp.trans hptr2.symm) (by simp) (by simp)
  have hLpc' : (Sym.load 0 440 8).eval env = BitVec.ofNat 64 pc := hLpc
  have hmodel : s.mem.gGrow U = s.mem.gGrow (max (s.r.pc + 2) s.r.fp) := by
    rw [hregs.1, hregs.2.1]
  refine walk_then hpl wDispGrow hwf ⟨rfl, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- The stride not covered: `GPow::extend(&mut m.g, upto)`.
    have hcov : N ≤ U / ProverAsm.Model.Hints.stride := by
      have hc' : dExt.eval env = true := hc
      rw [hExt] at hc'
      have : ¬ U / 64 < N := by simpa using hc'
      show N ≤ U / 64
      omega
    obtain ⟨hmem0, hrdi0, hrsi0, hrsp0, hrbx0, hr130, hww0, hff0⟩ := dispGrow_S0
    obtain ⟨hext, hstop⟩ := hext s hf hcov
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
    have hs1 : SameOutside m.dmem st1.data.dmem (limW env [(0, 0, 8)]) :=
      hm1.sameOutside_within hwf hww0
    have hsp := hon.spills_ok (ex := []) (ret := (Host.addrOf (k + 6636)).toBitVec) hff0
    have hrsp1 : rspOf st1.data = c.R - 8#64 := by
      show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp0]
      show env.base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]; simp
    have hdf1 : st1.data.df = false := hm1.df.trans hon.df
    have P := hon.memCallPre hrsp1 hdf1 hk1 hs1 fun p hp ↦ ⟨(hsp p hp).1.1, (hsp p hp).1.2.1⟩
    have hrdi1 : reg st1.data .rdi = c.ma + 48#64 := by
      show st1.data.regs.get64 .rdi = _
      rw [hm1.regs .rdi _ hrdi0]
      show env.base 2 + BitVec.ofInt 64 48 = _
      rw [hb2]; rfl
    have hrsi1 : (reg st1.data .rsi).toNat = U := by
      show (st1.data.regs.get64 .rsi).toNat = _
      rw [hm1.regs .rsi _ hrsi0, hUpto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hU64]
    refine call_leafS (env := env) (Stp := ProverX64V3Clmul.Runtime.AllocAbort) hpc1 (hext s.σ s.hm s.mem s.tb c.ma)
      ⟨P, hrdi1, by rw [hrsi1]; exact hcov, by rw [hrsi1]; exact hUI⟩
      (fun st2 hpc2 hrsp2 hQ ↦ ?_) (fun st h ↦ .done _ (hstop st h))
    simp only [hrsi1] at hQ
    have hsaved : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := by
      obtain ⟨-, _, _, _, hrp, -⟩ := hQ
      exact hrp.1.1
    have hrsp2' : rspOf st2.data = c.R := by
      rw [hrsp2, hrsp1]; exact BitVec.sub_add_cancel _ _
    obtain ⟨σ', hm', tb', hon2, hstep2, -, hkeep2⟩ :=
      hon.of_memCall hrsp1 hk1 hs1 (fun p hp ↦ (hsp p hp).1) hQ (fun p hp ↦ hp.elim) hrsp2' hbaby
    -- Back to 3262.
    set env2 := c.env st2.data [] [] 0 with henv2
    have hwf2 : env2.WFRo := hon2.env_wf (by simp) (by simp) (by simp)
    have hm2 : Match env2 (handlerS [] [] [] []) st2.data :=
      hon2.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨hmem3, hrsp3, hrbx3, hr133⟩ := dispBack_S0
    refine walk_then hpl wDispBack hwf2 ⟨trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 hmem3
    have hon3 := hon2.congr hd3 ((hm3.regs .rsp _ hrsp3).trans (hm2.regs .rsp _ rfl).symm)
      (hm3.df.trans hm2.df.symm)
    have hkeepL : KeepsLocals c true m st3.data := fun p hp ↦ by
      rw [hd3, hkeep2 p (local_above' hon.frame_noWrap hp) id]
      exact hs1 p fun hw ↦ (hsp p hw).2 hp
    have hrbx : reg st3.data .rbx = BitVec.ofNat 64 pc := by
      show st3.data.regs.get64 .rbx = _
      rw [hm3.regs .rbx _ hrbx3]
      show st2.data.regs.get64 .rbx = _
      rw [hsaved .rbx rfl, hm1.regs .rbx _ hrbx0]
      exact hLpc'
    have hr13 : reg st3.data .r13 = BitVec.ofNat 64 (pc + 2) := by
      show st3.data.regs.get64 .r13 = _
      rw [hm3.regs .r13 _ hr133]
      show st2.data.regs.get64 .r13 = _
      rw [hsaved .r13 rfl, hm1.regs .r13 _ hr130]
      exact hPc2
    refine Eventually.mono ?_ hG
    exact cnt_step hpl (s1 := { s with σ := σ', mem := s.mem.gGrow U, hm := hm', tb := tb' }) pass hf
      hmodel rfl same.1 same.2.1 hon3 ((hacc.step hon hstep2).congr hd3)
      (hit.keep hkeepL) hrbx hr13 hpc3
  · -- The stride covered: on to 3262.
    have hcov : U / ProverAsm.Model.Hints.stride < N := by
      have hc' : dExt.eval env = false := hc
      rw [hExt] at hc'
      show U / 64 < N
      simpa using hc'
    obtain ⟨hmem1, hrsp1, hrbx1, hr131⟩ := dispGrow_S1
    have hd : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem1
    have hon1 := hon.congr hd ((hm1.regs .rsp _ hrsp1).trans (hm.regs .rsp _ rfl).symm)
      (hm1.df.trans hm.df.symm)
    have hrbx : reg st1.data .rbx = BitVec.ofNat 64 pc := (hm1.regs .rbx _ hrbx1).trans hLpc'
    have hr13 : reg st1.data .r13 = BitVec.ofNat 64 (pc + 2) := (hm1.regs .r13 _ hr131).trans hPc2
    refine Eventually.mono ?_ hG
    exact cnt_step hpl (s1 := s) pass hf
      ((gGrow_of_covered s.mem hcov).symm.trans hmodel) rfl same.1 same.2.1 hon1 (hacc.congr hd)
      (by rw [hd]; exact hit) hrbx hr13 hpc1

/-- **The dispatch** (3251): the op's handler, or a stop of `GPow::extend`. -/
theorem disp_step {W : Prop} (hpl : Placed ExecuteMem.code k) (hext : MemExtendSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s0 : LS} {st : MachineState} (h : DispSt k c a L s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ OpSt k c a L s0 st ∨ WStop W c a st) st :=
  disp_to hpl hbaby h (fun _ ↦ .inl) fun _ _ _ ↦ ⟨hext, fun _ h ↦ .inr h⟩

/-- **`Pieces.disp`**, given `GPow::extend`'s contract. -/
theorem disp_piece {W : Prop} {K : MemWalkKit} {rt : Runtime} {S : Nat} (hpl : Placed ExecuteMem.code k)
    (hext : MemExtendSpec rt S) (hbaby : BabyBlocksPos) :
    ∀ (c : Ctx) a L s0 st, c.K = K → c.rt = rt → c.S = S → DispSt k c a L s0 st →
      Eventually (step1 Host.exe) (fun st ↦ OpSt k c a L s0 st ∨ WStop W c a st) st :=
  fun _ _ _ _ _ _ hrt hS h ↦ disp_step hpl (by rw [hrt, hS]; exact hext) hbaby h

end

end

#guard_axioms disp_piece

end ProverX64V3Clmul.Execute.WalkMem
