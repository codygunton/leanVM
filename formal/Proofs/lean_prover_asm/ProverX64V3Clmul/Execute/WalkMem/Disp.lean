module

public import ProverX64V3Clmul.Execute.WalkMem.DispWalks
public import ProverX64V3Clmul.Execute.WalkMem.DispModel
public import ProverX64V3Clmul.Execute.WalkMem.DispCount
public import ProverX64V3Clmul.Execute.WalkMem.Head
public import ProverX64V3Clmul.Execute.WalkMem.Back
public import ProverX64V3Clmul.Execute.WalkMem.Callees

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
    Eventually (step1 Host.exe) (fun st ↦ OpSt k c a L s0 st ∨ AtStop st) st := by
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
  have hbB : b ∈ s1.blocks := LS.mem_blocks_cnt hb
  have hnwb : NoWrap b.1 b.2 := H.disj.1 b (List.mem_append_right _ hbB)
  have hlim : s0.r.steps < maxSteps := pass.lim.2 ▸ pass.lim.1
  have hms : maxSteps < 2 ^ 32 - 1 := by
    show min (2 ^ 30 / 8) ((2 ^ 32 - 2) / 30) < 2 ^ 32 - 1; norm_num
  set v := s.r.bytecodeCount pc with hvdef
  have hv : v ≤ s0.r.steps := by have := hco.2.2 pc; rw [hregs.2.2] at this; exact this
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
  sorry

end

end

end ProverX64V3Clmul.Execute.WalkMem
