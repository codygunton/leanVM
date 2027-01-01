module

public import ProverX64V3Clmul.Execute.WalkMem.HeadWalks
public import ProverX64V3Clmul.Execute.WalkMem.Run
public import ProverX64V3Clmul.Execute.WalkMem.Top

/-!
# `walk::<Mem>`'s loop head (x86-64)

`Pieces.head`, from the head's walks (`HeadWalks.lean`). Every stage keeps the loop's state `s`
(`HeadCore`): the head writes only the iteration's locals and the `Mem`'s pc (`On.headLeaf`).

- `head_A`: the halt test; the halt's write-back (`ExitSt`), `HaltOutsideMain`, or `.LBB484_5`;
- `head_B`: `at[pc]` and the stop's tag.

The stop's stages are `HeadStop.lean`'s, the errors `HeadErr.lean`'s, the pass's start and the
assembly (`head_piece`, `Pieces.head`) `HeadPass.lean`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Run Plan Stop walk walkEmits walkHead maxSteps PlanWF)

@[expose] public section

/-! ## Evaluation -/

theorem low32_ofNat {x : Nat} (hx : x < 2 ^ 32) : (low .W32 (BitVec.ofNat 64 x)).toNat = x := by
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem low64_ofNat {x : Nat} (hx : x < 2 ^ 64) : (low .W64 (BitVec.ofNat 64 x)).toNat = x := by
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ult32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, BitVec.ult, low32_ofNat hx, low32_ofNat hy]

theorem eq32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, low32_ofNat hx,
    low32_ofNat hy]

theorem ult64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, BitVec.ult, low64_ofNat hx, low64_ofNat hy]

theorem eq64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, low64_ofNat hx,
    low64_ofNat hy]

theorem trunc32_ofNat {x : Nat} (hx : x < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem lit_eval [Kraken.Labels] (env : Env) (v : Nat) : (Sym.lit v).eval env = BitVec.ofNat 64 v := rfl

/-! ## The frame's words -/

section
variable [Host] {c : Ctx}

/-- A slot's word, as a walk's load from region `0`, for any extra regions. -/
theorem load_slot' {m : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {o n v : Nat} (h : WordAt m.dmem (c.slot o) n v) :
    (c.env m ex ro ret).load 0 (o + 8) n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
  have hb : (c.env m ex ro ret).base 0 = c.R - 8#64 :=
    Env.base_eq (c.env_base_fixed m ex ro ret c.fixedRegs_frame)
  rw [hb, ← h.2]
  congr 2
  have := c.slot_add o 0
  simpa using this.symm

/-- **A slot's word a leaf wrote**: the `n` bytes at `o + 8` of region `0` are `v`'s. -/
theorem slot_write {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes)) {o n : Nat} {v : Sym}
    (hfw : ∀ j < n, findWrite 0 (o + 8 + j) S.mem = some (v, j)) (ho : o + 8 + n ≤ frameBytes)
    (hv : (v.eval env).toNat < 256 ^ n) : WordAt m.dmem (c.slot o) n (v.eval env).toNat := by
  have hb := hm.bytesAt_write hr0 (o := o + 8) (n := n) ho hfw
  have e : c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := by simpa using (c.slot_add o 0).symm
  rw [e] at hb
  refine ProverAsm.Runtime.wordAt_of_digits hv fun i hi ↦ ?_
  have := hb i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [this, Sym.byteOf, Nat.pow_mul]

omit [Host] in
/-- **A slot a leaf did not write**: memory outside the leaf's write ranges `lim` (region `0`'s
missing the slot, region `2`'s off the frame) agrees on the slot. -/
theorem slot_kept {env : Env} {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside d d' fun a ↦ ∃ q ∈ lim, ∃ b sz, env.regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + q.2.2)
    (hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes))
    (hr2 : env.regions[2]? = some (c.ma, memBytes))
    (hnw : NoWrap (c.R - 8#64) frameBytes)
    (hap : Apart (c.R - 8#64) frameBytes c.ma memBytes) {o n : Nat}
    (ho : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hlim : ∀ q ∈ lim, (q.1 = 0 ∧ (q.2.2 ≤ o + 8 ∨ o + 8 + n ≤ q.2.1)) ∨
      (q.1 = 2 ∧ q.2.2 ≤ memBytes)) :
    ∀ p, InRange (c.slot o) n p → d'.get? p = d.get? p := by
  intro p hp
  have hpr := slot_range hnw ho hn hp
  refine hs p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  unfold NoWrap at hnw
  unfold Apart at hap
  rcases hlim q hq with ⟨hq0, hq⟩ | ⟨hq2, hq⟩
  · rw [hq0, hr0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    omega
  · rw [hq2, hr2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hF : frameBytes = 2696 := rfl
    omega

end

/-! ## The head's states -/

section
variable [Host] (k : Nat) (c : Ctx) (a : Start) (L : Nat)

/-- **Where the head goes**, from `n` steps: the write-back, the error exit, a stop, or a pass's
first state, the pc's words in place. -/
def HeadGoal (n : Nat) (st : MachineState) : Prop :=
  ExitSt k c a L st ∨ ErrSt k c a L st ∨ WStop c.Wide c a st ∨
    ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k (c.withPc (some s0.r.pc)) a L s0 0 st ∨
      DispSt k (c.withPc (some s0.r.pc)) a L s0 st)

/-- **Where a pass begins**, from the head's state `s`: a stop, the hint loop's body, or the
dispatch. -/
def PassGoal (s : LS) (st : MachineState) : Prop :=
  WStop c.Wide c a st ∨ TopSt k c a L s 0 st ∨ DispSt k c a L s st

/-- **What every stage of the head keeps**: the loop's state `s`, its run, the model's walk and
the limit, RBP the `Mem` and R14 the `Run`. -/
structure PassCore (s : LS) (m : MachineData) : Prop where
  on : On c s L m
  acc : Acc c a s [] m
  rel : Rel c a s
  lim : LimitOk L s.r.steps
  pcLt : s.r.pc < 2 ^ 32
  fpLt : s.r.fp < ProverAsm.Model.Execute.maxCells
  wf : PlanWF c.plan
  ins : InsMatch c.plan c.prog
  cnt : CountsOk s.mem s.r
  rows : s.mem.cnt = esCnt s.es ∧ s.r.bytecodeCount = esBc s.es
  streams : StreamsOk c.plan c.stop s.r
  sizes : ProverAsm.Model.Segments.SizesBy (s.mem, s.r, s.ks)
  rbp : reg m .rbp = c.ma
  r14 : reg m .r14 = c.ra

/-- **What every stage of the head's tests keeps**: `PassCore`, no pc's words in place. -/
structure HeadCore (s : LS) (m : MachineData) : Prop extends PassCore c a L s m where
  pcNone : c.pc = none

end

section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- The plan's facts the head reads: its op count, below `2^32`, not zero. -/
theorem PassCore.size {s : LS} {m : MachineData} (H : PassCore c a L s m) :
    0 < c.plan.prog.size ∧ c.plan.prog.size < 2 ^ 32 := by
  have hPA := c.K.shared_plan _ _ _ _ _ H.on.held.shared
  exact ⟨hPA.nonempty, hPA.fits⟩

/-- The step count is a `u64`: at most the limit `L`, a word of the frame (`2128`). -/
theorem PassCore.stepsLt {s : LS} {m : MachineData} (H : PassCore c a L s m) : s.r.steps < 2 ^ 64 := by
  have hL := lt_of_wordAt (H.on.slots.1 (2128, 8, L) (by simp [slotWords]))
  have := H.lim.2.1
  simp only at hL
  omega

/-- **A head's leaf**: the core kept, with RBP and R14 as the leaf says. -/
theorem HeadCore.leaf {s : LS} {m m' : MachineData} (H : HeadCore c a L s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hrbp : S.reg .rbp = some (.ptr 2 0)) (hr14 : S.reg .r14 = some (.ptr 3 0))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hok : headFree ro lim = true) :
    HeadCore c a L s m' := by
  obtain ⟨hon', hstep⟩ := H.on.headLeaf H.pcNone hwf hm hrsp hw hok
  refine ⟨⟨hon', H.acc.step H.on hstep, H.rel, H.lim, H.pcLt, H.fpLt, H.wf, H.ins, H.cnt, H.rows, H.streams, H.sizes,
    ?_, ?_⟩, H.pcNone⟩
  · rw [show reg m' .rbp = _ from hm.regs _ _ hrbp]
    have h := eval_ptr (env := c.env m ex ro ret) (c.env_base_fixed m ex ro ret (j := 2) rfl) 0
    simp only [Nat.cast_zero] at h
    rw [h]; simp
  · rw [show reg m' .r14 = _ from hm.regs _ _ hr14]
    have h := eval_ptr (env := c.env m ex ro ret) (c.env_base_fixed m ex ro ret (j := 3) rfl) 0
    simp only [Nat.cast_zero] at h
    rw [h]; simp

/-- **A pass's leaf**: the core kept, with RBP and R14 as the leaf says. -/
theorem PassCore.leaf {s : LS} {m m' : MachineData} (H : PassCore c a L s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hrbp : S.reg .rbp = some (.ptr 2 0)) (hr14 : S.reg .r14 = some (.ptr 3 0))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hok : slotFree ro lim = true) :
    PassCore c a L s m' := by
  obtain ⟨hon', hstep⟩ := H.on.passLeaf hwf hm hrsp hw hok
  refine ⟨hon', H.acc.step H.on hstep, H.rel, H.lim, H.pcLt, H.fpLt, H.wf, H.ins, H.cnt, H.rows, H.streams, H.sizes,
    ?_, ?_⟩
  · rw [show reg m' .rbp = _ from hm.regs _ _ hrbp]
    have h := eval_ptr (env := c.env m ex ro ret) (c.env_base_fixed m ex ro ret (j := 2) rfl) 0
    simp only [Nat.cast_zero] at h
    rw [h]; simp
  · rw [show reg m' .r14 = _ from hm.regs _ _ hr14]
    have h := eval_ptr (env := c.env m ex ro ret) (c.env_base_fixed m ex ro ret (j := 3) rfl) 0
    simp only [Nat.cast_zero] at h
    rw [h]; simp

/-- **The core with the pc's words `o`.** -/
theorem PassCore.withCtxPc {s : LS} {m : MachineData} (H : PassCore c a L s m) {o : Option Nat}
    (ho : ∀ q, o = some q → WordAt m.dmem (c.slot 20) 4 q ∧ WordAt m.dmem (c.slot 80) 4 q ∧
      WordAt m.dmem (c.ma + 764#64) 4 q) : PassCore (c.withPc o) a L s m :=
  ⟨H.on.withCtxPc ho, ⟨H.acc.start, H.acc.frame, H.acc.table, H.acc.live, H.acc.src, H.acc.errNew,
    H.acc.links, H.acc.prog⟩, H.rel, H.lim, H.pcLt, H.fpLt, H.wf, H.ins, H.cnt, H.rows, H.streams, H.sizes,
    H.rbp, H.r14⟩

end


/-! ## Stage A: the halt test -/

section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- The walk's environment at the head with no extra region, returning to `i`. -/
abbrev hdEnv (c' : Ctx) (m : MachineData) (k' i : Nat) : Env :=
  c'.env m [] [] (Host.addrOf (k' + i)).toBitVec

/-- **RBP and R14 as `hdR` says**, for any extra regions. -/
theorem hdR_regs {s : LS} {m : MachineData} (H : PassCore c a L s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} :
    ∀ p ∈ hdR, m.regs.get64 p.1 = p.2.eval (c.env m ex ro ret) := by
  intro p hp
  simp only [hdR, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · show reg m .rbp = _
    have h := eval_ptr (env := c.env m ex ro ret) (c.env_base_fixed m ex ro ret (j := 2) rfl) 0
    simp only [Nat.cast_zero] at h
    rw [h, H.rbp]; simp
  · show reg m .r14 = _
    have h := eval_ptr (env := c.env m ex ro ret) (c.env_base_fixed m ex ro ret (j := 3) rfl) 0
    simp only [Nat.cast_zero] at h
    rw [h, H.r14]; simp

/-- **The halt test** (`.LBB484_1`): the halt's write-back, `ExecError::new` of `HaltOutsideMain`,
or on to `.LBB484_5` with the pc below the op count, the head's test passed. -/
theorem head_A (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 126)) (hI : LoopInv c a L s st.data) (hnone : c.pc = none)
    (k138 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 138) → HeadCore c a L s st'.data →
      reg st'.data .rdi = BitVec.ofNat 64 s.r.pc → reg st'.data .rcx = BitVec.ofNat 64 s.r.steps →
      reg st'.data .rax = BitVec.ofNat 64 c.ph.nLists →
      WordAt st'.data.dmem (c.slot 20) 4 s.r.pc → s.r.pc < c.plan.prog.size →
      walkHead c.plan s.r = .ok false →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st')
    (kErr : ∀ st' : MachineState, Match (hdEnv c st.data k 8018) wA.S1 st'.data →
      st'.pc = Kraken.Labels.label! SegWalk.execErrorNewLabel →
      retOf st'.data = Host.addrOf (k + 8018) → c.plan.prog.size - 1 < s.r.pc →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st') :
    Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st := by
  obtain ⟨hon, ⟨hrdi, hrdx, hrcx, hrax, hrbp, hr14⟩, acc, rel, lim, pcLt, fpLt, wf, ins, cnt, rows,
    strs, sizes⟩ := hI
  have H : HeadCore c a L s st.data := ⟨⟨hon, acc, rel, lim, pcLt, fpLt, wf, ins, cnt, rows, strs, sizes,
    hrbp, hr14⟩, hnone⟩
  obtain ⟨hsz0, hsz⟩ := H.size
  set env := hdEnv c st.data k 8018 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env (handlerS [] [] hdR []) st.data :=
    hon.handler_match (by simp) (by simp) (hdR_regs H.toPassCore) (by simp) (by simp)
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes) :=
    c.env_base_fixed st.data [] [] _ c.fixedRegs_frame
  -- The registers and the frame's `fp` as the walk reads them.
  have e1 : (Sym.reg .rdi).eval env = BitVec.ofNat 64 s.r.pc := hrdi
  have e2 : (Sym.reg .rdx).eval env = BitVec.ofNat 64 (c.plan.prog.size - 1) := hrdx
  have e3 : (Sym.un .trunc .W32 (.reg .rdi)).eval env = BitVec.ofNat 64 s.r.pc := by
    show UnOp.apply .trunc .W32 ((Sym.reg .rdi).eval env) = _
    rw [e1, trunc32_ofNat pcLt]
  have e4 : (Sym.load 0 100 4).eval env = BitVec.ofNat 64 s.r.fp := load_slot' hon.held.fp
  have cU := ult32 pcLt (show c.plan.prog.size - 1 < 2 ^ 32 by omega)
  have cE := eq32 pcLt (show c.plan.prog.size - 1 < 2 ^ 32 by omega)
  have cZ := eq32 (u32_of_cell fpLt) (show 0 < 2 ^ 32 by decide)
  obtain ⟨m0, r0rdi, r0rcx, r0rax, r0sp, r0bp, r014, w0, f0⟩ := wA_S0
  obtain ⟨m2, r2rdi, r2rcx, r2rax, r2sp, r2bp, r214, w2, f2⟩ := wA_S2
  obtain ⟨m3, r3rax, r3rbx, r3rcx, r3rdx, r3sp, r3bp, r314, w3, f3⟩ := wA_S3
  -- A leaf at `.LBB484_5`.
  have go138 : ∀ {S : SState} (st' : MachineState), Match env S st'.data →
      st'.pc = Host.addrOf (k + 138) → S.mem = [⟨0, 28, 4, .un .trunc .W32 (.reg .rdi)⟩] →
      (S.reg .rdi = some (.reg .rdi) ∨ S.reg .rdi = some (.un .trunc .W32 (.reg .rdi))) →
      S.reg .rcx = some (.reg .rcx) → S.reg .rax = some (.reg .rax) →
      S.reg .rsp = some (.ptr 0 8) → S.reg .rbp = some (.ptr 2 0) → S.reg .r14 = some (.ptr 3 0) →
      writesWithin S [(0, 28, 32)] = true → s.r.pc < c.plan.prog.size →
      walkHead c.plan s.r = .ok false →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st' := by
    intro S st' hm' hpc' hmem hdi hcx hax hsp hbp h14 hw hlt hhd
    refine k138 st' hpc' (H.leaf hwf hm' hsp hbp h14 hw (by decide)) ?_
      (by rw [show reg st'.data .rcx = _ from hm'.regs _ _ hcx]; exact hrcx)
      (by rw [show reg st'.data .rax = _ from hm'.regs _ _ hax]; exact hrax) ?_ hlt hhd
    · rcases hdi with hdi | hdi
      · rw [show reg st'.data .rdi = _ from hm'.regs _ _ hdi]; exact e1
      · rw [show reg st'.data .rdi = _ from hm'.regs _ _ hdi]; exact e3
    · have := slot_write (c := c) hm' hr0 (o := 20) (n := 4) (v := .un .trunc .W32 (.reg .rdi))
        (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide)
        (by rw [e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      rwa [e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have hhd : ∀ (h1 : ¬ (s.r.pc = c.plan.prog.size - 1 ∧ s.r.fp = 0))
      (h2 : ¬ c.plan.prog.size - 1 < s.r.pc), walkHead c.plan s.r = .ok false := by
    intro h1 h2
    unfold walkHead
    dsimp only
    simp only [h1, h2, ↓reduceIte]
    rfl
  refine walk_then hpl wA hwf ⟨trivial, rfl, trivial, trivial, rfl, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, e1, e2, e3, e4, lit_eval, cU, cE, cZ, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.not_eq_false',
      Bool.and_eq_false_iff, and_true] at hc
  · exact go138 st' hm' hpc' m0 (.inl r0rdi) r0rcx r0rax r0sp r0bp r014 w0 (by omega)
      (hhd (by omega) (by omega))
  · exact kErr st' hm' hpc'.1 hpc'.2 (by omega)
  · exact go138 st' hm' hpc' m2 (.inr r2rdi) r2rcx r2rax r2sp r2bp r214 w2 (by omega)
      (hhd (by omega) (by omega))
  · -- the halt: the write-back
    have hpe : s.r.pc = c.plan.prog.size - 1 := by omega
    have hf0 : s.r.fp = 0 := by omega
    have hh : walkHead c.plan s.r = .ok true := by
      unfold walkHead
      dsimp only
      simp only [hpe, hf0, and_self, ↓reduceIte]
      rfl
    obtain ⟨hw, he⟩ := walk_halt (prog := c.prog) (stop := c.stop) (ks := s.ks) (m := s.mem) hh
    have H' := H.leaf hwf hm' r3sp r3bp r314 w3 f3
    have rg : ∀ {r : Reg64} {v : Sym}, wA.S3.reg r = some v → reg st'.data r = v.eval env :=
      fun h ↦ hm'.regs _ _ h
    refine .done _ (.inl ⟨s, false, H'.on, H'.acc, rel, cnt, rows, hw, he, pcLt, u32_of_cell fpLt,
      H.stepsLt,
      by rw [rg r3rcx]; exact hrcx,
      .inl ⟨hpc', by rw [rg r3rdx, e2, hpe], ?_, H'.r14, ?_⟩⟩)
    · rw [rg r3rax, hf0]; rfl
    · rw [rg r3rbx]; rfl
  · exact kErr st' hm' hpc'.1 hpc'.2 (by omega)
  · exact go138 st' hm' hpc' m2 (.inr r2rdi) r2rcx r2rax r2sp r2bp r214 w2 (by omega)
      (hhd (by omega) (by omega))

end


/-! ## Common facts -/

section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- An extra region's base. -/
theorem ex_base (m : MachineData) {ex : List Region} {ro : List Nat} {ret : BitVec 64} {j : Nat}
    {r : Region} (h : ex[j]? = some r) : (c.env m ex ro ret).base (5 + j) = r.1 := by
  refine Env.base_eq (n := r.2) ?_
  change (c.fixedRegs ++ ex)[5 + j]? = some (r.1, r.2)
  rw [List.getElem?_append_right (by simp [Ctx.fixedRegs]),
    show 5 + j - c.fixedRegs.length = j by simp [Ctx.fixedRegs], h]

/-- **Bytes the plan reads are apart from the fixed regions.** -/
theorem On.reads_apart {s : LS} {m : MachineData} (h : On c s L m) {b : BitVec 64} {n : Nat}
    (hnw : NoWrap b n) (hn : 0 < n) (hr : ∀ j < n, c.K.reads (b + BitVec.ofNat 64 j)) :
    ∀ r ∈ c.fixedRegs, Apart b n r.1 r.2 :=
  fun r hrm ↦ apart_of_forall hnw (h.fixed_noWrap hrm) hn (c.fixedRegs_pos r hrm)
    fun j hj hin ↦ h.held.reads _ ⟨r, List.mem_append_left _ hrm, hin⟩ (hr j hj)

/-- A frame slot's word, `slotWords`'. -/
theorem On.slotWord {s : LS} {m : MachineData} (h : On c s L m) {o n v : Nat}
    (hw : (o, n, v) ∈ slotWords c s L) : WordAt m.dmem (c.slot o) n v :=
  h.slots.1 _ hw

omit [Host] in
theorem and_self64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

omit [Host] in
theorem sub64_one {x : Nat} (hx : 1 ≤ x) (hx' : x < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x - 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]

omit [Host] in
theorem shl5 (x : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * x) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mul_comm, show 2 ^ 5 = 32 from rfl, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

omit [Host] in
theorem sub64 {x y : Nat} (hy : y ≤ x) (hx : x < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x - y) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨z, rfl⟩ : ∃ z, x = z + y := ⟨x - y, by omega⟩
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]

omit [Host] in
/-- A byte merged into a register's low byte. -/
theorem setWidth8_merge (v : BitVec 64) (y : BitVec 64) :
    BitVec.setWidth 8 (BinOp.apply .merge .W8 v y) = y.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BinOp.apply, BitVec.replaceLow, low, Width.bits, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y.setWidth 8) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [show i < 64 by omega]
  rw [h]
  simp only [BitVec.getElem_setWidth]
  exact BitVec.getLsbD_eq_getElem (by omega)

omit [Host] in
/-- **The slot `128` 16-aligned**: the frame's offset `136` of an RSP `R` 16-aligned. -/
theorem al128_ok {R : BitVec 64} (h : R.toNat % 16 = 0) :
    ((R - 8#64 + BitVec.ofInt 64 136) &&& BitVec.ofNat 64 15).toNat < 1 := by
  have e : R - 8#64 + BitVec.ofInt 64 136 = R + 128#64 := by
    rw [show BitVec.ofInt 64 136 = 8#64 + 128#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [e, BitVec.toNat_and, BitVec.toNat_add, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 2 ^ 64), Nat.add_mod,
    show R.toNat % 2 ^ 4 = 0 from h]
  decide

/-- **The ranges a leaf wrote miss a slot**: each of `lim` in region `0` off the slot `o`'s `n`
bytes (at `o + 8`), or in region `2` (the `Mem`). -/
def limMiss (lim : List (Nat × Nat × Nat)) (o n : Nat) : Bool :=
  lim.all fun q ↦ (q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1))) ||
    (q.1 == 2 && decide (q.2.2 ≤ memBytes))

omit [Host] in
theorem limMiss_spec {lim : List (Nat × Nat × Nat)} {o n : Nat} (h : limMiss lim o n = true) :
    ∀ q ∈ lim, (q.1 = 0 ∧ (q.2.2 ≤ o + 8 ∨ o + 8 + n ≤ q.2.1)) ∨ (q.1 = 2 ∧ q.2.2 ≤ memBytes) := by
  intro q hq
  have := List.all_eq_true.mp h q hq
  simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using this

/-- **A slot a leaf did not write**: its word stays. -/
theorem On.slot_keep {s : LS} {m m' : MachineData} (h : On c s L m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) {o n v : Nat} (hmiss : limMiss lim o n = true)
    (ho : o + 8 + n ≤ frameBytes) (hn : 0 < n) (hv : WordAt m.dmem (c.slot o) n v) :
    WordAt m'.dmem (c.slot o) n v :=
  wordAt_keep hv (slot_kept (hm.sameOutside_within hwf hw) rfl rfl h.frame_noWrap
    (h.fixed_apart (i := 0) (j := 2) (by decide) rfl rfl) ho hn (limMiss_spec hmiss))

/-- **A slot's word a leaf wrote**, the written value's as a number. -/
theorem slot_write' {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes)) {o n : Nat} {v : Sym} {x : Nat}
    (hfw : ∀ j < n, findWrite 0 (o + 8 + j) S.mem = some (v, j)) (ho : o + 8 + n ≤ frameBytes)
    (he : v.eval env = BitVec.ofNat 64 x) (hx : x < 256 ^ n) (hn : n ≤ 8) :
    WordAt m.dmem (c.slot o) n x := by
  have h64 : x < 2 ^ 64 :=
    lt_of_lt_of_le hx (le_trans (Nat.pow_le_pow_right (by decide) hn) (by decide))
  have h := slot_write (c := c) hm hr0 hfw ho (by rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; exact hx)
  rwa [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64] at h

/-- **A region's word a leaf wrote**, the written value's as a number. -/
theorem region_write {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hr : env.regions[r]? = some (b, sz)) {o n : Nat} {v : Sym} {x : Nat}
    (hfw : ∀ j < n, findWrite r (o + j) S.mem = some (v, j)) (ho : o + n ≤ sz)
    (he : v.eval env = BitVec.ofNat 64 x) (hx : x < 256 ^ n) (hn : n ≤ 8) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n x := by
  have h64 : x < 2 ^ 64 :=
    lt_of_lt_of_le hx (le_trans (Nat.pow_le_pow_right (by decide) hn) (by decide))
  have hb := hm.bytesAt_write hr (o := o) (n := n) ho hfw
  refine ProverAsm.Runtime.wordAt_of_digits hx fun i hi ↦ ?_
  have := hb i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [this, he, Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.pow_mul]

/-- The taken stream `i`'s 40 bytes. -/
abbrev streamReg (s : LS) (i : Nat) : Region := (s.hs.ptr + BitVec.ofNat 64 (40 * i), 40)

/-- **A taken stream's bytes**: mapped, not wrapping, apart from the fixed regions (a block of the
loop's). -/
theorem On.stream_region {s : LS} {m : MachineData} (h : On c s L m) {i : Nat}
    (hi : i < s.r.streams.size) :
    Mapped m.dmem (streamReg s i).1 40 ∧ NoWrap (streamReg s i).1 40 ∧
      ∀ r ∈ c.fixedRegs, Apart (streamReg s i).1 40 r.1 r.2 := by
  have hcap := h.held.taken.1
  have hc0 : s.hs.cap ≠ 0 := by
    intro h0
    have : s.hs.cap.toNat = 0 := by rw [h0]; rfl
    omega
  have hb : (s.hs.ptr, 40 * s.hs.cap.toNat) ∈ s.blocks :=
    (LS.mem_blocks (s := s)).2.1 (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])
  obtain ⟨-, hmap, hnw0⟩ := h.held.live _ hb
  have hnw : s.hs.ptr.toNat + 40 * s.hs.cap.toNat ≤ 2 ^ 64 := hnw0
  have ht : (s.hs.ptr + BitVec.ofNat 64 (40 * i)).toNat = s.hs.ptr.toNat + 40 * i :=
    KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨fun j hj ↦ ?_, by unfold NoWrap; rw [ht]; omega, fun r hr ↦ ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hmap _ (by omega)
  · have hap : Apart r.1 r.2 s.hs.ptr (40 * s.hs.cap.toNat) :=
      (List.pairwise_append.mp (show (c.fixedRegs ++ s.blocks).Pairwise _ from h.held.disj.2)).2.2 r hr _ hb
    unfold Apart at hap ⊢
    rw [ht]
    omega

omit [Host] in
/-- The stop's tag word names the stop. -/
theorem stopTag_cases (stop : ProverAsm.Model.Execute.Stop) :
    (stopTag stop = 0 ∧ stop = .never) ∨ (stopTag stop = 1 ∧ stop = .first) ∨
      (stopTag stop = 2 ∧ ∃ p q n, stop = .at p q n) := by
  cases stop <;> simp [stopTag]

/-- **At `.LBB484_16`** (182): the head's tests on the stop passed; the pc at `20` and `432`. -/
structure At182 (c : Ctx) (a : Start) (L : Nat) (s : LS) (m : MachineData) : Prop where
  core : HeadCore c a L s m
  rcx : reg m .rcx = BitVec.ofNat 64 s.r.steps
  w20 : WordAt m.dmem (c.slot 20) 4 s.r.pc
  w432 : WordAt m.dmem (c.slot 432) 8 s.r.pc
  pcLt : s.r.pc < c.plan.prog.size
  head : walkHead c.plan s.r = .ok false
  notReached : c.plan.reached c.stop s.r = false

/-- **Past the `at` test** (`.LBB484_13` at 170, or the mark's test at 157): the pc has a list. -/
structure AtList (c : Ctx) (a : Start) (L : Nat) (s : LS) (m : MachineData) : Prop where
  core : HeadCore c a L s m
  rcx : reg m .rcx = BitVec.ofNat 64 s.r.steps
  w20 : WordAt m.dmem (c.slot 20) 4 s.r.pc
  w432 : WordAt m.dmem (c.slot 432) 8 s.r.pc
  pcLt : s.r.pc < c.plan.prog.size
  head : walkHead c.plan s.r = .ok false
  some : ∃ l, c.plan.lists s.r.pc = some l

/-! ## Stage B: `at[pc]` -/

/-- The `at` entry's region. -/
abbrev atReg (c : Ctx) (pc : Nat) : Region := (c.ph.atp + BitVec.ofNat 64 (4 * pc), 4)

/-- **`at[pc]` and the stop's tag** (`.LBB484_5`): no list (182), the stop `At` (170), `First` up to
the list's mark (157), or `panic_bounds_check`. -/
theorem head_B (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 138)) (H : HeadCore c a L s st.data)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 s.r.pc)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 s.r.steps)
    (hrax : reg st.data .rax = BitVec.ofNat 64 c.ph.nLists)
    (w20 : WordAt st.data.dmem (c.slot 20) 4 s.r.pc) (hlt : s.r.pc < c.plan.prog.size)
    (hhd : walkHead c.plan s.r = .ok false)
    (k182 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 182) → At182 c a L s st'.data →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st')
    (k170 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 170) → AtList c a L s st'.data →
      (∃ p q n, c.stop = .at p q n) →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st')
    (k157 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 157) → AtList c a L s st'.data →
      c.stop = .first → reg st'.data .rdi = BitVec.ofNat 64 s.r.pc →
      reg st'.data .rax = c.ph.lists → reg st'.data .r12 = BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1)) →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st') :
    Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st := by
  have hon := H.on
  have hPA := c.K.shared_plan _ _ _ _ _ hon.held.shared
  obtain ⟨hatW, hatM⟩ := hPA.atEntry s.r.pc hlt
  obtain ⟨hnwA, hrdA⟩ := c.K.shared_at _ _ _ _ _ hon.held.shared s.r.pc hlt
  have hatv : c.ph.atv s.r.pc < 2 ^ 32 := by have := lt_of_wordAt hatW; simpa using this
  have hnL : c.ph.nLists < 2 ^ 64 := by
    have := lt_of_wordAt (hon.slotWord (o := 992) (n := 8) (v := c.ph.nLists) (by simp [slotWords])); simpa using this
  have htag := hon.slots.2.1.1
  have htagL : stopTag c.stop < 3 := by cases c.stop <;> simp [stopTag]
  have hpcL : s.r.pc < 2 ^ 32 := H.pcLt
  have hsz := H.size
  set env := c.env st.data [atReg c s.r.pc] [5] (Host.addrOf (k + 8339)).toBitVec with henv
  have hwf : env.WFRo := by
    refine hon.env_wf (fun e he ↦ ?_) (fun e he ↦ ?_) (fun j j' e e' hne _ hj hj' ↦ ?_)
    · simp only [List.mem_singleton] at he; subst he; exact ⟨hatW.1, hnwA⟩
    · simp only [List.mem_singleton] at he; subst he; exact hon.reads_apart hnwA (Nat.succ_pos 3) hrdA
    · have h1 := (List.getElem?_eq_some_iff.mp hj).1
      have h2 := (List.getElem?_eq_some_iff.mp hj').1
      simp at h1 h2; omega
  have hb5 : env.base 5 = c.ph.atp + BitVec.ofNat 64 (4 * s.r.pc) :=
    ex_base (c := c) (ex := [atReg c s.r.pc]) (ro := [5]) (j := 0) st.data rfl
  have e1 : (Sym.reg .rdi).eval env = BitVec.ofNat 64 s.r.pc := hrdi
  have e3 : (Sym.un .trunc .W32 (.reg .rdi)).eval env = BitVec.ofNat 64 s.r.pc := by
    show UnOp.apply .trunc .W32 ((Sym.reg .rdi).eval env) = _
    rw [e1, trunc32_ofNat hpcL]
  have eAtp : (Sym.load 0 1832 8).eval env = c.ph.atp := by
    show env.load 0 (1824 + 8) 8 = _
    rw [load_slot' (hon.slotWord (o := 1824) (n := 8) (v := c.ph.atp.toNat) (by simp [slotWords])), BitVec.ofNat_toNat]; rfl
  have eSz : (Sym.load 0 1824 8).eval env = BitVec.ofNat 64 c.plan.prog.size :=
    load_slot' (hon.slotWord (o := 1816) (n := 8) (v := c.plan.prog.size) (by simp [slotWords]))
  have eAt : (Sym.load 5 0 4).eval env = BitVec.ofNat 64 (c.ph.atv s.r.pc) :=
    load_of_wordAt hb5 (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hatW)
  have eTag : (Sym.load 0 1488 4).eval env = BitVec.ofNat 64 (stopTag c.stop) := load_slot' htag
  have eRax : (Sym.reg .rax).eval env = BitVec.ofNat 64 c.ph.nLists := hrax
  have eAnd : (Sym.bin .and .W64 (.load 5 0 4) (.load 5 0 4)).eval env =
      BitVec.ofNat 64 (c.ph.atv s.r.pc) := by
    show BinOp.apply .and .W64 ((Sym.load 5 0 4).eval env) ((Sym.load 5 0 4).eval env) = _
    rw [eAt, and_self64]
  have eSub : 1 ≤ c.ph.atv s.r.pc → (Sym.bin .sub .W64 (.load 5 0 4) (.lit 1)).eval env =
      BitVec.ofNat 64 (c.ph.atv s.r.pc - 1) := fun h1 ↦ by
    show BinOp.apply .sub .W64 ((Sym.load 5 0 4).eval env) (BitVec.ofNat 64 1) = _
    rw [eAt, sub64_one h1 (by omega)]
  have hm : Match env (handlerS [4] [5] hdR [] [(atA, 5, 0)]) st.data := by
    refine hon.handler_match (by simp) (by simp) (hdR_regs H.toPassCore) (by simp) fun q hq ↦ ?_
    simp only [List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 ((Sym.load 0 1832 8).eval env)
      (BinOp.apply .mul .W64 ((Sym.un .trunc .W32 (.reg .rdi)).eval env) (BitVec.ofNat 64 4)) = _
    rw [eAtp, e3, hb5]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
    rw [mul4]
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes) :=
    c.env_base_fixed st.data _ _ _ c.fixedRegs_frame
  have cS := ult64 (show c.plan.prog.size < 2 ^ 64 by omega) (show s.r.pc < 2 ^ 64 by omega)
  have cS' := eq64 (show c.plan.prog.size < 2 ^ 64 by omega) (show s.r.pc < 2 ^ 64 by omega)
  have cA := eq64 (show c.ph.atv s.r.pc < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)
  have cT1 := eq32 (show stopTag c.stop < 2 ^ 32 by omega) (show 1 < 2 ^ 32 by decide)
  have cT2 := eq32 (show stopTag c.stop < 2 ^ 32 by omega) (show 2 < 2 ^ 32 by decide)
  -- the list, when `at[pc]` is not zero
  have hsome : c.ph.atv s.r.pc ≠ 0 → ∃ l, c.plan.lists s.r.pc = some l := by
    intro h0
    cases hl : c.plan.lists s.r.pc with
    | none => rw [hl] at hatM; exact absurd hatM h0
    | some l => exact ⟨l, rfl⟩
  have hnone : c.ph.atv s.r.pc = 0 → c.plan.lists s.r.pc = none := by
    intro h0
    cases hl : c.plan.lists s.r.pc with
    | none => rfl
    | some l => rw [hl] at hatM; omega
  have hle : c.ph.atv s.r.pc ≠ 0 → c.ph.atv s.r.pc ≤ c.ph.nLists := by
    intro h0
    obtain ⟨l, hl⟩ := hsome h0
    rw [hl] at hatM
    exact hatM.2.1
  -- the pc written to `432`
  have w432 : ∀ {S : SState} {m' : MachineData}, Match env S m' →
      S.mem = [⟨0, 440, 8, .un .trunc .W32 (.reg .rdi)⟩] →
      WordAt m'.dmem (c.slot 432) 8 s.r.pc := by
    intro S m' hm' hmem
    have := slot_write (c := c) hm' hr0 (o := 432) (n := 8) (v := .un .trunc .W32 (.reg .rdi))
      (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide)
      (by rw [e3, BitVec.toNat_ofNat]; omega)
    rwa [e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have w20' : ∀ {S : SState} {m' : MachineData}, Match env S m' → writesWithin S [(0, 440, 448)] = true →
      WordAt m'.dmem (c.slot 20) 4 s.r.pc := by
    intro S m' hm' hw
    refine wordAt_keep w20 (slot_kept (hm'.sameOutside_within hwf hw) hr0
      (c.env_base_fixed st.data _ _ _ rfl) hon.frame_noWrap
      (hon.fixed_apart (i := 0) (j := 2) (by decide) rfl rfl) (by decide) (by decide) ?_)
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact .inl ⟨rfl, .inr (by decide)⟩
  obtain ⟨m1, c1, r1sp, r1bp, r114, ww1, f1⟩ := wB_S1
  obtain ⟨m2, c2, r2sp, r2bp, r214, ww2, f2⟩ := wB_S2
  obtain ⟨m3, c3, r3sp, r3bp, r314, ww3, f3⟩ := wB_S3
  obtain ⟨m5, c5, d5, a5, t5, r5sp, r5bp, r514, ww5, f5⟩ := wB_S5
  have rg : ∀ {S : SState} {m' : MachineData}, Match env S m' → ∀ {r : Reg64} {v : Sym},
      S.reg r = some v → reg m' r = v.eval env := fun hm' _ _ h ↦ hm'.regs _ _ h
  refine walk_then hpl wB hwf ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, e3, eSz, eAnd, eTag, eRax, lit_eval, cS, cS',
      cA, cT1, cT2, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, Bool.not_eq_false', Bool.or_eq_false_iff, and_true] at hc
  · -- `panic_bounds_check`: dead, the pc is below the program's length
    exfalso; omega
  · -- no list
    have H' := H.leaf hwf hm' r1sp r1bp r114 ww1 f1
    refine k182 st' hpc' ⟨H', by rw [rg hm' c1]; exact hrcx, w20' hm' ww1, w432 hm' m1, hlt, hhd, ?_⟩
    unfold ProverAsm.Model.Execute.Plan.reached
    rw [hnone (by omega)]
  · -- the stop `At`
    have H' := H.leaf hwf hm' r2sp r2bp r214 ww2 f2
    refine k170 st' hpc' ⟨H', by rw [rg hm' c2]; exact hrcx, w20' hm' ww2, w432 hm' m2, hlt, hhd,
      hsome (by omega)⟩ ?_
    rcases stopTag_cases c.stop with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h⟩
    · omega
    · omega
    · exact h
  · -- the stop `Never`
    have H' := H.leaf hwf hm' r3sp r3bp r314 ww3 f3
    refine k182 st' hpc' ⟨H', by rw [rg hm' c3]; exact hrcx, w20' hm' ww3, w432 hm' m3, hlt, hhd, ?_⟩
    rcases stopTag_cases c.stop with ⟨-, h⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
    · unfold ProverAsm.Model.Execute.Plan.reached
      rw [h]
      cases c.plan.lists s.r.pc <;> rfl
    · omega
    · omega
  · -- `at[pc] - 1` past the lists: not so
    have h0 : c.ph.atv s.r.pc ≠ 0 := by omega
    have := hle h0
    rw [eSub (by omega), ult64 (by omega) hnL] at hc
    simp at hc
    omega
  · -- the stop `First`
    have h0 : c.ph.atv s.r.pc ≠ 0 := by omega
    have H' := H.leaf hwf hm' r5sp r5bp r514 ww5 f5
    refine k157 st' hpc' ⟨H', by rw [rg hm' c5]; exact hrcx, w20' hm' ww5, w432 hm' m5, hlt, hhd,
      hsome h0⟩ ?_ (by rw [rg hm' d5]; exact e1) ?_ ?_
    · rcases stopTag_cases c.stop with ⟨h0, -⟩ | ⟨-, h⟩ | ⟨h0, -⟩
      · omega
      · exact h
      · omega
    · rw [rg hm' a5]
      show env.load 0 (1808 + 8) 8 = _
      rw [load_slot' (hon.slotWord (o := 1808) (n := 8) (v := c.ph.lists.toNat) (by simp [slotWords])), BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    · rw [rg hm' t5]
      show BinOp.apply .shl .W64 (BinOp.apply .sub .W64 ((Sym.load 5 0 4).eval env) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 5) = _
      rw [eAt, sub64_one (by omega) (by omega), shl5]

end
end

end ProverX64V3Clmul.Execute.WalkMem
