module

public import ProverX64V3Clmul.Execute.WalkMem.HeadWalks
public import ProverX64V3Clmul.Execute.WalkMem.Run

/-!
# `walk::<Mem>`'s loop head (x86-64)

`Pieces.head`, from the head's walks (`HeadWalks.lean`). Every stage keeps the loop's state `s`
(`HeadCore`): the head writes only the iteration's locals and the `Mem`'s pc (`On.headLeaf`).

- `head_A`: the halt test; the halt's write-back (`ExitSt`), `HaltOutsideMain`, or `.LBB484_5`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Run Plan Stop walk walkEmits walkHead maxSteps)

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
first state. -/
def HeadGoal (n : Nat) (st : MachineState) : Prop :=
  ExitSt k c a L st ∨ ErrSt k c a L st ∨ AtStop st ∨
    ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k c a L s0 0 st ∨ DispSt k c a L s0 st)

/-- **What every stage of the head keeps**: the loop's state `s`, its run, the model's walk and
the limit, RBP the `Mem` and R14 the `Run`. -/
structure HeadCore (s : LS) (m : MachineData) : Prop where
  on : On c s L m
  acc : Acc c a s [] m
  rel : Rel c a s
  lim : LimitOk L s.r.steps
  pcLt : s.r.pc < 2 ^ 32
  fpLt : s.r.fp < 2 ^ 32
  wf : PlanWF c.plan
  ins : InsMatch c.plan c.prog
  cnt : CountsOk s.mem s.r
  rbp : reg m .rbp = c.ma
  r14 : reg m .r14 = c.ra

end

section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- The plan's facts the head reads: its op count, below `2^32`, not zero. -/
theorem HeadCore.size {s : LS} {m : MachineData} (H : HeadCore c a L s m) :
    0 < c.plan.prog.size ∧ c.plan.prog.size < 2 ^ 32 := by
  have hPA := c.K.shared_plan _ _ _ _ _ H.on.held.shared
  exact ⟨hPA.nonempty, hPA.fits⟩

/-- **A head's leaf**: the core kept, with RBP and R14 as the leaf says. -/
theorem HeadCore.leaf {s : LS} {m m' : MachineData} (H : HeadCore c a L s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hrbp : S.reg .rbp = some (.ptr 2 0)) (hr14 : S.reg .r14 = some (.ptr 3 0))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hok : headFree ro lim = true) :
    HeadCore c a L s m' := by
  obtain ⟨hon', hstep⟩ := H.on.headLeaf hwf hm hrsp hw hok
  refine ⟨hon', H.acc.step H.on hstep, H.rel, H.lim, H.pcLt, H.fpLt, H.wf, H.ins, H.cnt, ?_, ?_⟩
  · rw [show reg m' .rbp = _ from hm.regs _ _ hrbp]
    have h := eval_ptr (env := c.env m ex ro ret) (c.env_base_fixed m ex ro ret (j := 2) rfl) 0
    simp only [Nat.cast_zero] at h
    rw [h]; simp
  · rw [show reg m' .r14 = _ from hm.regs _ _ hr14]
    have h := eval_ptr (env := c.env m ex ro ret) (c.env_base_fixed m ex ro ret (j := 3) rfl) 0
    simp only [Nat.cast_zero] at h
    rw [h]; simp

end


/-! ## Stage A: the halt test -/

section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- The walk's environment at the head with no extra region, returning to `i`. -/
abbrev hdEnv (c' : Ctx) (m : MachineData) (k' i : Nat) : Env :=
  c'.env m [] [] (Host.addrOf (k' + i)).toBitVec

/-- **RBP and R14 as `hdR` says**, for any extra regions. -/
theorem hdR_regs {s : LS} {m : MachineData} (H : HeadCore c a L s m) {ex : List Region}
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
    (hpc : st.pc = Host.addrOf (k + 126)) (hI : LoopInv c a L s st.data)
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
  obtain ⟨hon, ⟨hrdi, hrdx, hrcx, hrax, hrbp, hr14⟩, acc, rel, lim, pcLt, fpLt, wf, ins, cnt⟩ := hI
  have H : HeadCore c a L s st.data := ⟨hon, acc, rel, lim, pcLt, fpLt, wf, ins, cnt, hrbp, hr14⟩
  obtain ⟨hsz0, hsz⟩ := H.size
  set env := hdEnv c st.data k 8018 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env (handlerS [] [] hdR []) st.data :=
    hon.handler_match (by simp) (by simp) (hdR_regs H) (by simp) (by simp)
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
  have cZ := eq32 fpLt (show 0 < 2 ^ 32 by decide)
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
    refine .done _ (.inl ⟨s, false, H'.on, H'.acc, rel, hw, he, pcLt, fpLt, by rw [rg r3rcx]; exact hrcx,
      .inl ⟨hpc', by rw [rg r3rdx, e2, hpe], ?_, H'.r14, ?_⟩⟩)
    · rw [rg r3rax, hf0]; rfl
    · rw [rg r3rbx]; rfl
  · exact kErr st' hm' hpc'.1 hpc'.2 (by omega)
  · exact go138 st' hm' hpc' m2 (.inr r2rdi) r2rcx r2rax r2sp r2bp r214 w2 (by omega)
      (hhd (by omega) (by omega))

end

end

end ProverX64V3Clmul.Execute.WalkMem
