module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadErr
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadModel
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HeadOn

/-!
# `walk::<Segment>`'s loop head: its stages (x86-64)

The head runs its walks (`HeadWalk.lean`) in stages, each from one of these states to the next:

- `At131 n`: past the halt test (`.LBB520_4`, 131): the loop in `LoopInv` with `n` steps, the
  model's head test `false`, the pc in EBP;
- `HeadMid i n P`: past `hwB`, at directive `i`: the pc in the program, its `at` entry in RAX, the
  pc in slots `12` and `184`, and `P` of the loop's state (the stop's kind at 146 and 163, the stop
  not reached at 175).

This file has the stages' shared lemmas (a leaf that wrote the frame keeps `LoopInv`; the
write-back's state) and the first stage, `head_a` (`hwA`): the halt to the write-back,
`HaltOutsideMain` to the error exit, else on to 131.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (walkHead)
open ProverAsm.Model.Segments (segInterp Walk reached)
open ProverX64V3Clmul.Execute.WalkMem (PlanAt)

@[expose] public section

section
variable [Host] (k : Nat) (c : Ctx) (a : Start)

/-- **Past the halt test** (`.LBB520_4`, 131): the loop in `LoopInv` with `n` steps, EBP the pc,
R10 the segment, the model's head test `false`. -/
def At131 (n : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 131) ∧ ∃ s : LS, LoopInv c a s st.data ∧ s.r.steps = n ∧
    (reg st.data .rbp).toNat % 2 ^ 32 = s.r.pc ∧ reg st.data .r10 = c.sa ∧
    walkHead c.plan s.r = .ok false

/-- **Past `hwB`**, at directive `i`: the loop in `LoopInv` with `n` steps, R10 the segment, the
model's head test `false`, the pc in the program, in slots `12` and `184`, its `at` entry in RAX;
`P` of the loop's state. -/
def HeadMid (i n : Nat) (P : LS → Prop) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + i) ∧ ∃ s : LS, LoopInv c a s st.data ∧ s.r.steps = n ∧
    reg st.data .r10 = c.sa ∧ walkHead c.plan s.r = .ok false ∧ s.r.pc < c.plan.prog.size ∧
    WordAt st.data.dmem (c.slot 12) 4 s.r.pc ∧ WordAt st.data.dmem (c.slot 184) 8 s.r.pc ∧
    reg st.data .rax = BitVec.ofNat 64 (c.ph.atv s.r.pc) ∧ P s

end

end

public section

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {a : Start}

/-! ## The stages' shared lemmas -/

section
variable {s : LS} {m m' : MachineData}

/-- **A leaf that wrote the frame keeps the loop's invariant** (`On.leaf`), memory as it was outside
its writes. -/
theorem LoopInv.leaf (hI : LoopInv c a s m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hr15 : S.reg .r15 = some (.reg .r15))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : frameFree true ro lim = true) :
    LoopInv c a s m' ∧ SameOutside m.dmem m'.dmem (limW (c.env m ex ro ret) lim) := by
  obtain ⟨hon, hstep, hs⟩ := hI.on.leaf hwf hm hrsp hr15 hw hok
  exact ⟨⟨hon, hI.acc.step hI.on hI.model.own hstep (hI.on.leaf_rows hwf hm hw hok) hon rfl, hI.model⟩, hs⟩

/-- **A leaf that wrote nothing keeps the loop's invariant**, memory as it was. -/
theorem LoopInv.quiet (hI : LoopInv c a s m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    (hmem : S.mem = []) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hr15 : S.reg .r15 = some (.reg .r15)) (hro : frameFree true ro [] = true) :
    LoopInv c a s m' ∧ ∀ p, m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨hI', hs⟩ := hI.leaf hwf hm hrsp hr15 (lim := []) (by rw [writesWithin, hmem]; rfl) hro
  exact ⟨hI', fun p ↦ hs p fun ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil⟩

end

/-- **At the write-back**, from the loop's invariant at `s`, the model's walk from `s` returning
`b` there; EAX the pc, ECX `fp`, BL `b`. -/
theorem exitSt_of {s : LS} {st : MachineState} (hI : LoopInv c a s st.data)
    (hpc : st.pc = Host.addrOf (k + 9971)) {b : Bool}
    (hW : Walk (segInterp c.plan) c.stop (xOf a s) (.ok (b, xOf a s)))
    (hax : (reg st.data .rax).toNat % 2 ^ 32 = s.r.pc)
    (hcx : (reg st.data .rcx).toNat % 2 ^ 32 = s.r.fp)
    (hbx : (reg st.data .rbx).toNat % 2 ^ 8 = if b then 1 else 0) : ExitSt k c a st :=
  ⟨hpc, s, b, hI.on, hI.acc, hI.model.rel, hI.model.own, hW, hI.model.pcLt, hI.model.fpLt, hax,
    hcx, hbx⟩

/-- **The model's walk fails at the head test**: `HaltOutsideMain`, the pc past the last slot. -/
theorem LoopInv.fail_head {s : LS} {m : MachineData} (hI : LoopInv c a s m)
    (h : c.plan.prog.size - 1 < s.r.pc) : ∃ e, Walk (segInterp c.plan) c.stop a.x0 (.error e) := by
  obtain ⟨e, he⟩ := walkHead_err (plan := c.plan) (r := s.r) h
  exact ⟨e, hI.model.rel.2 _ (Walk.fault (s := xOf a s) he)⟩

/-! ## Stage A: the halt test (`hwA`) -/

/-- **The head fails** after `n` steps: past the last slot, at the step limit, or the segment given up. -/
@[expose] def HeadFails (c : Ctx) (a : Start) (n : Nat) : Prop :=
  ∃ s : LS, Rel c a s ∧ s.r.steps = n ∧ (c.plan.prog.size - 1 < s.r.pc ∨ ProverAsm.Model.Execute.maxSteps ≤ s.r.steps ∨ s.mem.seg.abandoned = true)

/-- **The head ends the walk** after `n` steps: at the halt, or at the stop. -/
@[expose] def HeadEnds (c : Ctx) (a : Start) (n : Nat) : Prop :=
  ∃ s : LS, Rel c a s ∧ s.r.steps = n ∧ (walkHead c.plan s.r = .ok true ∨ reached (segInterp c.plan) c.stop (xOf a s) = true)

/-- **The halt test** (`hwA`, from `.LBB520_1`, 123): the halt to the write-back, `HaltOutsideMain`
through `ExecError::new` to the error exit, else on to 131. -/
theorem head_a (hR : E.Ok) (hF : E.Full) (hCI : CallIn E c a) (hpl : Placed code k) {n : Nat} (hE : HeadFails c a n → ExecErrorNewE E c.rt c.hS) {s : LS}
    {st : MachineState} (hI : LoopInv c a s st.data) (hn : s.r.steps = n)
    (hrbp : (reg st.data .rbp).toNat % 2 ^ 32 = s.r.pc) (hr10 : reg st.data .r10 = c.sa)
    (hpc : st.pc = Host.addrOf (k + 123)) (hrax : (reg st.data .rax).toNat % 2 ^ 32 = s.r.fp) :
    Eventually E.tr (fun st ↦ (HeadEnds c a n ∧ ExitSt k c a st) ∨ (HeadFails c a n ∧ ErrSt k c a st) ∨ (HeadFails c a n ∧ E.Stp st) ∨
      At131 k c a n st) st := by
  have hon := hI.on
  have hLI := hI.loopIn hCI
  have hfits := hon.held.plan.fits
  have hne := hon.held.plan.nonempty
  set env := c.env st.data [] [] (Host.addrOf (k + 10533)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wf0
  have hL : env.load 0 528 4 = BitVec.ofNat 64 (c.plan.prog.size - 1) :=
    c.load_slot (hon.slot (w := (520, 4, c.plan.prog.size - 1)) (by simp [slotWords]))
  have hLn : (env.load 0 528 4).toNat % 2 ^ 32 = c.plan.prog.size - 1 := by
    rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrbp' : ((Sym.reg .rbp).eval env).toNat % 2 ^ 32 = s.r.pc := hrbp
  have hrax' : ((Sym.reg .rax).eval env).toNat % 2 ^ 32 = s.r.fp := hrax
  -- The conditions.
  have cGt : hcAGt.eval env = decide (c.plan.prog.size - 1 < s.r.pc) := by
    show (!CmpOp.apply .ult .W32 ((Sym.reg .rbp).eval env) (env.load 0 528 4) &&
      !CmpOp.apply .eq .W32 ((Sym.reg .rbp).eval env) (env.load 0 528 4)) = _
    rw [LoopEnv.gt32_apply, hrbp', hLn]
  have cEq : hcAEq.eval env = decide (s.r.pc = c.plan.prog.size - 1) := by
    show CmpOp.apply .eq .W32 ((Sym.reg .rbp).eval env) (env.load 0 528 4) = _
    rw [LoopEnv.eq32_apply, hrbp', hLn]
  have cFp : hcAFp.eval env = !decide (s.r.fp = 0) := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.reg .rax).eval env)
      ((Sym.reg .rax).eval env)) (BitVec.ofNat 64 0)) = _
    rw [LoopEnv.eq32_apply, LoopEnv.and32_self_toNat, Nat.mod_mod, hrax']
    rfl
  -- The error: `HaltOutsideMain` (tag `7`) through `ExecError::new`.
  have herr : ∀ st', c.plan.prog.size - 1 < s.r.pc →
      Match env hwA.S0 st'.data →
      Stop.Ok env k st' (.call execErrorNewLabel 10533) →
      Eventually E.tr (fun st ↦ (HeadEnds c a n ∧ ExitSt k c a st) ∨ (HeadFails c a n ∧ ErrSt k c a st) ∨ (HeadFails c a n ∧ E.Stp st) ∨
        At131 k c a n st) st' := fun st' hgt hm' hpc' ↦
    have hf : HeadFails c a n := ⟨s, hI.model.rel, hn, .inl hgt⟩
    (head_err hR hF hpl (hE hf) hLI hon hI.acc.toAcc hI.model.own (hI.fail_head hgt) hm' hpc' hwA_S0 (by decide)
      (by decide) hwE1_leaves hwE1_S0).monoR fun _ h ↦ h.elim (fun h ↦ .inr (.inl ⟨hf, h⟩))
        fun h ↦ .inr (.inr (.inl ⟨hf, h⟩))
  -- On to 131: the model's head test `false`.
  have hgo : ∀ st', s.r.pc ≤ c.plan.prog.size - 1 →
      ¬ (s.r.pc = c.plan.prog.size - 1 ∧ s.r.fp = 0) → Match env hwA.S1 st'.data →
      st'.pc = Host.addrOf (k + 131) →
      Eventually E.tr (fun st ↦ (HeadEnds c a n ∧ ExitSt k c a st) ∨ (HeadFails c a n ∧ ErrSt k c a st) ∨ (HeadFails c a n ∧ E.Stp st) ∨
        At131 k c a n st) st' := fun st' hle hnh hm' hpc' ↦ by
    obtain ⟨⟨hmem, hrsp, hr15, hr10S, -⟩, hrbpS⟩ := hwA_S1
    obtain ⟨hI', -⟩ := hI.quiet hwf hm' hmem hrsp hr15 rfl
    refine .done _ (.inr (.inr (.inr ⟨hpc', s, hI', hn, ?_, ?_, walkHead_go hle hnh⟩)))
    · rw [show reg st'.data .rbp = _ from hm'.regs _ _ hrbpS]; exact hrbp
    · rw [show reg st'.data .r10 = _ from hm'.regs _ _ hr10S]; exact hr10
  refine (hLI.fixed hR).walk hR hpl hwA_leaves hwf ⟨rfl, trivial, trivial, rfl, trivial, trivial⟩ hpc hon.match0
    ⟨fun st' ⟨hm', ⟨h1, _, _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨h1, h2, _⟩, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', ⟨h1, h2, _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨h1, _, _, _⟩, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', ⟨h1, h2, h3, _⟩, hpc'⟩ ↦ ?_, trivial⟩
  · dsimp only at h1; rw [cGt] at h1
    exact herr st' (of_decide_eq_true h1) hm' hpc'
  · dsimp only at h1; rw [cGt] at h1
    dsimp only at h2; rw [cFp] at h2
    have h1' := of_decide_eq_false h1
    have h2' : ¬ s.r.fp = 0 := by simpa using h2
    exact hgo st' (by omega) (fun h ↦ h2' h.2) hm' hpc'
  · -- The halt: to the write-back, `ending_pc` in EAX, ECX and BL zero.
    dsimp only at h1; rw [cEq] at h1
    dsimp only at h2; rw [cFp] at h2
    have h1' := of_decide_eq_true h1
    have h2' : s.r.fp = 0 := by simpa using h2
    obtain ⟨hmem, hraxS, hrbx, hrcx, hrsp, hr15⟩ := hwA_S2
    obtain ⟨hI', -⟩ := hI.quiet hwf hm' hmem hrsp hr15 rfl
    refine .done _ (.inl ⟨⟨s, hI.model.rel, hn, .inl (walkHead_halt h1' h2')⟩, exitSt_of hI' hpc' (Walk.halt (walkHead_halt h1' h2')) ?_ ?_ ?_⟩)
    · rw [show reg st'.data .rax = _ from hm'.regs _ _ hraxS, h1']; exact hLn
    · rw [show reg st'.data .rcx = _ from hm'.regs _ _ hrcx, h2']; rfl
    · rw [show reg st'.data .rbx = _ from hm'.regs _ _ hrbx]; rfl
  · dsimp only at h1; rw [cGt] at h1
    exact herr st' (of_decide_eq_true h1) hm' hpc'
  · dsimp only at h1; rw [cGt] at h1
    dsimp only at h2; rw [cEq] at h2
    have h1' := of_decide_eq_false h1
    have h2' := of_decide_eq_false h2
    exact hgo st' (by omega) (fun h ↦ h2' h.1) hm' hpc'


/-! ## Stage B: the pc's `at` entry and the stop's kind (`hwB`) -/

section
variable {m m' : MachineData}

/-- **A 4-byte slot a leaf wrote**: its 4 bytes the newest write's, the value `v` below `2 ^ 32`. -/
theorem slot_written4 {env : Env} {S : SState}
    (hr0 : env.regions[0]? = some (c.R - 8#64, frameRegBytes)) (hm : Match env S m')
    {o : Nat} {v : Sym} (hfw : ∀ j < 4, findWrite 0 (o + 8 + j) S.mem = some (v, j))
    (ho : o + 12 ≤ frameRegBytes) (hv : (v.eval env).toNat < 2 ^ 32) :
    WordAt m'.dmem (c.slot o) 4 (v.eval env).toNat := by
  have hb := hm.bytesAt_write hr0 (o := o + 8) (n := 4) (by omega) hfw
  rw [c.slot_eq] at hb
  exact wordAt4_of_bytes hv hb

/-- **The environment with one extra region**, a range of the plan's: well formed. -/
theorem On.env_wfP {s : LS} (h : On c s m) {q : Region} (hq : PlanRange c q) (hq0 : 0 < q.2)
    {ro : List Nat} {ret : BitVec 64} : (c.env m [q] ro ret).WFRo := by
  obtain ⟨hmap, hnw, hap⟩ := h.held.planRange_ex hq hq0
  refine h.env_wf (fun e he ↦ ?_) (fun e he ↦ ?_) fun j j' e e' hne _ hj hj' ↦ ?_
  · rw [List.mem_singleton.1 he]; exact ⟨hmap, hnw⟩
  · rw [List.mem_singleton.1 he]; exact hap
  · have h1 := (List.getElem?_eq_some_iff.mp hj).1
    have h2 := (List.getElem?_eq_some_iff.mp hj').1
    simp only [List.length_cons, List.length_nil] at h1 h2
    omega

end

omit [Host] in
theorem stopTag_two {st : ProverAsm.Model.Segments.Stop} (h : stopTag st = 2) :
    ∃ p q n, st = .at p q n := by
  cases st <;> simp_all [stopTag]

omit [Host] in
theorem stopTag_one {st : ProverAsm.Model.Segments.Stop} (h : stopTag st = 1) : st = .first := by
  cases st <;> simp_all [stopTag]

omit [Host] in
theorem stopTag_never {st : ProverAsm.Model.Segments.Stop} (h1 : stopTag st ≠ 1)
    (h2 : stopTag st ≠ 2) : st = .never := by
  cases st <;> simp_all [stopTag]

omit [Host] in
/-- **The pc's `at` entry**: `0` exactly where the pc has no hint list. -/
theorem atv_eq_zero {d : DataMem} (hP : PlanAt c.LK.HintAt c.LK.OpAt d c.pl c.ph c.plan) {pc : Nat}
    (hpc : pc < c.plan.prog.size) : c.ph.atv pc = 0 ↔ c.plan.lists pc = none := by
  have h := (hP.atEntry pc hpc).2
  cases hl : c.plan.lists pc with
  | none => simp only [hl] at h; simp [h]
  | some l => simp only [hl] at h; simp only [reduceCtorEq, iff_false]; omega

/-- **The `at` entry and the stop's kind** (`hwB`, from 131): the pc to slots `12` and `184`,
`at[pc]` into EAX; no list or `Stop::Never` on to 175 (the stop not reached), `Stop::First` to
146, `Stop::At` to 163; `at` has an entry of each pc, so its bound does not panic. -/
theorem head_b (hR : E.Ok) (hCI : CallIn E c a) (hpl : Placed code k) {n : Nat} {st : MachineState} (h : At131 k c a n st) :
    Eventually E.tr (fun st ↦ False ∨
      HeadMid k c a 175 n (fun s ↦ reached (segInterp c.plan) c.stop (xOf a s) = false) st ∨
      HeadMid k c a 146 n (fun s ↦ c.stop = .first ∧ ∃ l, c.plan.lists s.r.pc = some l) st ∨
      HeadMid k c a 163 n (fun s ↦ (∃ p q r, c.stop = .at p q r) ∧
        ∃ l, c.plan.lists s.r.pc = some l) st) st := by
  obtain ⟨hpc, s, hI, hn, hrbp, hr10, hhead⟩ := h
  have hon := hI.on
  have hP := hon.held.plan
  have hL := hI.loopIn hCI
  have hfits := hP.fits
  have hpc32 := hI.model.pcLt
  have hpcLt : s.r.pc < c.plan.prog.size := by
    have := hhead
    unfold walkHead at this
    dsimp only at this
    split at this
    · cases this
    · split at this
      · cases this
      · have := hP.nonempty; omega
  set pc := s.r.pc with hpcd
  -- The `at` entry, region `5`.
  have hq : PlanRange c (c.ph.atp + BitVec.ofNat 64 (4 * pc), 4) :=
    .inr (.inr (.inl ⟨pc, hpcLt, .inl rfl⟩))
  set env := c.env st.data [(c.ph.atp + BitVec.ofNat 64 (4 * pc), 4)] [5]
    (Host.addrOf (k + 10686)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wfP hq (by simp)
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameRegBytes) := LoopEnv.env_fixed c.loopRegs_frame
  have hb5 : env.base 5 = c.ph.atp + BitVec.ofNat 64 (4 * pc) :=
    c.env_base_ex (m := st.data) (ro := [5]) (ret := (Host.addrOf (k + 10686)).toBitVec) (n := 5)
      (j := 0) (r := (c.ph.atp + BitVec.ofNat 64 (4 * pc), 4)) rfl
  have add0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hatW := (hP.atEntry pc hpcLt).1
  have hatLt : c.ph.atv pc < 2 ^ 32 := by have := LoopEnv.lt_of_wordAt hatW; simpa using this
  have hAtV : env.load 5 0 4 = BitVec.ofNat 64 (c.ph.atv pc) :=
    LoopEnv.load_of_wordAt hb5 (by rw [add0]; exact hatW)
  have hAtp : env.load 0 1496 8 = c.ph.atp := by
    rw [show env.load 0 1496 8 = _ from
      c.load_slot (hon.slot (w := (1488, 8, c.ph.atp.toNat)) (by simp [slotWords])),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrbp' : ((Sym.reg .rbp).eval env).toNat % 2 ^ 32 = pc := hrbp
  have hPcV : (Sym.un .trunc .W32 (.reg .rbp)).eval env = BitVec.ofNat 64 pc := by
    show UnOp.apply .trunc .W32 ((Sym.reg .rbp).eval env) = _
    rw [LoopEnv.trunc32_eval, hrbp']
  have hm : Match env hSB st.data := by
    refine hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) fun q hq ↦ ?_
    rw [List.mem_singleton.1 hq]
    show BinOp.apply .add .W64 (env.load 0 1496 8)
      (BinOp.apply .mul .W64 ((Sym.un .trunc .W32 (.reg .rbp)).eval env) (BitVec.ofNat 64 4)) =
        env.base 5 + BitVec.ofInt 64 0
    rw [hAtp, hPcV, hb5]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [LoopEnv.mul4]
    simp
  -- The conditions.
  have hTag : env.load 0 1400 4 = BitVec.ofNat 64 (stopTag c.stop) :=
    c.load_slot hon.slots.2.1.1
  have hTagLt : stopTag c.stop < 3 := by cases c.stop <;> simp [stopTag]
  have cAt0 : hcBAt0.eval env = decide (c.ph.atv pc = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 5 0 4) (env.load 5 0 4))
      (BitVec.ofNat 64 0) = _
    rw [LoopEnv.and64_self, LoopEnv.eq64_apply, hAtV, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hszW : WordAt st.data.dmem (c.slot 1480) 8 c.plan.prog.size := hon.slot (w := (1480, 8, c.plan.prog.size)) (by simp [slotWords])
  have cSz : hcBSz.eval env = decide (c.plan.prog.size ≤ pc) := by
    show (CmpOp.apply .ult .W64 (env.load 0 1488 8) ((Sym.un .trunc .W32 (.reg .rbp)).eval env) ||
      CmpOp.apply .eq .W64 (env.load 0 1488 8) ((Sym.un .trunc .W32 (.reg .rbp)).eval env)) = _
    rw [LoopEnv.le64_apply, show env.load 0 1488 8 = _ from c.load_slot hszW, hPcV, LoopEnv.toNat_ofNat64 (by omega), LoopEnv.toNat_ofNat64 (by omega)]
  have cT : ∀ t, t < 3 → CmpOp.apply .eq .W32 (env.load 0 1400 4) (BitVec.ofNat 64 t) =
      decide (stopTag c.stop = t) := fun t ht ↦ by
    rw [LoopEnv.eq32_apply, hTag, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show stopTag c.stop < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show stopTag c.stop < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show t < 2 ^ 32 by omega)]
  have cT2 : hcBT2.eval env = decide (stopTag c.stop = 2) := cT 2 (by decide)
  have cT1 : hcBT1.eval env = !decide (stopTag c.stop = 1) := by
    show (!CmpOp.apply .eq .W32 (env.load 0 1400 4) (BitVec.ofNat 64 1)) = _
    rw [cT 1 (by decide)]
  -- A leaf: the loop's invariant, the pc in slots `12` and `184`, `at[pc]` in RAX.
  have hleaf : ∀ {S : SState} {st' : MachineState}, BLeaf S → Match env S st'.data →
      LoopInv c a s st'.data ∧ WordAt st'.data.dmem (c.slot 12) 4 pc ∧
      WordAt st'.data.dmem (c.slot 184) 8 pc ∧
      reg st'.data .rax = BitVec.ofNat 64 (c.ph.atv pc) ∧ reg st'.data .r10 = c.sa := by
    intro S st' hS hm'
    obtain ⟨hmem, hraxS, hrsp, hr15, hr10S, hww⟩ := hS
    obtain ⟨hI', -⟩ := hI.leaf hwf hm' hrsp hr15 hww hB_free
    have hpcN : ((Sym.un .trunc .W32 (.reg .rbp)).eval env).toNat = pc := by
      rw [hPcV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have w12 := slot_written4 (c := c) hr0 hm' (o := 12) (v := .un .trunc .W32 (.reg .rbp))
      (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide) (by rw [hpcN]; exact hpc32)
    have w184 := slot_written (c := c) hr0 hm' (o := 184) (v := .un .trunc .W32 (.reg .rbp))
      (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (by decide)
    rw [hpcN] at w12 w184
    refine ⟨hI', w12, w184, ?_, ?_⟩
    · rw [show reg st'.data .rax = _ from hm'.regs _ _ hraxS]; exact hAtV
    · rw [show reg st'.data .r10 = _ from hm'.regs _ _ hr10S]; exact hr10
  have hsome : c.ph.atv pc ≠ 0 → ∃ l, c.plan.lists pc = some l := fun h0 ↦
    Option.ne_none_iff_exists'.mp fun hn ↦ h0 ((atv_eq_zero hP hpcLt).2 hn)
  refine (hL.fixed hR).walk1 hR (hL.plan hon.held hq) hpl hwB_leaves hwf ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨_, ⟨h1, _⟩, _⟩ ↦ by dsimp only at h1; rw [cSz] at h1; exact absurd (of_decide_eq_true h1) (by omega),
      fun st' ⟨hm', ⟨h1, _, _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨h1, h2, _, _⟩, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', ⟨h1, h2, _, _, _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨h1, h2, h3, _, _⟩, hpc'⟩ ↦ ?_,
      trivial⟩
  · -- No list: the stop not reached.
    dsimp only at h1; rw [cAt0] at h1
    obtain ⟨hI', w12, w184, hrax, hr10'⟩ := hleaf hwB_S1 hm'
    exact .done _ (.inr (.inl ⟨hpc', s, hI', hn, hr10', hhead, hpcLt, w12, w184, hrax,
      reached_none ((atv_eq_zero hP hpcLt).1 (of_decide_eq_true h1))⟩))
  · -- `Stop::At`.
    dsimp only at h1 h2; rw [cT2] at h1; rw [cAt0] at h2
    obtain ⟨hI', w12, w184, hrax, hr10'⟩ := hleaf hwB_S2.1 hm'
    exact .done _ (.inr (.inr (.inr ⟨hpc', s, hI', hn, hr10', hhead, hpcLt, w12, w184, hrax,
      stopTag_two (of_decide_eq_true h1), hsome (of_decide_eq_false h2)⟩)))
  · -- `Stop::Never`: the stop not reached.
    dsimp only at h1 h2; rw [cT1] at h1; rw [cT2] at h2
    obtain ⟨hI', w12, w184, hrax, hr10'⟩ := hleaf hwB_S3 hm'
    have h1' : stopTag c.stop ≠ 1 := by simpa using h1
    exact .done _ (.inr (.inl ⟨hpc', s, hI', hn, hr10', hhead, hpcLt, w12, w184, hrax,
      reached_never (stopTag_never h1' (of_decide_eq_false h2))⟩))
  · -- `Stop::First`.
    dsimp only at h1 h2; rw [cT1] at h1; rw [cT2] at h2
    obtain ⟨hI', w12, w184, hrax, hr10'⟩ := hleaf hwB_S3 hm'
    have h1' : stopTag c.stop = 1 := by simpa using h1
    dsimp only at h3; rw [cAt0] at h3
    exact .done _ (.inr (.inr (.inl ⟨hpc', s, hI', hn, hr10', hhead, hpcLt, w12, w184, hrax,
      stopTag_one h1', hsome (of_decide_eq_false h3)⟩)))

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
