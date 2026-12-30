module

public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Witness.X64.Confined
public import ProverAsm.Witness.X64.FcLanes.Call
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

/-!
# `from_committed`'s `lanes` closure meets its contract

`fcLanes_spec`: with a scratch budget of at least `680` bytes, the closure meets `FcLanesSpec`. Its
`commit` does nothing, so the transpose's results stay in its frame: the closure changes only its
scratch stack, and the proof follows its control and its frame, not the transposed bits.

The prologue (`prologue_spec`, the walk `wP`) reaches the word loop's head for lane `0` and word `0`;
each word (`word_spec`) gathers the rows (the walk `wW`, with the swap loop for `j = 8`) and runs the
swap loops for `j = 4, 2, 1` (`wS4`, `wS2`, `wS1`, generic stages of
`ProverAsm.Witness.X64.Transpose`), to the latch; the latch (`back_spec`, `wB`) goes to the next
word, the next lane or the return. Induction on the words left (`loop`).
-/

namespace ProverAsm.Witness.X64.FcLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure12 ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (Tpl FcLanesSpec FcLanesPost fcLanesLabel M32 andS sub_add_ofNat
  align_bound)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf load_of_wordAt)

@[expose] public section

section
variable [Kraken.Labels]

/-- The prologue's and the latch's regions: the frame, the pushes and the return address. -/
def fRegions (c : Call) : List (BitVec 64 × Nat) := [(c.F, 640), (c.rsp0 - 16#64, 24)]

/-- The prologue's environment at the entry: ghost `80` the state. -/
def pEnv (c : Call) : Env := pT.env c.m0 (fRegions c) fun _ ↦ c.st

/-- The word's ghosts: the state, the lane's rows' offset and the word. -/
def wVars (c : Call) (l w j : Nat) : BitVec 64 :=
  if j = 18 then c.st else if j = 19 then BitVec.ofNat 64 (4096 * l) else BitVec.ofNat 64 w

/-- The word's environment at `d`: the frame, the constants and the rows. -/
def wEnv (c : Call) (l w : Nat) (d : MachineData) : Env :=
  fcT.env d [(c.rows l w, rowsSize)] (wVars c l w)

/-- The latch's environment at `d`. -/
def bEnv (c : Call) (d : MachineData) : Env := bT.env d (fRegions c) fun _ ↦ 0

end

end

public section

/-- A frame pointer's value, from the frame's. -/
theorem ptr_eval [Kraken.Labels] {env : Env} {x : Sym} {F : BitVec 64} (hx : x.eval env = F) (o : Nat) :
    (Sym.bin .add .W64 x (.lit o)).eval env = Transpose.symVal F (.ptr 0 (o : Int)) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Transpose.symVal, hx, BitVec.ofInt_natCast]

/-- A comparison of a register holding `a` with the literal `b`. -/
theorem cmp_eval [Kraken.Labels] {env : Env} {r : Reg64} {a b : Nat} (hr : env.regs r = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.reg r) (.lit b)).eval env = decide (a = b) := by
  show (low .W64 (env.regs r) == low .W64 (BitVec.ofNat 64 b)) = _
  rw [low_W64, low_W64, hr, ofNat_beq ha hb]

namespace Call.Ok

variable {c : Call} [Kraken.Labels] (h : c.Ok)
include h

/-- The frame and the pushes, mapped and apart, at a state that keeps the entry's memory mapped. -/
theorem fRegions_wf {t : Tpl} {d : MachineData} (hk : Kept c.m0.dmem d.dmem) {vars : Nat → BitVec 64} :
    (t.env d (fRegions c) vars).WFRo := by
  have hF := h.F_facts; have hS := h.F_ge; have := h.rsp0_top
  have hP := h.toNat_rsp0_sub (o := 16) (by decide)
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' _ hne hb hb' ↦ ?_)
  · simp only [fRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun i hi ↦ hk _ (h.mapped_stack (a := c.F) (k := 640) hS (by omega) i hi),
        show c.F.toNat + 640 ≤ 2 ^ 64 by omega⟩
    · exact ⟨fun i hi ↦ hk _ (h.mapped_stack (a := c.rsp0 - 16#64) (k := 24) (by omega) (by omega) i hi),
        show (c.rsp0 - 16#64).toNat + 24 ≤ 2 ^ 64 by omega⟩
  · rcases r with _ | _ | r <;> rcases r' with _ | _ | r' <;>
      simp only [fRegions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at hb hb' <;>
      obtain ⟨rfl, rfl⟩ := hb <;> obtain ⟨rfl, rfl⟩ := hb'
    · exact absurd rfl hne
    · unfold Apart; omega
    · unfold Apart; omega
    · exact absurd rfl hne

/-- The frame and the pushes are the closure's to read and write. -/
theorem fRegions_in {t : Tpl} {d : MachineData} {vars : Nat → BitVec 64} : EnvIn c.Rd c.Wr (t.env d (fRegions c) vars) := by
  have hF := h.F_facts; have := h.rsp0_top; have := h.budget; have := h.rsp0_ge
  have hP := h.toNat_rsp0_sub (o := 16) (by decide)
  exact .of ⟨rwIn (h.stack_in (a := c.F) (n := 640) h.F_ge (by omega)),
    rwIn (h.stack_in (a := c.rsp0 - 16#64) (n := 24) (by omega) (by omega)), trivial⟩

/-! ## The prologue -/

omit h in
theorem subF_eval : subF.eval (pEnv c) = c.F := by
  simp only [subF, andS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  show ((c.rsp0 - 16#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 640 = _
  rw [BitVec.ofInt_ofNat, BitVec.add_zero]
  rfl

/-- **The template describes the entry.** -/
theorem pEnv_match : Match (pEnv c) pT.S c.m0 := by
  have hF := h.F_facts
  have hX : (c.rsp0 - 16#64) &&& BitVec.ofNat 64 M32 = c.F + 640#64 := by
    show _ = ((c.rsp0 - 16#64) &&& BitVec.ofNat 64 M32) - 640#64 + 640#64
    rw [BitVec.sub_add_cancel]
  refine Tpl.match_of (by simp [RegionsOk, fRegions, pT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [pT] at hp)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun wr hw ↦ by simp [pT] at hw) (fun p hp ↦ by simp [pT] at hp)
  · simp only [pT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show c.rsp0 = (c.rsp0 - 16#64) + BitVec.ofInt 64 16
      rw [BitVec.ofInt_ofNat, BitVec.sub_add_cancel]
    · exact h.rdi
  · simp only [pT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine align_bound (r := 0) (k := 4) (by decide) ?_
      show c.F.toNat % 16 = 0
      omega
    · exact align_bound (r := 0) (k := 5) (by decide) hF.1
  · simp only [pT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show andS.eval (pEnv c) = c.F + BitVec.ofInt 64 640
      simp only [andS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show (c.rsp0 - 16#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32 = _
      rw [BitVec.ofInt_ofNat, BitVec.ofInt_ofNat, BitVec.add_zero, hX]
    · show subF.eval (pEnv c) = c.F + BitVec.ofInt 64 0
      rw [subF_eval, BitVec.ofInt_ofNat, BitVec.add_zero]

omit h in
/-- A word the prologue pushes. -/
theorem prologue_push {d : MachineData} (hm : Match (pEnv c) wP.S0 d) {o a : Nat} {r : Reg64}
    (ho : o + a = 16) (ha : 8 ≤ a) (hw : ∀ i < 8, findWrite 1 (o + i) wP.S0.mem = some (.reg r, i)) :
    WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 a) 8 (c.m0.regs.get64 r).toNat := by
  have := wordAt_of_byteOf (hm.bytesAt_write (r := 1) (b := c.rsp0 - 16#64) (sz := 24) rfl
    (by omega) hw)
  rwa [sub_add_ofNat (by omega) (by decide), show 16 - o = a by omega] at this

/-- **The prologue's leaf**: the word loop's head for lane `0` and word `0`. -/
theorem prologue_leaf {d : MachineData} (hm : Match (pEnv c) wP.S0 d) : c.WordInv 0 0 d := by
  have hwf : (pEnv c).WFRo := h.fRegions_wf (t := pT) (Kept.refl _)
  have hP := h.toNat_rsp0_sub (o := 16) (by decide)
  have := h.rsp0_ge; have := h.budget
  obtain ⟨hrsp, hrcx, hrdx, hrsi, hr8, hrdi, hrbp, hr9, hr10, hr11, hkeep, hlim⟩ := wP_leaf
  obtain ⟨p0, p8⟩ := wP_pushes
  refine ⟨⟨?_, ?_, prologue_push hm rfl (by decide) p0, prologue_push hm rfl (by decide) p8, ?_,
    fun p hp ↦ ?_, fun r hr ↦ ?_, ?_, hm.kept_ro hwf, hm.df.trans h.df⟩, by decide, by decide,
    by rw [hm.regs _ _ hr9]; rfl, by rw [hm.regs _ _ hr10]; rfl, by rw [hm.regs _ _ hr11]; rfl⟩
  · rw [rspOf, hm.regs _ _ hrsp, subF_eval]
  · rw [hm.regs _ _ hrbp]
    show c.rsp0 - 16#64 + BitVec.ofInt 64 8 = _
    rw [BitVec.ofInt_ofNat]
    exact sub_add_ofNat (by decide) (by decide)
  · rw [hm.regs _ _ hrdi]; rfl
  · simp only [ptrRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [hm.regs _ _ hrcx]; exact ptr_eval subF_eval 352
    · rw [hm.regs _ _ hrdx]; exact ptr_eval subF_eval 224
    · rw [hm.regs _ _ hrsi]; exact ptr_eval subF_eval 160
    · rw [hm.regs _ _ hr8]; exact ptr_eval subF_eval 128
  · rw [hm.regs _ _ (Transpose.keeps_get hkeep hr)]; rfl
  · refine (hm.sameOutside_within hwf hlim).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
    simp only [List.mem_singleton] at hq
    subst hq
    simp only [pEnv, Tpl.env, Env.ofMachine, fRegions, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact h.scratch_of (by simp only at h1; omega) (by simp only at h2; omega)

/-! ## A word -/

omit h [Kraken.Labels] in
theorem toNat_rows_le {l w : Nat} (hl : l < 25) (hw : w < 8) (hnw : NoWrap c.st 102400) :
    (c.rows l w).toNat = c.st.toNat + (4096 * l + 8 * w) := by
  unfold NoWrap at hnw
  exact toNat_add_ofNat _ _ (by omega)

/-- **The word's environment is well formed**: the rows lie in the state, apart from the frame. -/
theorem wEnv_wf {l w : Nat} {d : MachineData} (hi : c.WordInv l w d) : (wEnv c l w d).WFRo := by
  have hl := hi.hl; have hw := hi.hw
  have hr := toNat_rows_le hl hw h.stNW
  have hnw := h.stNW; unfold NoWrap at hnw
  have hF := h.F_facts; have hS := h.F_ge; have := h.rsp0_top
  refine Transpose.env_wf (h.frameOk hi.base) fun e he ↦ ?_
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨fun i hi' ↦ ?_, show (c.rows l w).toNat + 4040 ≤ 2 ^ 64 by omega, ?_⟩
  · rw [Call.rows, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hi.base.kept _ (h.stM _ (by simp only [rowsSize] at hi'; omega))
  · show Apart (rspOf d) 640 (c.rows l w) 4040
    rw [hi.base.rsp]
    refine Lanes.Call.apart_of_pointwise (show c.F.toNat + 640 ≤ 2 ^ 64 by omega)
      (show (c.rows l w).toNat + 4040 ≤ 2 ^ 64 by omega) (by decide) (by decide) fun p hp hq ↦ ?_
    rw [inRange_iff (by omega)] at hp
    rw [inRange_iff (by omega), hr] at hq
    refine (h.stack p (h.scratchRet_of (by omega) (by omega))).1 ?_
    rw [inRange_iff hnw]
    omega

/-- **The template describes the word loop's head.** -/
theorem wEnv_match {l w : Nat} {d : MachineData} (hi : c.WordInv l w d) : Match (wEnv c l w d) wS d := by
  have hok : ∀ p ∈ ptrRegs, Transpose.SymOk p.2 = true := by decide
  have hb5 : (wEnv c l w d).base 5 = c.rows l w :=
    Env.base_eq (Transpose.env_regions_xs fcT d 0 (xs := [(c.rows l w, rowsSize)]) (vars := wVars c l w))
  refine Transpose.tpl_match (h.frameOk hi.base) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ hw ↦ by cases hw)
    (fun _ hp ↦ by cases hp)
  · rcases List.mem_append.mp hp with hp | hp
    · rw [hi.base.ptrs p hp, Transpose.eval_symVal (hok p hp), hi.base.rsp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hi.base.rdi
    · exact hi.r10
    · exact hi.r11
  · simp only [List.mem_singleton] at hp
    subst hp
    show rowsAddr.eval (wEnv c l w d) = (wEnv c l w d).base 5 + BitVec.ofInt 64 0
    simp only [rowsAddr, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hb5, BitVec.ofInt_ofNat, BitVec.add_zero]
    show BitVec.ofNat 64 (4096 * l) + (c.st + BitVec.ofNat 64 w * BitVec.ofNat 64 8) =
      c.st + BitVec.ofNat 64 (4096 * l + 8 * w)
    rw [BitVec.ofNat_add, show BitVec.ofNat 64 (8 * w) = BitVec.ofNat 64 w * BitVec.ofNat 64 8 by
      rw [Nat.mul_comm, BitVec.ofNat_mul]]
    ring

end Call.Ok

section
variable [Host] {c : Call} {k : Nat}

/-- **The prologue**: from the entry, the machine reaches the word loop's head for lane `0` and
word `0`. -/
theorem prologue_spec (hp : Placed code k) (h : c.Ok) :
    Eventually (step1Acc c.Rd c.Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + wordAt) ∧ c.WordInv 0 0 st.data)
      ⟨c.m0, Host.addrOf (k + 0)⟩ :=
  walk_thenIn (env := pEnv c) (st := ⟨c.m0, _⟩) hp wP (h.fRegions_wf (Kept.refl _)) h.fRegions_in ⟨trivial, trivial⟩ rfl
    h.pEnv_match
    ⟨fun _ hl ↦ .done _ ⟨hl.2.2, h.prologue_leaf hl.1⟩, trivial⟩

/-- **A swap loop**: a stage of the transpose, from its start to the next, `fcKeep` kept. -/
theorem stage_go (hp : Placed code k) {i j : Nat} {S' : SState}
    (hw : run code (jumpTable code) [j] i sS = some [⟨[], S', .at j⟩])
    (hn : Transpose.NextOk fcT S' ptrRegs [] 0 640 = true) (hk : Transpose.Keeps S' fcKeep = true)
    (h : c.Ok) {d : MachineData} (hs : Transpose.StageOk fcT d ptrRegs []) (hr : rspOf d = c.F) :
    Eventually (step1Acc c.Rd c.Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + j) ∧ Steps d st.data)
      ⟨d, Host.addrOf (k + i)⟩ :=
  (Transpose.stage_stepIn (T := fcT) hp hw hn (by decide) (by decide) hs (h.fcT_in hr)).monoR
    fun _ ⟨hpc, hm, hs', hrsp, hr, hso⟩ ↦
      ⟨hpc, hs', hrsp, fun r hr' ↦ hr r (Transpose.keeps_get hk hr'), hso,
        hm.kept_ro (Transpose.stage_wf hs), hm.df⟩

/-- **A word**: from the word loop's head for lane `l` and word `w`, the machine reaches the latch,
having changed only the frame. -/
theorem word_spec (hp : Placed code k) (h : c.Ok) {l w : Nat} {d : MachineData} (hi : c.WordInv l w d) :
    Eventually (step1Acc c.Rd c.Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + nextAt) ∧ c.Latch l w st.data)
      ⟨d, Host.addrOf (k + wordAt)⟩ := by
  have hwf := h.wEnv_wf hi
  obtain ⟨hn, hrdi, hr10, hr11, hkeep⟩ := wW_leaf
  refine walk_thenIn hp wW hwf (Transpose.env_in (h.fcT_in hi.base.rsp) fun e he i hi' ↦ ?_) ⟨trivial, trivial⟩ rfl (h.wEnv_match hi) ⟨fun st1 hst1 ↦ ?_, trivial⟩
  · simp only [List.mem_singleton] at he
    subst he
    have := hi.hl; have := hi.hw
    refine .inl ?_
    rw [Call.rows, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_ofNat (by simp only [rowsSize] at hi'; omega) (by decide)
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hm1, -, hpc1⟩ := hst1
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hs1 := Transpose.stageOk_of_leaf (h.frameOk hi.base) hwf hm1 hn (by decide)
  obtain ⟨hrsp1, hso1⟩ := Transpose.end_of_leaf hwf hm1 (by
    simp only [Transpose.NextOk, Bool.and_eq_true] at hn; exact hn.1.1)
  refine (stage_go hp wS4 wS4_leaf.1 wS4_leaf.2 h hs1 (hrsp1.trans hi.base.rsp)).bindR fun ⟨d2, pc2⟩ ⟨hpc2, h12⟩ ↦ ?_
  simp only at hpc2
  subst hpc2
  refine (stage_go hp wS2 wS2_leaf.1 wS2_leaf.2 h h12.stage (h12.rsp.trans (hrsp1.trans hi.base.rsp))).bindR fun ⟨d3, pc3⟩ ⟨hpc3, h23⟩ ↦ ?_
  simp only at hpc3
  subst hpc3
  refine (stage_go hp wS1 wS1_leaf.1 wS1_leaf.2 h h23.stage
    (h23.rsp.trans (h12.rsp.trans (hrsp1.trans hi.base.rsp)))).monoR fun ⟨d4, pc4⟩ ⟨hpc4, h34⟩ ↦ ⟨hpc4, ?_⟩
  have h14 := (h12.trans h23).trans h34
  have hb := hi.base
  have hrsp4 : rspOf d4 = c.F := h14.rsp.trans (hrsp1.trans hb.rsp)
  have hsF : SameOutside d.dmem d4.dmem (Transpose.FrameRange c.F 0 640) :=
    (hso1.trans h14.same).mono fun p hp ↦ hp.elim (by rw [hb.rsp]; exact id)
      (by rw [hrsp1, hb.rsp]; exact id)
  -- A register the gather keeps and the stages keep.
  have keep1 : ∀ r ∈ [Reg64.rbp, .r9, .r12, .r13, .r14, .r15], r ∈ fcKeep →
      d4.regs.get64 r = d.regs.get64 r := fun r hr hr' ↦
    (h14.regs r hr').trans (hm1.regs _ _ (Transpose.keeps_get hkeep hr))
  have hm4 : ∀ r v, wW.S0.reg r = some v → r ∈ fcKeep → d4.regs.get64 r = v.eval (wEnv c l w d) :=
    fun r v hv hr ↦ (h14.regs r hr).trans (hm1.regs r v hv)
  refine ⟨⟨hrsp4, (keep1 .rbp (by simp) (by simp [fcKeep])).trans hb.rbp, h.push_keep hsF (by decide)
    (by decide) hb.pRbx, h.push_keep hsF (by decide) (by decide) hb.pRbp,
    (hm4 _ _ hrdi (by simp [fcKeep])).trans rfl, Call.Ok.ptrs_of_stage h14.stage hrsp4,
    fun r hr ↦ ?_, (hb.same.trans hsF).mono fun p hp ↦ hp.elim id h.frame_scratch,
    hb.kept.trans ((hm1.kept_ro hwf).trans h14.kept), h14.df.trans (hm1.df.trans hb.df)⟩,
    hi.hl, hi.hw, (keep1 .r9 (by simp) (by simp [fcKeep])).trans hi.r9, (hm4 _ _ hr10 (by simp [fcKeep])).trans rfl,
    ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hr' : r ∈ fcKeep := by rcases hr with rfl | rfl | rfl | rfl <;> simp [fcKeep]
    exact (keep1 r (by rcases hr with rfl | rfl | rfl | rfl <;> simp) hr').trans (hb.saved r (by simpa))
  · rw [hm4 _ _ hr11 (by simp [fcKeep])]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (wEnv c l w d).vars 20 = BitVec.ofNat 64 w from rfl, ← BitVec.ofNat_add]

end

/-! ## The latch -/

namespace Call.Ok

variable {c : Call} [Kraken.Labels] (h : c.Ok)
include h

omit h in
theorem bEnv_match {d : MachineData} (hb : c.Base d) : Match (bEnv c d) bT.S d := by
  refine Tpl.match_of (by simp [RegionsOk, fRegions, bT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [bT] at hp)
    (fun p hp ↦ by simp [bT] at hp) (fun p hp ↦ by simp [bT] at hp) (fun wr hw ↦ by simp [bT] at hw)
    (fun p hp ↦ by simp [bT] at hp)
  simp only [bT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · show rspOf d = c.F + BitVec.ofInt 64 0
    rw [hb.rsp]; simp
  · show d.regs.get64 .rbp = (c.rsp0 - 16#64) + BitVec.ofInt 64 8
    rw [hb.rbp, BitVec.ofInt_ofNat]
    exact (sub_add_ofNat (a := 16) (b := 8) (by decide) (by decide)).symm

/-- A leaf without writes leaves memory as it was. -/
theorem back_mem {d d' : MachineData} (hb : c.Base d) {S : SState} (hm : Match (bEnv c d) S d')
    (hlim : writesWithin S [] = true) : ∀ a, d'.dmem.get? a = d.dmem.get? a :=
  fun a ↦ hm.sameOutside_within (h.fRegions_wf hb.kept) hlim a fun ⟨_, hp, _⟩ ↦ by cases hp

/-- **A back edge's leaf** with the frame, the pushes' RBP and the state, the frame pointers and
R12 to R15 kept, and no writes, is at a loop head. -/
theorem back_base {d d' : MachineData} (hb : c.Base d) {S : SState} (hm : Match (bEnv c d) S d')
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrbp : S.reg .rbp = some (.ptr 1 8))
    (hk : Transpose.Keeps S [.rdi, .rcx, .rdx, .rsi, .r8, .r12, .r13, .r14, .r15] = true)
    (hlim : writesWithin S [] = true) : c.Base d' := by
  have heq := h.back_mem hb hm hlim
  have hkeep : ∀ r ∈ [Reg64.rdi, .rcx, .rdx, .rsi, .r8, .r12, .r13, .r14, .r15],
      d'.regs.get64 r = d.regs.get64 r := fun r hr ↦ hm.regs _ _ (Transpose.keeps_get hk hr)
  refine ⟨?_, ?_, hb.pRbx.of_agree fun i _ ↦ heq _, hb.pRbp.of_agree fun i _ ↦ heq _,
    (hkeep .rdi (by simp)).trans hb.rdi, fun p hp ↦ ?_, fun r hr ↦ ?_,
    fun a ha ↦ (heq a).trans (hb.same a ha), fun a ha ↦ by rw [heq]; exact hb.kept a ha,
    hm.df.trans hb.df⟩
  · rw [rspOf, hm.regs _ _ hrsp]
    show c.F + BitVec.ofInt 64 0 = c.F
    simp
  · rw [hm.regs _ _ hrbp]
    show c.rsp0 - 16#64 + BitVec.ofInt 64 8 = _
    rw [BitVec.ofInt_ofNat]
    exact sub_add_ofNat (by decide) (by decide)
  · rw [← hb.ptrs p hp]
    simp only [ptrRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact hkeep _ (by rcases hp with rfl | rfl | rfl | rfl <;> simp)
  · rw [← hb.saved r hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    exact hkeep _ (by rcases hr with rfl | rfl | rfl | rfl <;> simp)

omit h in
/-- A pushed word, as the latch's environment loads it. -/
theorem bEnv_pload {d : MachineData} {o a v : Nat} (ho : o ≤ 16) (hoa : 16 - o = a)
    (hw : WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 a) 8 v) : (bEnv c d).load 1 o 8 = BitVec.ofNat 64 v := by
  refine load_of_wordAt ?_
  rw [show (bEnv c d).base 1 = c.rsp0 - 16#64 from rfl, sub_add_ofNat (a := 16) (b := o) ho (by decide),
    hoa]
  exact hw

/-- **The return**: RSP past the return address, the callee-saved registers the entry's, memory
the entry's outside the scratch stack, the return address the entry's. -/
theorem back_ret {d d' : MachineData} (hb : c.Base d) (hm : Match (bEnv c d) wB.S0 d') :
    rspOf d' = c.rsp0 + 8#64 ∧ FcLanesPost c.S c.m0 d' ∧
      (Sym.load 1 16 8).eval (bEnv c d) = word c.m0.dmem (rspOf c.m0) := by
  have := h.rsp0_ge; have := h.rsp0_top; have := h.budget
  have hP := h.toNat_rsp0_sub (o := 16) (by decide)
  obtain ⟨hrsp, hrbx, hrbp, hkeep, hlim⟩ := wB_ret
  have heq := h.back_mem hb hm hlim
  have hpop : ∀ {r : Reg64} {o a : Nat}, o ≤ 16 → 16 - o = a → wB.S0.reg r = some (.load 1 o 8) →
      WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 a) 8 (c.m0.regs.get64 r).toNat →
      d'.regs.get64 r = c.m0.regs.get64 r := fun ho hoa hr hw ↦ by
    rw [hm.regs _ _ hr]
    show (bEnv c d).load 1 _ 8 = _
    rw [bEnv_pload ho hoa hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, ⟨fun a ha ↦ (heq a).trans (hb.same a ha), ⟨fun r hr ↦ ?_,
    fun a ha ↦ by rw [heq]; exact hb.kept a ha⟩, hm.df.trans hb.df⟩, ?_⟩
  · rw [rspOf, hm.regs _ _ hrsp]
    show c.rsp0 - 16#64 + BitVec.ofInt 64 24 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_ofNat, BitVec.toNat_add, BitVec.toNat_add, hP, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rcases List.mem_cons.mp (calleeSaved_mem hr) with rfl | hr
    · exact hpop (o := 0) (by decide) rfl hrbx hb.pRbx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | hr
    · exact hpop (o := 8) (by decide) rfl hrbp hb.pRbp
    · rw [hm.regs _ _ (Transpose.keeps_get hkeep (by simpa using hr))]
      exact hb.saved _ (by simpa using hr)
  · have hmap : Mapped c.m0.dmem c.rsp0 8 := h.mapped_stack (by omega) (by omega)
    have hw : WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 0) 8 (wordOf c.m0.dmem c.rsp0 8) := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      refine WordAt.of_agree ⟨hmap, rfl⟩ fun i hi ↦ hb.same _ fun hs ↦ ?_
      unfold scratch at hs
      rw [inRange_iff (by rw [h.toNat_stack]; omega), h.toNat_stack,
        toNat_add_ofNat _ _ (by omega)] at hs
      omega
    show (bEnv c d).load 1 16 8 = _
    rw [bEnv_pload (o := 16) (by decide) rfl hw]
    exact (Lanes.Call.word_eq hmap).symm

end Call.Ok

section
variable [Host] {c : Call} {k : Nat}

/-- **The latch**: after lane `l`'s word `w`, the word loop's head for the next word, the next
lane's first word, or the return. -/
theorem back_spec (hp : Placed code k) (h : c.Ok) {l w : Nat} {d : MachineData} (hl : c.Latch l w d)
    (ihw : w + 1 < 8 → ∀ d', c.WordInv l (w + 1) d' →
      Eventually (step1Acc c.Rd c.Wr Host.exe) c.Post ⟨d', Host.addrOf (k + wordAt)⟩)
    (ihl : w = 7 → l + 1 < 25 → ∀ d', c.WordInv (l + 1) 0 d' →
      Eventually (step1Acc c.Rd c.Wr Host.exe) c.Post ⟨d', Host.addrOf (k + wordAt)⟩) :
    Eventually (step1Acc c.Rd c.Wr Host.exe) c.Post ⟨d, Host.addrOf (k + nextAt)⟩ := by
  have hb := hl.base
  have hwf : (bEnv c d).WFRo := h.fRegions_wf hb.kept
  have hlt := hl.hl; have hwt := hl.hw
  have c9 := cmp_eval (env := bEnv c d) (r := .r9) (b := 25) hl.r9 (by omega) (by decide)
  have c11 := cmp_eval (env := bEnv c d) (r := .r11) (b := 8) hl.r11 (by omega) (by decide)
  refine walk_thenIn hp wB hwf h.fRegions_in ⟨trivial, trivial, trivial, trivial⟩ rfl (Call.Ok.bEnv_match hb)
    ⟨fun st hst ↦ ?_, fun st hst ↦ ?_, fun st hst ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hst
    have hl24 : l + 1 = 25 := of_decide_eq_true (c9 ▸ hc.1)
    obtain ⟨hrsp, hpost, hret⟩ := h.back_ret hb hm
    refine .done _ ⟨?_, hrsp, hpost⟩
    simp only [Stop.Ok] at hpc
    rw [hpc, hret, retOf_eq_word]
  · obtain ⟨hm, hc, hpc⟩ := hst
    have hl1 : l + 1 ≠ 25 := of_decide_eq_false (c9 ▸ hc.1)
    have hw7 : w + 1 = 8 := of_decide_eq_true (c11 ▸ hc.2.1)
    obtain ⟨hrsp, hrbp, hr9, hr10, hr11, hkeep, hlim⟩ := wB_lane
    obtain ⟨d', pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    refine ihl (by omega) (by omega) d' ⟨h.back_base hb hm hrsp hrbp hkeep hlim, by omega, by decide,
      ?_, ?_, by rw [hm.regs _ _ hr11]; rfl⟩
    · rw [hm.regs _ _ hr9]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (bEnv c d).regs .r9 = BitVec.ofNat 64 (l + 1) from hl.r9, ← BitVec.ofNat_add]
    · rw [hm.regs _ _ hr10]
      have e6 : ∀ x : Sym, (Sym.bin .shl .W64 x (.lit 6)).eval (bEnv c d) = x.eval (bEnv c d) <<< 6 :=
        fun x ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
      rw [e6, e6]
      show (d.regs.get64 .r9 <<< 6) <<< 6 = _
      rw [hl.r9]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      omega
  · obtain ⟨hm, hc, hpc⟩ := hst
    have hw8 : w + 1 ≠ 8 := of_decide_eq_false (c11 ▸ hc.1)
    obtain ⟨hrsp, hrbp, hkeep, hlim⟩ := wB_word
    obtain ⟨d', pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    have hk : ∀ r ∈ [Reg64.r9, .r10, .r11], d'.regs.get64 r = d.regs.get64 r :=
      fun r hr ↦ hm.regs _ _ (Transpose.keeps_get hkeep (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp))
    refine ihw (by omega) d' ⟨h.back_base hb hm hrsp hrbp (by
        simp only [Transpose.Keeps, List.all_eq_true] at hkeep ⊢
        exact fun r hr ↦ hkeep r (by simp only [List.mem_cons] at hr ⊢; tauto)) hlim, hlt,
      by omega, (hk .r9 (by simp)).trans hl.r9, (hk .r10 (by simp)).trans hl.r10,
      (hk .r11 (by simp)).trans hl.r11⟩

/-- **The word loop**, by induction on the words left. -/
theorem loop (hp : Placed code k) (h : c.Ok) :
    ∀ n l w d, 8 * l + w + n = 199 → c.WordInv l w d →
      Eventually (step1Acc c.Rd c.Wr Host.exe) c.Post ⟨d, Host.addrOf (k + wordAt)⟩ := by
  intro n
  induction n with
  | zero =>
    intro l w d hn hi
    have := hi.hl; have := hi.hw
    refine (word_spec hp h hi).bindR fun ⟨d', pc⟩ ⟨hpc, hl⟩ ↦ ?_
    simp only at hpc
    subst hpc
    exact back_spec hp h hl (fun hw ↦ absurd hw (by omega)) (fun _ hl1 ↦ absurd hl1 (by omega))
  | succ n ih =>
    intro l w d hn hi
    refine (word_spec hp h hi).bindR fun ⟨d', pc⟩ ⟨hpc, hl⟩ ↦ ?_
    simp only at hpc
    subst hpc
    exact back_spec hp h hl (fun _ d'' hi' ↦ ih l (w + 1) d'' (by omega) hi')
      (fun hw7 _ d'' hi' ↦ ih (l + 1) 0 d'' (by omega) hi')

end

/-- **`from_committed`'s `lanes` closure meets its contract**, with a scratch budget of at least
`680` bytes. -/
theorem fcLanes_spec [Host] {rt : Runtime} {k S : Nat} (hp : Placed code k) (hS : 680 ≤ S) : FcLanesSpec rt S := by
  intro st m hpre
  let c : Call := ⟨m, S, st⟩
  have h : c.Ok := Call.ok_of_pre hpre hS
  have hentry : Kraken.label! fcLanesLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  refine toRun ((prologue_spec hp h).bindR fun ⟨d, pc⟩ ⟨hpc, hi⟩ ↦ ?_)
  simp only at hpc
  subst hpc
  exact loop hp h 199 0 0 d rfl hi

end

end ProverAsm.Witness.X64.FcLanes
