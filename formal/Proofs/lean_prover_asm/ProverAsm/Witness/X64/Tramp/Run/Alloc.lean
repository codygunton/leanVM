module

public import ProverAsm.Witness.X64.Tramp.Run.Call
public import ProverAsm.Witness.X64.Tramp.Run.Pad
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: a block task's allocations

`head_step`: from the task loop's head, a task at or past `written` goes to the padding task
(`c749`); a task below `written` calls `calloc` for the block's state (`c88`). The checks of the
block's instances do not fail: there are at most `512`, up to at most the inputs' end. `c88_step`: a failed allocation
ends the run, else `calloc` for
`u` (`c94`). `c94_step`: a failed allocation ends the run, else `block`'s first loop's start
(`c98`), the claim holding the state and `u`, `u` zeros.

A call of the allocator ends a segment of the claim (`AllocCall`): what the step gives is the cut after the call, in
every state that
its return allows.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- A block's bytes: the state's and `u`'s. -/
abbrev blockBytes : Nat := 102400

/-- The block task's ghosts: the task below `written`, the block's instances (`33`), the inputs
(`34`), `depth` (`35`) and `&column` (`37`). -/
def BlockG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  (g 25).toNat < x.written ∧ g 33 = BitVec.ofNat 64 (min 512 (x.nInputs - 512 * (g 25).toNat)) ∧
    g 34 = x.inp ∧ g 35 = BitVec.ofNat 64 x.depth ∧ g 37 = x.cp

/-- The blocks that the claim holds in a block task: `u` (ghost `38`) and the state (`32`). -/
abbrev blks (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := [(g 38, blockBytes), (g 32, blockBytes)]

/-- A block task's facts, but the blocks: the ghosts, the finished blocks of the column, the direction flag. -/
def PB0 [Host] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ BlockG x g ∧ ColDone x x.start (g 25).toNat d.dmem ∧ d.df = false

/-- After the first allocation (`c88`), the claim holding `bs`: the state allocated, or the allocation failed. -/
def P88 [Host] (x : Ctx) (bs : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB0 x g d ∧ ((g 32 = 0 ∧ Host.refuses) ∨ g 32 ≠ 0 ∧ bs = [(g 32, blockBytes)] ∧ Held x bs d.dmem)

/-- After the second allocation (`c94`): the state allocated; `u` allocated, holding zeros, or the
allocation failed. -/
def P94 [Host] (x : Ctx) (bs : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB0 x g d ∧ g 32 ≠ 0 ∧ ((g 38 = 0 ∧ Host.refuses) ∨ g 38 ≠ 0 ∧ bs = blks g ∧ Held x bs d.dmem ∧
    BytesAt d.dmem (g 38) (List.replicate blockBytes 0))

/-- At `block`'s first loop's start (`c98`): the state and `u` held, `u` zeros. -/
def P98 [Host] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB0 x g d ∧ g 32 ≠ 0 ∧ g 38 ≠ 0 ∧ Held x (blks g) d.dmem ∧ BytesAt d.dmem (g 38) (List.replicate blockBytes 0)

section
variable [Host] {k : Nat} {x : Ctx} {tb : BitVec 64}

/-- RSP at a call: the frame less `8`. -/
theorem rsp_call {A : Cut2} (hrs : A.rs = rs9) {g : Nat → BitVec 64} {d d1 : MachineData}
    {S : SState} (hm : Match (A.envAt k g d) S d1) (hr : S.reg .rsp = some (.ptr 4 0)) :
    rspOf d1 = g 20 := by
  rw [show rspOf d1 = _ from hm.regs .rsp _ hr]
  show (A.envAt k g d).base 4 + BitVec.ofInt 64 0 = _
  rw [(base_rs9 hrs).1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- A word the environment holds, loaded at the closure. -/
theorem load5 {A : Cut2} (hrs : A.rs = rs9) {g : Nat → BitVec 64} {d : MachineData}
    (h21 : g 21 = x.c) (hws : ∀ q ∈ x.ws, WordAt d.dmem q.1 8 q.2) {o v : Nat}
    (hq : (x.c + BitVec.ofNat 64 o, v) ∈ x.ws) :
    (A.envAt k g d).load 5 o 8 = BitVec.ofNat 64 v :=
  load_word (by rw [(base_rs9 hrs).2.1, h21]) (hws _ hq)

/-- The block's first instance and the end of its instances, as the head computes them. -/
theorem eval_ends (hx : Ok x) {A : Cut2} (hrs : A.rs = rs9) {g : Nat → BitVec 64}
    {d : MachineData} (h21 : g 21 = x.c) (hws : ∀ q ∈ x.ws, WordAt d.dmem q.1 8 q.2)
    (ht : (g 25).toNat < x.written) :
    firstS.eval (A.envAt k g d) = BitVec.ofNat 64 (512 * (g 25).toNat) ∧
      endS.eval (A.envAt k g d) = BitVec.ofNat 64 (min x.nInputs (512 * (g 25).toNat + 512)) ∧
      512 * (g 25).toNat < x.nInputs ∧ 512 * (g 25).toNat + 512 < 2 ^ 64 := by
  have hL : (A.envAt k g d).load 5 16 8 = BitVec.ofNat 64 x.nInputs :=
    load5 hrs h21 hws (o := 16) (by simp [Ctx.ws, runWords])
  have hN : 200 * x.nInputs ≤ 2 ^ 64 := by have := hx.inpNoWrap; unfold NoWrap at this; omega
  have hb : 512 * (g 25).toNat + 512 ≤ x.nInputs + 511 := by
    have := hx.written_eq; omega
  have hs : firstS.eval (A.envAt k g d) = BitVec.ofNat 64 (512 * (g 25).toNat) := by
    have h : g 25 <<< 9 = BitVec.ofNat 64 (512 * (g 25).toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    simp only [firstS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    exact h
  have hN' : x.nInputs < 2 ^ 64 := by omega
  have hT : 512 * (g 25).toNat + 512 < 2 ^ 64 := by omega
  refine ⟨hs, ?_, by omega, hT⟩
  have hu : (BitVec.ofNat 64 x.nInputs).ult (BitVec.ofNat 64 (512 * (g 25).toNat + 512)) =
      decide (x.nInputs < 512 * (g 25).toNat + 512) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN', Nat.mod_eq_of_lt hT]
  simp only [endS, Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq, hL, hs]
  rw [← BitVec.ofNat_add, hu]
  by_cases hc : x.nInputs < 512 * (g 25).toNat + 512
  · rw [decide_eq_true hc, ite_eq_left rfl, Nat.min_eq_left (Nat.le_of_lt hc)]
  · rw [decide_eq_false hc, ite_eq_right Bool.false_ne_true, Nat.min_eq_right (Nat.not_lt.1 hc)]

/-- The block's instances, as the head computes them. -/
theorem eval_σ33 (hx : Ok x) {A : Cut2} (hrs : A.rs = rs9) {g : Nat → BitVec 64}
    {d : MachineData} (h21 : g 21 = x.c) (hws : ∀ q ∈ x.ws, WordAt d.dmem q.1 8 q.2)
    (ht : (g 25).toNat < x.written) :
    σ33.eval (A.envAt k g d) = BitVec.ofNat 64 (min 512 (x.nInputs - 512 * (g 25).toNat)) := by
  obtain ⟨h1, h2, h3, h4⟩ := eval_ends (k := k) hx hrs h21 hws ht
  simp only [σ33, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

/-- **A walk that ends at a call of the allocator with the claim holding `bs`**: what it left, and `Next` in every
state that the
call's return allows, with the blocks that the claim then holds. -/
def AtCall (x : Ctx) (tb : BitVec 64) (bs : List (BitVec 64 × Nat)) (Next : List (BitVec 64 × Nat) → MachineState →
    Prop)
    (st st1 : MachineState) : Prop :=
  x.Ran bs st st1 ∧ AllocCall x.rt x.S tb x.R x.W x.m0 bs st1 Next

/-- **From the head**: the padding task, or the first allocation. -/
theorem head_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st (rtRel x.Oth)) :
    Eventually (x.tr []) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hh x) c749 (P749 x) g' st' (rtRel x.Oth) ∧ g' 25 = g 25 ∧ x.Ran [] st st') ∨
      (g 25).toNat < x.written ∧ AtCall x tb [] (fun bs st2 ↦
        ∃ g', At2 k x.m0 48 x.Out (Hh x) c88 (P88 x bs) g' st2 (rtRel x.Oth) ∧ g' 25 = g 25) st st') st := by
  obtain ⟨hB, ht, hcol, hdf⟩ := hA.p
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  have hws := hx.wordsAtBase hA rfl rfl f20 fun a h ↦ hx.cols_in (Nat.le_of_lt ht.2.1) h
  -- a task that does not go to the padding is below `written`
  have below : (SBool.not (.cmp .ult .W64 (.var 25) (.load 6 0 8))).eval (head.envAt k g st.data) = false →
      (g 25).toNat < x.written := fun h ↦ by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      Bool.not_eq_false'] at h
    rw [load_word (a := x.w) (by show g 22 + _ = _; rw [f22, BitVec.add_zero]) (hws _ w_mem)] at h
    simp only [BitVec.ult, decide_eq_true_eq] at h
    have hlt : x.written < 2 ^ 64 := by
      have := ProverAsm.Runtime.LibcWitness.wordOf_lt st.data.dmem x.w
      rw [(hws _ w_mem).2] at this
      exact this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
    exact h
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl (by decide) f20 []) (cuts := cuts) (jt := jumpTable code) wHead
    ⟨trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (head_749 hx hA hm hc hpc)),
    fun _ ⟨_, hc, _⟩ ↦ (?_ : False).elim, fun _ ⟨_, hc, _⟩ ↦ (?_ : False).elim,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the block's first instance is not past the end
    obtain ⟨h1, h2, h3, h4⟩ := eval_ends (k := k) (A := head) (d := st.data) hx rfl f21 hws (below hc.2.1)
    have h : (endS.eval (head.envAt k g st.data)).ult (firstS.eval (head.envAt k g st.data)) = true := by
      have h := hc.1
      simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq] at h
      exact h
    rw [h1, h2] at h
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
    omega
  · -- the block has at most `512` instances
    have h : (!(σ33.eval (head.envAt k g st.data)).ult (BitVec.ofNat 64 513)) = true := by
      have h := hc.1
      simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq] at h
      exact h
    rw [eval_σ33 hx rfl f21 hws (below hc.2.2.1)] at h
    simp only [BitVec.ult, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  let env := head.envAt k g st.data
  have hwr : (g 25).toNat < x.written := below hc.2.2.1
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) chk_hcall.1
  have hWs : ∀ a, InLim env [(4, 0, 1320)] a → scratchRet x.m0 x.S a := fun a h ↦ hx.limFrame rfl f20 h
  have hk1 : KeptOff x.Oth x.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_hcall.2.1).trans f20
  have hcol1 := hcol.frame (Nat.le_of_lt ht.2.1) hW fun a h hin ↦ (hx.mineOff hin).1 (hWs a h)
  have hrdi : reg st1.data .rdi = 102400#64 := hm.regs .rdi (.lit 102400) chk_hcall.2.2.1
  have hrsi : reg st1.data .rsi = 1#64 := hm.regs .rsi (.lit 1) chk_hcall.2.2.2.1
  have hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = blockBytes := by rw [hrdi, hrsi]; rfl
  refine .done _ (.inr ⟨hwr, ⟨hW.mono fun a h ↦ .inr (.inl (hWs a h)), hm.kept_ro hA.wf⟩,
    .calloc (hx.heapCall hr hk1 (hm.df.trans hdf)) hpc.1 (by rw [hn]; decide) fun st2 bs' hq ↦
      ⟨gC σ88 [(.rax, 32)] [] env st2.data, ?_, rfl⟩⟩)
  refine At2.call_result (B := c88) (σ := σ88) (res := [(.rax, 32)]) (resM := []) (p := 9) (lim := [(4, 0, 1320)])
    (clim := []) (cp := []) (Qc := fun _ d ↦ d = st2.data) (Rc := fun q ↦ scratch st1.data x.S' q ∨
        ¬ AllocRd x.S x.R x.W x.m0 [] q)
    hA hm rfl chk_hcall.2.2.2.2 (hq.1.pc.trans hpc.2) hq.1.rsp rfl fun st3 h3 ↦ ?_
  rw [h3]
  refine ⟨hx.backEff hA rfl hr hq.1, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]), frameAlign_ok hx rfl rfl f20,
    fun a h ↦ (covered_cov (gC_gok σ88 [(.rax, 32)] [] env st2.data) (by decide +kernel)
      (H' := Hh x (gC σ88 [(.rax, 32)] [] env st2.data)) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  refine ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, ⟨hwr, eval_σ33 hx rfl f21 hws hwr, ?_, ?_, ?_⟩,
    ColDone.back hx (Nat.le_of_lt ht.2.1) hcol1 hr hq.1, hq.1.df⟩, ?_⟩
  · show env.load 5 8 8 = _
    rw [load5 rfl f21 hws (o := 8) (v := x.inp.toNat) (by simp [Ctx.ws, runWords])]; simp
  · show env.load 7 0 8 = _
    rw [load_word (a := x.dp) (by rw [(base_rs9 rfl).2.2.2.1, f23, BitVec.add_zero])
      (hws _ dp_mem)]
  · show env.load 5 40 8 = _
    rw [load5 rfl f21 hws (o := 40) (v := x.cp.toNat) (by simp [Ctx.ws, runWords])]; simp
  · rw [show gC σ88 [(.rax, 32)] [] env st2.data 32 = reg st2.data .rax from rfl]
    have hres := hq.2
    simp only [hn] at hres
    rcases hres with ⟨h0, -, hr⟩ | ⟨hnew, -, -, rfl⟩
    · exact .inl ⟨h0, hr⟩
    · exact .inr ⟨hnew.ne, rfl, held_nil.new hnew⟩

/-- **After the first allocation**: a failed one ends the run, else `calloc` for `u`. -/
theorem c88_step (hp : Placed code k) (hx : Ok x) {bs : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c88 (P88 x bs) g st (rtRel x.Oth)) :
    Eventually (x.tr bs) (fun st' ↦ ClaimNull (runCalls k) st' ∨ AtCall x tb bs (fun bs' st2 ↦
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c94 (P94 x bs') g' st2 (rtRel x.Oth) ∧ g' 25 = g 25) st st') st := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf⟩, hrt⟩ := hA.p
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  refine null_of_run (by decide) hA.pc (At2.walkR (fun _ _ h ↦ .single h) hp hA (cut_in hx hA rfl rfl (by decide) f20 bs) (cuts := cuts)
      (jt := jumpTable code) w88 ⟨trivial, rfl, trivial⟩ ?_)
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ (stop_leaf (hrt.resolve_right fun h ↦ h.1 (zero_of_test hc.1)).2 hp hx hA rfl f20 hm chk_88.1 (by decide) hpc).monoR
      fun _ h ↦ .inl ⟨(hA.m.regs .rax (.var 32) rfl).trans (zero_of_test hc.1), h⟩, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := c88.envAt k g st.data
  have h32 : g 32 ≠ 0 := by
    have h := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
      BitVec.setWidth_eq, BitVec.and_self] at h
    change (g 32 == 0#64) = false at h
    intro h0; rw [h0] at h; exact absurd h (by decide)
  obtain ⟨rfl, hheld⟩ : bs = [(g 32, blockBytes)] ∧ Held x bs st.data.dmem := by
    rcases hrt with h0 | ⟨-, h⟩
    · exact absurd h0.1 h32
    · exact h
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) chk_88.2.1
  have hWs : ∀ a, InLim env [(4, 0, 1320)] a → scratchRet x.m0 x.S a := fun a h ↦ hx.limFrame rfl f20 h
  have hk1 : KeptOff x.Oth x.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_88.2.2.1).trans f20
  have hcol1 := hcol.frame (Nat.le_of_lt ht.2.1) hW fun a h hin ↦ (hx.mineOff hin).1 (hWs a h)
  have hrdi : reg st1.data .rdi = 102400#64 := hm.regs .rdi (.lit 102400) chk_88.2.2.2.1
  have hrsi : reg st1.data .rsi = 1#64 := hm.regs .rsi (.lit 1) chk_88.2.2.2.2.1
  have hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = blockBytes := by rw [hrdi, hrsi]; rfl
  refine .done _ (.inr ⟨⟨hW.mono fun a h ↦ .inr (.inl (hWs a h)), hm.kept_ro hA.wf⟩,
    .calloc (hx.heapCall hr hk1 (hm.df.trans hdf)) hpc.1 (by rw [hn]; decide) fun st2 bs' hq ↦
      ⟨gC [] [(.rax, 38)] [] env st2.data, ?_, rfl⟩⟩)
  refine At2.call_result (B := c94) (σ := []) (res := [(.rax, 38)]) (resM := []) (p := 9) (lim := [(4, 0, 1320)])
    (clim := []) (cp := []) (Qc := fun _ d ↦ d = st2.data)
    (Rc := fun q ↦ scratch st1.data x.S' q ∨ ¬ AllocRd x.S x.R x.W x.m0 [(g 32, blockBytes)] q)
    hA hm rfl chk_88.2.2.2.2.2 (hq.1.pc.trans hpc.2) hq.1.rsp rfl fun st3 h3 ↦ ?_
  rw [h3]
  refine ⟨hx.backEff hA rfl hr hq.1, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]), frameAlign_ok hx rfl rfl f20,
    fun a h ↦ (covered_cov (gC_gok [] [(.rax, 38)] [] env st2.data) (by decide +kernel)
      (H' := Hh x (gC [] [(.rax, 38)] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h), ?_⟩
  refine ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hbg, ColDone.back hx (Nat.le_of_lt ht.2.1) hcol1 hr hq.1,
      hq.1.df⟩, h32, ?_⟩
  rw [show gC [] [(.rax, 38)] [] env st2.data 38 = reg st2.data .rax from rfl]
  have hres := hq.2
  simp only [hn] at hres
  rcases hres with ⟨h0, -, hr⟩ | ⟨hnew, -, hz, rfl⟩
  · exact .inl ⟨h0, hr⟩
  · exact .inr ⟨hnew.ne, rfl, ((hheld.frame (hm.kept_ro hA.wf)).back hq.1).new hnew, hz⟩

/-- **After the second allocation**: a failed one ends the run, else `block`'s first loop's start. -/
theorem c94_step (hp : Placed code k) (hx : Ok x) {bs : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c94 (P94 x bs) g st (rtRel x.Oth)) :
    Eventually (x.tr bs) (fun st' ↦ ClaimNull (runCalls k) st' ∨ x.Ran bs st st' ∧
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c98 (P98 x) g' st' (rtRel x.Oth) ∧ g' 25 = g 25 ∧ bs = blks g') st := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf⟩, h32, hrt⟩ := hA.p
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  refine null_of_run (by decide) hA.pc (At2.walkR (fun _ _ h ↦ .single h) hp hA (cut_in hx hA rfl rfl (by decide) f20 bs) (cuts := cuts)
      (jt := jumpTable code) w94 ⟨trivial, trivial, trivial⟩ ?_)
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ (stop_leaf (hrt.resolve_right fun h ↦ h.1 (zero_of_test hc.1)).2 hp hx hA rfl f20 hm chk_94.1 (by decide) hpc).monoR
      fun _ h ↦ .inl ⟨(hA.m.regs .rax (.var 38) rfl).trans (zero_of_test hc.1), h⟩, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h38 : g 38 ≠ 0 := by
    have h := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
      BitVec.setWidth_eq, BitVec.and_self] at h
    change (g 38 == 0#64) = false at h
    intro h0; rw [h0] at h; exact absurd h (by decide)
  obtain ⟨rfl, hheld, hz⟩ : bs = blks g ∧ Held x bs st.data.dmem ∧ BytesAt st.data.dmem (g 38)
      (List.replicate blockBytes 0) := by
    rcases hrt with h0 | ⟨-, h⟩
    · exact absurd h0.1 h38
    · exact h
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) chk_94.2.1
  have hWs : ∀ a, InLim (c94.envAt k g st.data) [(4, 0, 1320)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limFrame rfl f20 h
  -- `u`'s bytes are not the claim's own at its entry: not the frame's
  have hz' : BytesAt st'.data.dmem (g 38) (List.replicate blockBytes 0) := fun i hi ↦ by
    rw [hW _ fun h ↦ ?_]
    · exact hz i hi
    · exact (hx.stackOff (hWs _ h)).1 ((hheld.1 _ List.mem_cons_self).2.2.2 i (by simpa using hi))
  refine .done _ (.inr ⟨⟨hW.mono fun a h ↦ .inr (.inl (hWs a h)), hm.kept_ro hA.wf⟩, _, hA.next hm hpc (B := c98)
      (σ := []) (p := 9) (lim := [(4, 0, 1320)])
    chk_94.2.2 (fresh2_none (by decide)) (baseAliases_ok rfl rfl (by
      show g 26 = g 21; rw [f26, f21])) (frameAlign_ok hx rfl rfl f20)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (H' := Hh x g) fun _ h ↦ h)
    ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hbg,
      hcol.frame (Nat.le_of_lt ht.2.1) hW fun a h hin ↦ (hx.mineOff hin).1 (hWs a h), hm.df.trans hdf⟩, h32, h38,
      hheld.frame (hm.kept_ro hA.wf), hz'⟩, rfl, rfl⟩)

end

end

end ProverAsm.Witness.X64.Tramp.Run
