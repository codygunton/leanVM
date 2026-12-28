module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Body
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Kit

/-!
# `walk::<Segment>::{closure#17}` (x86-64): the cell's slot

From the entry to the cell at RAX: `used` raised and the pushes (`entry_stage`), the ownership test,
an own cell's page (`page_stage`) or `Segment::over` (`over_call`, `over_stage`): `slot_stage`, the
machine and cell of `(s.ensure x).slot x`, or a stop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ReadK

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.Links (OkAt ofInt0 ok)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk.Callee.Over (word_of_write inRange_add)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn RAcc call_in)
open ProverX64V3Clmul.Pool.Fixups (load_eval)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (ownT_apply add1_64)
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- **The body's registers**: RSP, the segment (R12), the result (RBX), the cell (RBP), the direction
flag clear. -/
structure Rg (c : RCtx) (x : UInt32) (m : MachineData) : Prop where
  rsp : rspOf m = c.F + 8#64
  r12 : reg m .r12 = c.sa
  rbx : reg m .rbx = c.out
  rbp : reg m .rbp = BitVec.ofNat 64 x.toNat
  df : m.df = false

/-- **At the ownership test**: `used` raised. -/
structure At17 [Host] (c : RCtx) (k : Nat) (x : UInt32) (st : MachineState) : Prop where
  B : RB c c.σ c.h (c.s.ensure x.toNat) c.tb st.data.dmem
  R : Rg c x st.data
  rsi : reg st.data .rsi = c.sa
  r8 : (reg st.data .r8).toNat % 2 ^ 32 = x.toNat
  r13 : reg st.data .r13 = BitVec.ofNat 64 x.toNat
  r14 : reg st.data .r14 = BitVec.ofNat 64 (x.toNat + 1)
  r10 : reg st.data .r10 = BitVec.ofNat 64 (c.s.ensure x.toNat).seg.used
  pc : st.pc = Host.addrOf (k + 17)

/-- **At the cell**, `v` at RAX, the machine `s1`. -/
def At53 [Host] (c : RCtx) (k : Nat) (x : UInt32) (s1 : SegMem GPow) (v : Cell) (st : MachineState) :
    Prop :=
  ∃ σ1 h1 tb1, RB c σ1 h1 s1 tb1 st.data.dmem ∧ Rg c x st.data ∧
    CellAt st.data.dmem (reg st.data .rax) v ∧ Off c.E c.F c.sa st.data.dmem (reg st.data .rax) 32 ∧
    reg st.data .r13 = BitVec.ofNat 64 x.toNat ∧ reg st.data .r10 = BitVec.ofNat 64 s1.seg.used ∧
    reg st.data .r9 = BitVec.ofNat 64 c.s.seg.own.1.1 ∧
    reg st.data .rsi = BitVec.ofNat 64 c.s.seg.own.1.2 ∧ st.pc = Host.addrOf (k + 53)

/-- **`Segment::over` returned** from the call at `m`: the machine `s2`, the cell `v` at RAX in the
overlay's bucket `x`; the callee-saved registers and the locals kept. -/
def OverRet [Host] (c : RCtx) (x : UInt32) (s2 : SegMem GPow) (v : Cell) (m m' : MachineData) :
    Prop :=
  ∃ σ2 h2 tb2 j, RB c σ2 h2 s2 tb2 m'.dmem ∧ j ≤ h2.x.over.mask ∧
    (h2.x.over.ctrl j).toNat < 0x80 ∧ h2.x.over.key j = x.toNat ∧
    reg m' .rax = bucketAt h2.x.overCtrl j + 8#64 ∧ CellAt m'.dmem (reg m' .rax) v ∧
    (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
    (∀ p, InRange (c.F + 8#64) 40 p → m'.dmem.get? p = m.dmem.get? p) ∧ m'.df = false ∧
    rspOf m' = c.F + 8#64

end

public section

/-! ## Kit -/

/-- A part of a region, as numbers. -/
theorem inR_iff {b p : BitVec 64} {N o n : Nat} (hnw : NoWrap b N) (ho : o < N) (h : o + n ≤ N) :
    InRange (b + BitVec.ofNat 64 o) n p ↔ b.toNat + o ≤ p.toNat ∧ p.toNat < b.toNat + o + n := by
  unfold NoWrap at hnw
  have e : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_of_lt (by omega)
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by unfold NoWrap; omega), e]

/-- **What a leaf writes**: memory changed only in its writes' bytes. -/
theorem leaf_outside [Kraken.Labels] {env : Env} (hwf : env.WFRo) {S : SState} {st' : MachineData}
    (hm : Match env S st') {mem : List Write} (hmem : S.mem = mem) {X : BitVec 64 → Prop}
    (h : AllOf (fun w ↦ ∃ b sz, env.regions[w.r]? = some (b, sz) ∧
      ∀ p, InRange (b + BitVec.ofNat 64 w.off) w.n p → X p) mem) :
    SameOutside env.mem0 st'.dmem X := fun p hp ↦
  hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ by
    rw [hmem] at hw
    clear hmem hm
    induction mem with
    | nil => exact absurd hw (by simp)
    | cons a l ih =>
      obtain ⟨⟨b', sz', hb', hX⟩, hl⟩ := h
      rcases List.mem_cons.1 hw with rfl | hw
      · rw [hb', Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact hp (hX p (inRange_add h1 h2))
      · exact ih hl hw

variable [Host] {k : Nat} {c : RCtx} {x : UInt32} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr}

omit [Host] in
/-- **A body's leaf** keeps the body's registers. -/
theorem Rg.leaf [Kraken.Labels] {st st' : MachineData} (R : Rg c x st)
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {ks : List Reg64}
    {rv : List (Reg64 × Sym)} {mem : List Write} {S : SState}
    (hm : Match (renv c.F c.sa st rs ro ret) S st') (hS : body ks rv mem S = true) :
    Rg c x st' ∧ OkAt (renv c.F c.sa st rs ro ret) false 8 (.rbx :: .rbp :: ks) []
      ((.r12, .ptr 1 0) :: rv) mem S st' := by
  have O : OkAt (renv c.F c.sa st rs ro ret) false 8 (.rbx :: .rbp :: ks) []
      ((.r12, .ptr 1 0) :: rv) mem S st' := OkAt.of hm hS
  refine ⟨⟨by rw [O.rsp, renv_base0]; rfl, ?_, (O.ks .rbx (by simp)).trans R.rbx,
    (O.ks .rbp (by simp)).trans R.rbp, hm.df.trans R.df⟩, O⟩
  refine (O.rv (.r12, .ptr 1 0) List.mem_cons_self).trans ?_
  show (renv c.F c.sa st rs ro ret).base 1 + BitVec.ofInt 64 0 = _
  rw [renv_base1, ofInt0]

omit [Host] in
/-- **A call's leaf** keeps them but RSP, at the return address. -/
theorem Rg.call [Kraken.Labels] {st st' : MachineData} (R : Rg c x st)
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {ks : List Reg64}
    {rv : List (Reg64 × Sym)} {mem : List Write} {S : SState}
    (hm : Match (renv c.F c.sa st rs ro ret) S st') (hS : called ks rv mem S = true) :
    (rspOf st' = c.F ∧ reg st' .r12 = c.sa ∧ reg st' .rbx = c.out ∧
      reg st' .rbp = BitVec.ofNat 64 x.toNat ∧ st'.df = false) ∧
      OkAt (renv c.F c.sa st rs ro ret) false 0 (.rbx :: .rbp :: ks) []
        ((.r12, .ptr 1 0) :: rv) mem S st' := by
  have O : OkAt (renv c.F c.sa st rs ro ret) false 0 (.rbx :: .rbp :: ks) []
      ((.r12, .ptr 1 0) :: rv) mem S st' := OkAt.of hm hS
  refine ⟨⟨by rw [O.rsp, renv_base0]; exact ofInt0 _, ?_, (O.ks .rbx (by simp)).trans R.rbx,
    (O.ks .rbp (by simp)).trans R.rbp, hm.df.trans R.df⟩, O⟩
  refine (O.rv (.r12, .ptr 1 0) List.mem_cons_self).trans ?_
  show (renv c.F c.sa st rs ro ret).base 1 + BitVec.ofInt 64 0 = _
  rw [renv_base1, ofInt0]

omit [Host] in
/-- The body's environment, with no further region. -/
theorem RB.wf0 [Kraken.Labels] (P : c.Pre) {st : MachineData} (B : RB c σ1 h1 s1 tb1 st.dmem)
    {ret : BitVec 64} : (renv c.F c.sa st [] [] ret).WFRo :=
  renv_wf (B.base P) (by simp) (by simp)

omit [Host] in
/-- The body's environment is the run's, with no further region. -/
theorem RB.in0 [Kraken.Labels] (P : c.Pre) {st : MachineData} (B : RB c σ1 h1 s1 tb1 st.dmem)
    {ret : BitVec 64} : OIn c.E (renv c.F c.sa st [] [] ret) :=
  renv_in (B.base P) .nil

omit [Host] in
/-- With one to read. -/
theorem RB.in1 [Kraken.Labels] (P : c.Pre) {st : MachineData} (B : RB c σ1 h1 s1 tb1 st.dmem)
    {ret : BitVec 64} {b : BitVec 64} {n : Nat} (h : Off c.E c.F c.sa st.dmem b n) :
    OIn c.E (renv c.F c.sa st [(b, n)] [2] ret) :=
  renv_in (B.base P) (.read h.2.2.2.2)

omit [Host] in
/-- With one to write. -/
theorem RB.in1w [Kraken.Labels] (P : c.Pre) {st : MachineData} (B : RB c σ1 h1 s1 tb1 st.dmem)
    {ret : BitVec 64} {b : BitVec 64} {n : Nat}
    (h : ∀ i < n, c.E.Rd st.dmem (b + BitVec.ofNat 64 i) ∧ c.E.Wr st.dmem (b + BitVec.ofNat 64 i)) :
    OIn c.E (renv c.F c.sa st [(b, n)] [] ret) :=
  renv_in (B.base P) (.own h)

omit [Host] in
/-- With one. -/
theorem RB.wf1 [Kraken.Labels] (P : c.Pre) {st : MachineData} (B : RB c σ1 h1 s1 tb1 st.dmem)
    {ret : BitVec 64} {ro : List Nat} {b : BitVec 64} {n : Nat} (h : Off c.E c.F c.sa st.dmem b n) :
    (renv c.F c.sa st [(b, n)] ro ret).WFRo :=
  renv_wf (B.base P) (by simp) fun e he ↦ by rw [List.mem_singleton.1 he]; exact h

omit [Host] in
/-- `bodyS`'s state with nothing more. -/
theorem Rg.match0 [Kraken.Labels] {st : MachineData} (R : Rg c x st) {ret : BitVec 64} :
    Match (renv c.F c.sa st [] [] ret) (bodyS [] []) st :=
  match_body trivial R.rsp R.r12 trivial trivial

omit [Host] in
/-- `atS`'s state: region 2 at the register `r`. -/
theorem Rg.matchAt [Kraken.Labels] {st : MachineData} (R : Rg c x st) {ret : BitVec 64}
    {ro : List Nat} {n : Nat} {r : Reg64} {b : BitVec 64} (hr : reg st r = b) :
    Match (renv c.F c.sa st [(b, n)] ro ret) (atS ro n r) st := by
  refine match_body ⟨rfl, trivial⟩ R.rsp R.r12 ⟨?_, trivial⟩ trivial
  show reg st r = (renv c.F c.sa st [(b, n)] ro ret).base 2 + BitVec.ofInt 64 0
  rw [renv_base2, ofInt0]; exact hr

omit [Host] in
/-- A byte of the callee's return address and the locals is below the pushes. -/
theorem RCtx.Pre.loc_low [Kraken.Labels] (P : c.Pre) {o n : Nat} (ho : o < 48) (h : o + n ≤ 48)
    {p : BitVec 64} (hp : InRange (c.F + BitVec.ofNat 64 o) n p) : c.Low p := by
  have := P.S_le; have := P.top; have hF := P.F_toNat
  rw [inR_iff (N := 48) (by unfold NoWrap; omega) ho h, hF] at hp
  rw [P.low_iff]; omega

omit [Host] in
/-- **The body's locals written**: the same machine. -/
theorem RB.locals [Kraken.Labels] {d d2 : DataMem} (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d)
    (hk : Kept d d2) (hw : SameOutside d d2 c.Low) : RB c σ1 h1 s1 tb1 d2 :=
  B.write P hk hw (fun _ h ↦ .inr h) rfl (fun _ h ↦ h)
    (B.on.held.agree hk fun p hp ↦ hw p fun h ↦ notFoot B.on (P.low_stack h) hp) rfl (.refl _)

/-- **The call of `Segment::over`**, on the cell `x`, from the body's machine `s1`. -/
theorem over_call {env : Env} {i : Nat} (P : c.Pre) (hO : OverE c.E c.rt c.S) {st : MachineState}
    (B : RB c σ1 h1 s1 tb1 st.data.dmem) (hrsp : rspOf st.data = c.F)
    (hrdi : reg st.data .rdi = c.sa) (hrsi : reg st.data .rsi = BitVec.ofNat 64 x.toNat)
    (hdf : st.data.df = false) (hpc : Stop.Ok env k st (.call overLabel i))
    {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, OverRet c x (s1.over x.toNat).2 (s1.over x.toNat).1 st.data
        st2.data →
      st2.pc = Host.addrOf (k + i) → Eventually c.E.tr R st2)
    (hstop : ∀ st', c.E.Stp st' → R st') : Eventually c.E.tr R st := by
  have hrsi1 : u32Arg st.data .rsi = x.toNat := by
    show ((reg st.data .rsi).setWidth 32).toNat = _
    rw [hrsi, BitVec.toNat_setWidth]
    exact ofNat_low32 x
  have hw : SameOutside st.data.dmem st.data.dmem (InRange c.F 8) := fun _ _ ↦ rfl
  have hpre := B.callPre P hrsp hdf (Kept.refl _) hw
  have hS := hO σ1 h1 s1 c.pg c.pgt c.ga c.n c.gh tb1
  refine call_in (env := env)
    (Q := fun m m' ↦ SegCallPost c.rt c.S σ1 (reg m .rdi) h1 s1 c.pg c.pgt c.ga c.n c.gh tb1
      (s1.over (u32Arg m .rsi)).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) (s1.over (u32Arg m .rsi)).1) m m')
    hpc (fun m hm ↦ hS m hm) (by rw [hrdi]; exact ⟨hpre, B.segIn P hrsp⟩) (fun st2 hpc2 hrsp2 hpost ↦ ?_)
    fun st' h' ↦ .done _ (hstop st' h')
  rw [hrdi, hrsi1] at hpost
  obtain ⟨σ2, h2, tb2, B2, ⟨j, hj, hfj, hkj, hrax2, hcell2⟩, hsv, hloc⟩ :=
    B.ofCall P hrsp (Kept.refl _) hw hpost (SegMem.over_ranges s1 x.toNat)
  exact cont st2 ⟨σ2, h2, tb2, j, B2, hj, hfj, hkj, hrax2, hcell2, fun r hr ↦ hsv r hr, hloc,
    hpost.1, by rw [hrsp2, hrsp]⟩ hpc2

/-! ## The entry -/

/-- **The entry**: `used` raised for `x`, the saved registers pushed. -/
theorem entry_stage (hE : c.E.Ok) (hp : Placed SegmentClosure17.code k) (P : c.Pre)
    (hx : x.toNat = u32Arg c.m0 .r8) :
    Eventually c.E.tr (At17 c k x) ⟨c.m0, Host.addrOf (k + 0)⟩ := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have O := P.on
  have H := O.held
  have hself : (c.sa, segBytes) ∈ segRegions c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g :=
    List.mem_cons_self
  have hnw : NoWrap c.sa segBytes := H.disj.1 _ hself
  have hstk : ∀ {p}, scratchRet c.m0 (c.S + 96) p → (c.m0.dmem.get? p).isSome := fun hp' ↦
    mapped_byte O.rt.1.2.2 hp'
  have hbase : Base c.E c.F c.sa c.m0.dmem := by
    refine ⟨fun i hi ↦ hstk (P.frame_stack hi), by unfold NoWrap fr; omega,
      H.mapped _ List.mem_cons_self, hnw, ?_, P.ownE⟩
    have := O.stack _ hself
    unfold Apart at this ⊢
    unfold fr
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hT] at this
    dsimp only [segBytes] at this
    omega
  let env := renv c.F c.sa c.m0 [] []
  have hwf : env.WFRo := renv_wf hbase (by simp) (by simp)
  have hin : OIn c.E env := renv_in hbase .nil
  have hm : Match env entS c.m0 :=
    match_ofMachine_ro (m := c.m0) (regions := [(c.F, fr), (c.sa, 272)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := []) (sregions := [fr, 272])
      (known := [(.rsp, .ptr 0 96), (.rsi, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := [])
      (by simp [RegionsOk]) ⟨c.R_eq, by
        show reg c.m0 .rsi = env.base 1 + BitVec.ofInt 64 0
        rw [renv_base1, ofInt0], trivial⟩ trivial trivial trivial
  refine walk_exp (st := ⟨c.m0, Host.addrOf (k + 0)⟩) hE hp ent_walk hwf hin
    (by simp [entE, AllOf, Stop.RetOk]) rfl hm ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O1 := OkAt.of hm1 hS
  have hk1 : Kept c.m0.dmem st1.data.dmem := hm1.kept_ro hwf
  have hr0 : env.regions[0]? = some (c.F, fr) := rfl
  have hr1 : env.regions[1]? = some (c.sa, 272) := rfl
  -- What the leaf writes: `used` and the six slots.
  let X : BitVec 64 → Prop := fun p ↦ InRange (c.sa + 248#64) 8 p ∨
    (c.F.toNat + 48 ≤ p.toNat ∧ p.toNat < c.F.toNat + 96)
  have hslot : ∀ o, 48 ≤ o → o + 8 ≤ 96 → ∀ p, InRange (c.F + BitVec.ofNat 64 o) 8 p → X p :=
    fun o h1 h2 p hp' ↦ by
      rw [inR_iff (N := 96) (by unfold NoWrap; omega) (by omega) h2] at hp'
      exact .inr (by omega)
  have hw1 : SameOutside c.m0.dmem st1.data.dmem X := leaf_outside hwf hm1 O1.mem
    ⟨⟨c.sa, 272, rfl, fun _ hp' ↦ .inl hp'⟩,
      ⟨c.F, fr, rfl, hslot 48 (by decide) (by decide)⟩,
      ⟨c.F, fr, rfl, hslot 56 (by decide) (by decide)⟩,
      ⟨c.F, fr, rfl, hslot 64 (by decide) (by decide)⟩,
      ⟨c.F, fr, rfl, hslot 72 (by decide) (by decide)⟩,
      ⟨c.F, fr, rfl, hslot 80 (by decide) (by decide)⟩,
      ⟨c.F, fr, rfl, hslot 88 (by decide) (by decide)⟩,
      trivial⟩
  have hstkX : ∀ p, c.F.toNat + 48 ≤ p.toNat ∧ p.toNat < c.F.toNat + 96 →
      scratchRet c.m0 (c.S + 96) p ∧ scratch c.m0 (c.S + 96) p := fun p hp' ↦ by
    rw [P.stack_iff, ProverX64V3Clmul.KeccakGkr.scratch_iff hT]
    show _ ∧ c.R.toNat - _ ≤ _ ∧ _ < c.R.toNat
    omega
  have h248 : ∀ p, InRange (c.sa + 248#64) 8 p → InRange c.sa segBytes p := fun p hp' ↦
    ProverX64V3Clmul.Execute.SegWalk.inRange_of_off hnw (o := 248) (by decide) hp'
  have hXs : ∀ p, X p → SegW c.sa c.h c.s.seg c.pg c.n p ∨ scratch c.m0 (c.S + 96) p := fun p hp' ↦
    hp'.elim (fun h' ↦ .inl (.inl (h248 p h'))) fun h' ↦ .inr (hstkX p h').2
  -- `used`.
  have hsc := Scalars.of_full H.full
  have hult : c.s.seg.used < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hsc.used) (by norm_num)
  have hr8 : (env.regs .r8).toNat % 2 ^ 32 = x.toNat := by
    rw [hx]; exact low32_reg _
  have hxl := x.toNat_lt
  have hmax := eval_maxS (env := env) (eval_t32 hr8) (LoopEnv.load_of_wordAt renv_base1 hsc.used) hult
  have hu : WordAt st1.data.dmem (c.sa + 248#64) 8 (max c.s.seg.used (x.toNat + 1)) :=
    word_of_write hm1 hr1 (o := 248) (n := 8) (by decide) (v := maxS (t32 .r8))
      (fun j hj ↦ by rw [O1.mem]; exact findWrite_head hj) hmax (by show _ < 2 ^ 64; omega)
  have hH1 : SegHeld c.σ st1.data.dmem c.sa c.h (c.s.ensure x.toNat) c.pg c.pgt c.ga c.n c.gh
      c.tb := H.ensure hk1 (fun p hf hn ↦ hw1 p fun h' ↦ h'.elim hn fun h' ↦
        notFoot O (hstkX p h').1 hf) hu
  have hown : ∀ p, X p → ¬ c.σ.own p := fun p hp' ↦ hp'.elim
    (fun h' ↦ H.notOwned p ⟨_, hself, h248 p h'⟩) fun h' ↦ O.rt.2.2.2.1 p (hstkX p h').1
  have hstep : c.Run (scratch c.m0 (c.S + 96)) c.σ c.h c.s c.tb c.σ c.h (c.s.ensure x.toNat) c.tb
      c.m0 (c.up st1.data.dmem) :=
    SegStep.of_writes (m := c.m0) (m' := c.up st1.data.dmem) O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1
      H.live hk1 hw1 hXs hown
      (fun l hl i hi hp' ↦ hp'.elim (fun h' ↦ H.got _ hself l hl i hi (h248 _ h'))
        fun h' ↦ O.rt.2.2.2.2.2 l hl i hi (hstkX _ h').1) hH1 rfl
      fun p hp' ↦ hp'.elim (fun h' ↦ mapped_byte (H.mapped _ List.mem_cons_self) (h248 p h'))
        fun h' ↦ hstk (hstkX p h').1
  have ptr1 : (Sym.ptr 1 0).eval env = c.sa := by
    show env.base 1 + BitVec.ofInt 64 0 = _
    rw [renv_base1, ofInt0]
  refine .done _ ⟨⟨hstep, O.of_step hstep rfl P.call.df fun p hp' ↦ P.stack_ro ?_, fun y' hy' ↦ ?_,
    fun i hi ↦ ?_, SegMem.ensure_ranges _ _⟩, ⟨by rw [O1.rsp, renv_base0]; rfl,
      (O1.rv (.r12, .ptr 1 0) (by simp)).trans ptr1,
      O1.rv (.rbx, .reg .rdi) (by simp), (O1.rv (.rbp, t32 .r8) (by simp)).trans (eval_t32 hr8),
      hm1.df.trans P.call.df⟩, (O1.rv (.rsi, .ptr 1 0) (by simp)).trans ptr1, ?_,
    (O1.rv (.r13, t32 .r8) (by simp)).trans (eval_t32 hr8), ?_, ?_, hpc1⟩
  · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff hT] at hp'
    rw [P.stack_iff]
    change c.R.toNat - _ ≤ _ ∧ _ < c.R.toNat at hp'
    omega
  · -- A saved register's slot.
    have sl : ∀ (o : Nat) (r : Reg64), o + 8 ≤ fr →
        (∀ j < 8, findWrite 0 (o + j) S.mem = some (.reg r, j)) →
        WordAt st1.data.dmem (c.F + BitVec.ofNat 64 o) 8 (reg c.m0 r).toNat := fun o r h1' h2' ↦
      word_of_write hm1 hr0 h1' h2' rfl (reg c.m0 r).isLt
    simp only [RCtx.saved, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rw [O1.mem] at sl
    rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact sl _ _ (by decide) (by intro j hj; interval_cases j <;> rfl)
  · -- The return address.
    refine hw1 _ fun h' ↦ ?_
    have e : (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := toNat_add_of_lt (by omega)
    rcases h' with h' | h'
    · refine notFoot O (p := c.R + BitVec.ofNat 64 i) (by rw [P.stack_iff, e]; omega)
        (.inl ⟨_, hself, h248 _ h'⟩)
    · rw [e] at h'; omega
  · rw [O1.ks .r8 (by simp)]; exact hr8
  · refine (O1.rv (.r14, .bin .add .W64 (t32 .r8) (.lit 1)) (by simp)).trans ?_
    show BinOp.apply .add .W64 ((t32 .r8).eval env) (BitVec.ofNat 64 1) = _
    rw [eval_t32 hr8]; exact add1_64 _
  · refine (O1.rv (.r10, maxS (t32 .r8)) (by simp)).trans ?_
    exact (toNat_ofNat_toNat _).symm.trans (congrArg (BitVec.ofNat 64) hmax)

/-! ## The slot -/

/-- `x`'s page. -/
theorem eval_pgNo {env : Env} (h : env.regs .r13 = BitVec.ofNat 64 x.toNat) :
    pgNo.eval env = BitVec.ofNat 64 (x.toNat / 65536) := by
  show BinOp.apply .shr .W32 ((t32 .r13).eval env) (BitVec.ofNat 64 16) = _
  rw [eval_t32 (x := x) (by rw [h]; exact ofNat_low32 x), shr16_eq x.toNat_lt]

/-- `x`'s offset in its page. -/
theorem eval_pgOff {env : Env} (h : env.regs .r13 = BitVec.ofNat 64 x.toNat) :
    pgOff.eval env = BitVec.ofNat 64 (32 * (x.toNat % 65536)) := by
  show BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (env.regs .r13)) (BitVec.ofNat 64 5) = _
  rw [h, off32_eq]

/-- Past the pages. -/
theorem eval_zPg {env : Env} {n : Nat} (h : env.regs .r13 = BitVec.ofNat 64 x.toNat)
    (h80 : env.load 1 80 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    zPg.eval env = !decide (x.toNat / 65536 < n) := by
  have hx := x.toNat_lt
  show (!CmpOp.apply .ult .W64 (pgNo.eval env) (env.load 1 80 8)) = _
  rw [eval_pgNo h, h80, LoopEnv.ult_eval (by omega) hn]

/-- **An own cell**: its page's pointer gives its address. -/
theorem page_stage (hE : c.E.Ok) (hp : Placed SegmentClosure17.code k) (P : c.Pre) (st : MachineState)
    (B : RB c σ1 h1 s1 tb1 st.data.dmem) (R : Rg c x st.data)
    (hr13 : reg st.data .r13 = BitVec.ofNat 64 x.toNat)
    (hr10 : reg st.data .r10 = BitVec.ofNat 64 s1.seg.used)
    (hr9 : reg st.data .r9 = BitVec.ofNat 64 c.s.seg.own.1.1)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 c.s.seg.own.1.2)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 (x.toNat / 65536)) (hr8 : reg st.data .r8 = c.pgt)
    (hrax : reg st.data .rax = BitVec.ofNat 64 (32 * (x.toNat % 65536)))
    (hown : s1.own x.toNat = true) (hpage : x.toNat / 65536 < c.n)
    (hpc : st.pc = Host.addrOf (k + 37)) :
    Eventually c.E.tr (At53 c k x s1 (s1.mem.cells x.toNat)) st := by
  have H := B.on.held
  set i := x.toNat / 65536 with hi
  have hxn : x.toNat < pageCells * c.n := by show x.toNat < 65536 * c.n; omega
  have hpt : (c.pgt, 8 * c.n) ∈ (segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g).tail := by
    simp [segRegions]
  have hpm : (c.pg i, cellBytes * pageCells) ∈
      (segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g).tail := by
    simp only [segRegions, List.cons_append, List.tail_cons, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inl (.inl (List.mem_map.2 ⟨i, List.mem_range.2 hpage, rfl⟩))))
  set q := c.pgt + BitVec.ofNat 64 (8 * i) with hq
  let env := renv c.F c.sa st.data [(q, 8)] [2]
  have hoffq := B.off P hpt (o := 8 * i) (k := 8) (by show 8 * i + 8 ≤ 8 * c.n; omega) (Nat.succ_pos 7)
    fun j hj ↦ P.acc.seg.pgt _ _ (inRange_of_off (B.on.held.disj.1 _ (List.mem_of_mem_tail hpt)) (o := 8 * i) (k := 8)
      (by show 8 * i + 8 ≤ 8 * c.n; omega) (inRange_off0 hj))
  have hwf : env.WFRo := B.wf1 P hoffq
  have hin : OIn c.E env := B.in1 P hoffq
  have hb2 : env.base 2 = q := renv_base2
  have hm : Match env slotS st.data := by
    refine match_body ⟨rfl, trivial⟩ R.rsp R.r12 trivial ⟨?_, trivial⟩
    dsimp only
    rw [eval_mkAdd64, eval_mkBin, ofInt0, hb2]
    show reg st.data .r8 + BinOp.apply .mul .W64 (reg st.data .rdi) (BitVec.ofNat 64 8) = _
    rw [hr8, hrdi, mul8_eq]
  refine walk_exp hE hp slot_walk hwf hin (by simp [slotE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  obtain ⟨R1, O⟩ := R.leaf hm1 hS
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
  have hrax1 : reg st1.data .rax = cellAddr c.pg x.toNat := by
    refine (O.rv (.rax, .bin .add .W64 (.load 2 0 8) (.reg .rax)) (by simp)).trans ?_
    show BinOp.apply .add .W64 ((Sym.load 2 0 8).eval env) (reg st.data .rax) = _
    have hl : (Sym.load 2 0 8).eval env = c.pg i := (load_eval (v := (c.pg i).toNat) (by
      rw [hb2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact H.page i hpage)).trans (toNat_ofNat_toNat _)
    rw [hl, hrax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hca : cellAddr c.pg x.toNat = c.pg i + BitVec.ofNat 64 (32 * (x.toNat % 65536)) := rfl
  have hr : segReads s1.seg x.toNat = true := by
    show (segOwn s1.seg x.toNat || _) = true
    rw [show segOwn s1.seg x.toNat = s1.own x.toNat from rfl, hown]; rfl
  refine .done _ ⟨σ1, h1, tb1, hd ▸ B, R1, ?_, ?_, (O.ks .r13 (by simp)).trans hr13,
    (O.ks .r10 (by simp)).trans hr10, (O.ks .r9 (by simp)).trans hr9,
    (O.ks .rsi (by simp)).trans hrsi, hpc1⟩
  · rw [hrax1, hd]; exact H.cells _ hxn hr
  · rw [hrax1, hd, hca]
    exact B.off P hpm (by show 32 * (x.toNat % 65536) + 32 ≤ 32 * 65536; omega) (by decide)
      fun j hj ↦ (B.cellE P hxn hown _ (hca ▸ inRange_off0 hj)).1

omit [Host] in
/-- **A bucket's cell** is a region apart from the frame and the segment. -/
theorem RB.bucketOff [Kraken.Labels] {d : DataMem} (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) {j : Nat}
    (hj : j ≤ h1.x.over.mask) (hf : (h1.x.over.ctrl j).toNat < 0x80) :
    Off c.E c.F c.sa d (bucketAt h1.x.overCtrl j + 8#64) 32 := by
  obtain ⟨b, hb, o, hle, hbo⟩ := B.on.held.overCell_at hj hf
  rw [hbo]
  exact B.off P (by simp [segRegions, hb]) hle (by decide) fun i hi ↦ (B.blockE P hb
    (inRange_of_off (B.on.held.disj.1 b (mem_segRegions hb)) hle (inRange_off0 hi))).1

/-- **A cell not the segment's own**: `Segment::over`. -/
theorem over_stage (hE : c.E.Ok) (hp : Placed SegmentClosure17.code k) (P : c.Pre) (hO : OverE c.E c.rt c.S)
    (st : MachineState) (B : RB c σ1 h1 s1 tb1 st.data.dmem) (R : Rg c x st.data)
    (hr13 : reg st.data .r13 = BitVec.ofNat 64 x.toNat)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 (x.toNat + 1)) (hu : x.toNat + 1 ≤ s1.seg.used)
    (hpc : st.pc = Host.addrOf (k + 40)) :
    Eventually c.E.tr (fun st' ↦
      At53 c k x (s1.over x.toNat).2 (s1.over x.toNat).1 st' ∨ c.E.Stp st') st := by
  have hwf := B.wf0 P (ret := (Host.addrOf (k + 45)).toBitVec)
  have hin := B.in0 P (ret := (Host.addrOf (k + 45)).toBitVec)
  have hxl := x.toNat_lt
  refine walk_exp hE hp ovc_walk hwf hin ⟨rfl, trivial⟩ hpc R.match0 ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, O⟩ := R.call hm1 hS
  have B1 := B.locals P (hm1.kept_ro hwf) (leaf_outside hwf hm1 O.mem
    ⟨⟨c.F, fr, rfl, fun _ h' ↦ P.loc_low (o := 0) (by decide) (by decide) h'⟩,
      ⟨c.F, fr, rfl, fun _ h' ↦ P.loc_low (o := 16) (by decide) (by decide) h'⟩, trivial⟩)
  have hrdi : reg st1.data .rdi = c.sa := by
    refine (O.rv (.rdi, .ptr 1 0) (by simp)).trans ?_
    show (renv c.F c.sa st.data [] [] _).base 1 + BitVec.ofInt 64 0 = _
    rw [renv_base1, ofInt0]
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 x.toNat :=
    (O.rv (.rsi, t32 .rbp) (by simp)).trans (eval_t32 (by
      show (reg st.data .rbp).toNat % _ = _
      rw [R.rbp]; exact ofNat_low32 x))
  refine over_call P hO B1 r1 hrdi hrsi r5 hpc1 (fun st2 h2 hpc2 ↦ ?_) fun _ ↦ .inr
  obtain ⟨σ2, h2, tb2, j, B2, hj, hfj, hkj, hrax2, hcell2, hsv, hloc, hdf2, hrsp2⟩ := h2
  have R2 : Rg c x st2.data := ⟨hrsp2, (hsv _ rfl).trans r2, (hsv _ rfl).trans r3,
    (hsv _ rfl).trans r4, hdf2⟩
  have hwf2 := B2.wf0 P (ret := 0)
  have hin2 := B2.in0 P (ret := 0)
  refine walk_exp hE hp ovr_walk hwf2 hin2 (by simp [ovrE, AllOf, Stop.RetOk]) hpc2 R2.match0
    ⟨fun S3 hS3 st3 hm3 _ hpc3 ↦ ?_, trivial⟩
  obtain ⟨R3, O3⟩ := R2.leaf hm3 hS3
  have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 O3.mem
  have hrax3 : reg st3.data .rax = reg st2.data .rax := O3.ks .rax (by simp)
  have hown2 := B2.on.held.full.seg.own
  have hsc := Scalars.of_full B2.on.held.full
  have hu2 : (s1.over x.toNat).2.seg.used = s1.seg.used := (over_fields s1 x.toNat).2.2.2.2.1
  have hul : s1.seg.used < 2 ^ 64 := by
    have := LoopEnv.lt_of_wordAt hsc.used
    rw [hu2] at this
    exact lt_of_lt_of_eq this (by norm_num)
  have h13 : reg st3.data .r13 = BitVec.ofNat 64 x.toNat :=
    (O3.ks .r13 (by simp)).trans ((hsv _ rfl).trans ((O.ks .r13 (by simp)).trans hr13))
  have h14 : reg st2.data .r14 = BitVec.ofNat 64 (x.toNat + 1) :=
    (hsv _ rfl).trans ((O.ks .r14 (by simp)).trans hr14)
  refine .done _ (.inl ⟨σ2, h2, tb2, hd ▸ B2, R3, by rw [hrax3, hd]; exact hcell2, ?_, h13, ?_, ?_,
    ?_, hpc3⟩)
  · rw [hrax3, hd, hrax2]; exact B2.bucketOff P hj hfj
  · refine (O3.rv (.r10, maxR) (by simp)).trans ?_
    let env := renv c.F c.sa st2.data [] []
    have hl : env.load 1 248 8 = BitVec.ofNat 64 s1.seg.used := by
      rw [← hu2]; exact LoopEnv.load_of_wordAt renv_base1 hsc.used
    show (if (!CmpOp.apply .ult .W64 (reg st2.data .r14) (env.load 1 248 8) &&
        !CmpOp.apply .eq .W64 (reg st2.data .r14) (env.load 1 248 8)) = true then reg st2.data .r14
      else env.load 1 248 8) = _
    rw [h14, hl, LoopEnv.ult_eval (by omega) hul, LoopEnv.eq_eval (by omega) hul, hu2]
    refine ite_eq_right fun h' ↦ ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h'
    omega
  · refine (O3.rv (.r9, .load 1 224 4) (by simp)).trans ?_
    have := LoopEnv.load_of_wordAt (env := renv c.F c.sa st2.data [] []) renv_base1 hown2.1
    rw [B2.own] at this; exact this
  · refine (O3.rv (.rsi, .load 1 228 4) (by simp)).trans ?_
    have := LoopEnv.load_of_wordAt (env := renv c.F c.sa st2.data [] []) renv_base1 hown2.2.1
    rw [B2.own] at this; exact this

/-- **`slot` of `x`**: from the ownership test to the cell at RAX. -/
theorem slot_stage (hE : c.E.Ok) (hp : Placed SegmentClosure17.code k) (P : c.Pre) (hO : OverE c.E c.rt c.S)
    (st : MachineState) (A : At17 c k x st) :
    Eventually c.E.tr (fun st' ↦ At53 c k x ((c.s.ensure x.toNat).slot x.toNat).2
      ((c.s.ensure x.toNat).slot x.toNat).1 st' ∨ c.E.Stp st') st := by
  obtain ⟨B, R, hrsi, hr8, hr13, hr14, hr10, hpc⟩ := A
  have H := B.on.held
  have hs := H.full.seg
  have hx := x.toNat_lt
  have l11 : c.s.seg.own.1.1 < 2 ^ 32 := lt_of_wordAt4 hs.own.1
  have l12 : c.s.seg.own.1.2 < 2 ^ 32 := lt_of_wordAt4 hs.own.2.1
  have l21 : c.s.seg.own.2.1 < 2 ^ 32 := lt_of_wordAt4 hs.own.2.2.1
  have l22 : c.s.seg.own.2.2 < 2 ^ 32 := lt_of_wordAt4 hs.own.2.2.2
  let env := renv c.F c.sa st.data [] []
  have hwf : env.WFRo := B.wf0 P
  have hin : OIn c.E env := B.in0 P
  have hm : Match env covS st.data := by
    refine match_body trivial R.rsp R.r12 ⟨?_, trivial⟩ trivial
    show reg st.data .rsi = env.base 1 + BitVec.ofInt 64 0
    rw [renv_base1, ofInt0]; exact hrsi
  -- The conditions.
  have w224 : env.load 1 224 4 = BitVec.ofNat 64 c.s.seg.own.1.1 :=
    LoopEnv.load_of_wordAt renv_base1 hs.own.1
  have w228 : env.load 1 228 4 = BitVec.ofNat 64 c.s.seg.own.1.2 :=
    LoopEnv.load_of_wordAt renv_base1 hs.own.2.1
  have w232 : env.load 1 232 4 = BitVec.ofNat 64 c.s.seg.own.2.1 :=
    LoopEnv.load_of_wordAt renv_base1 hs.own.2.2.1
  have w236 : env.load 1 236 4 = BitVec.ofNat 64 c.s.seg.own.2.2 :=
    LoopEnv.load_of_wordAt renv_base1 hs.own.2.2.2
  have w80 : env.load 1 80 8 = BitVec.ofNat 64 c.n :=
    LoopEnv.load_of_wordAt renv_base1 H.full.pages.2
  have hnlt : c.n < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt H.full.pages.2) (by norm_num)
  have hbp : (env.regs .rbp).toNat % 2 ^ 32 = x.toNat := by
    show (reg st.data .rbp).toNat % _ = _
    rw [R.rbp]; exact ofNat_low32 x
  have hr8' : (env.regs .r8).toNat % 2 ^ 32 = x.toNat := hr8
  have eIn1 : zIn1.eval env =
      (decide (c.s.seg.own.1.1 ≤ x.toNat) && decide (x.toNat < c.s.seg.own.1.2)) := by
    have e1 : zLo1.eval env = decide (c.s.seg.own.1.1 ≤ x.toNat) := by
      show (CmpOp.apply .ult .W32 (env.load 1 224 4) (env.regs .r8) ||
        CmpOp.apply .eq .W32 (env.load 1 224 4) (env.regs .r8)) = _
      rw [w224, ult32_l l11, eq32_l l11, hr8', Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    have e2 : zHi1.eval env = decide (x.toNat < c.s.seg.own.1.2) := by
      show CmpOp.apply .ult .W32 (env.regs .r8) (env.load 1 228 4) = _
      rw [w228, ult32_r l12, hr8']
    rw [← e1, ← e2]
    exact ownT_apply _ _ _ _
  have eLo2 : zLo2.eval env = decide (x.toNat < c.s.seg.own.2.1) := by
    show ((!CmpOp.apply .ult .W32 (env.load 1 232 4) (env.regs .rbp)) &&
      !CmpOp.apply .eq .W32 (env.load 1 232 4) (env.regs .rbp)) = _
    rw [w232, below32 l21, hbp]
  have eHi2 : zHi2.eval env = decide (c.s.seg.own.2.2 ≤ x.toNat) := by
    show (!CmpOp.apply .ult .W32 (env.regs .rbp) (env.load 1 236 4)) = _
    rw [w236, past32 l22, hbp]
  have ePg : zPg.eval env = !decide (x.toNat / 65536 < c.n) := eval_zPg hr13 w80 hnlt
  have hiff := own_iff c.s x.toNat
  -- The three ends.
  have ovr : ∀ {cs : List (SBool × Bool)} (S : SState), (overX cs).ok S = true →
      ∀ st1 : MachineState, Match env S st1.data → c.s.own x.toNat = false →
      st1.pc = Host.addrOf (k + 40) → Eventually c.E.tr (fun st' ↦
        At53 c k x ((c.s.ensure x.toNat).slot x.toNat).2 ((c.s.ensure x.toNat).slot x.toNat).1 st' ∨
          c.E.Stp st') st1 := by
    intro cs S hS st1 hm1 ho hpc1
    obtain ⟨R1, O⟩ := R.leaf hm1 hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
    have hsl : (c.s.ensure x.toNat).slot x.toNat = (c.s.ensure x.toNat).over x.toNat := by
      have ho' : (c.s.ensure x.toNat).own x.toNat = false := ho
      simp [SegMem.slot, ho']
    rw [hsl]
    exact over_stage hE hp P hO st1 (hd ▸ B) R1 ((O.ks .r13 (by simp)).trans hr13)
      ((O.ks .r14 (by simp)).trans hr14) (Nat.le_max_right _ _) hpc1
  have pag : ∀ {cs : List (SBool × Bool)} (S : SState), (pageX cs).ok S = true →
      ∀ st1 : MachineState, Match env S st1.data → c.s.own x.toNat = true → zPg.eval env = false →
      st1.pc = Host.addrOf (k + 37) → Eventually c.E.tr (fun st' ↦
        At53 c k x ((c.s.ensure x.toNat).slot x.toNat).2 ((c.s.ensure x.toNat).slot x.toNat).1 st' ∨
          c.E.Stp st') st1 := by
    intro cs S hS st1 hm1 ho hz hpc1
    obtain ⟨R1, O⟩ := R.leaf hm1 hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
    have ho' : (c.s.ensure x.toNat).own x.toNat = true := ho
    have hsl : (c.s.ensure x.toNat).slot x.toNat =
        ((c.s.ensure x.toNat).mem.cells x.toNat, c.s.ensure x.toNat) := by
      simp [SegMem.slot, ho']
    rw [ePg] at hz
    rw [hsl]
    refine (page_stage hE hp P st1 (hd ▸ B) R1 ((O.ks .r13 (by simp)).trans hr13)
      ((O.ks .r10 (by simp)).trans hr10) ((O.rv (.r9, .load 1 224 4) (by simp)).trans w224)
      ((O.rv (.rsi, .load 1 228 4) (by simp)).trans w228)
      ((O.rv (.rdi, pgNo) (by simp)).trans (eval_pgNo hr13)) ?_
      ((O.rv (.rax, pgOff) (by simp)).trans (eval_pgOff hr13)) ho' (by simpa using hz) hpc1).monoR
      fun _ ↦ .inl
    refine (O.rv (.r8, .load 1 72 8) (by simp)).trans ?_
    refine (load_eval (v := c.pgt.toNat) ?_).trans (toNat_ofNat_toNat _)
    rw [renv_base1]; exact H.full.pages.1
  -- The panic past the pages is dead: an own cell is one of the pages'.
  have fal : c.s.own x.toNat = true → zPg.eval env = true → False := fun ho hz ↦ by
    have := P.acc.seg.paged x.toNat ho
    rw [ePg] at hz
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hz
    unfold pageCells at this
    omega
  have b1 : ∀ {p : Prop} [Decidable p], decide p = true → p := fun h ↦ of_decide_eq_true h
  have b0 : ∀ {p : Prop} [Decidable p], decide p = false → ¬ p := fun h ↦ of_decide_eq_false h
  have own0 : ¬ ((c.s.seg.own.1.1 ≤ x.toNat ∧ x.toNat < c.s.seg.own.1.2) ∨
      (c.s.seg.own.2.1 ≤ x.toNat ∧ x.toNat < c.s.seg.own.2.2)) → c.s.own x.toNat = false := fun hn ↦
    Bool.eq_false_iff.2 fun h' ↦ hn (hiff.1 h')
  have in1 : zIn1.eval env = true → c.s.seg.own.1.1 ≤ x.toNat ∧ x.toNat < c.s.seg.own.1.2 :=
    fun h' ↦ by rw [eIn1] at h'; simpa using h'
  have in0 : zIn1.eval env = false → ¬ (c.s.seg.own.1.1 ≤ x.toNat ∧ x.toNat < c.s.seg.own.1.2) :=
    fun h' ↦ by rw [eIn1] at h'; rintro ⟨h1, h2⟩; simp [h1, h2] at h'
  refine walk_exp hE hp cov_walk hwf hin (by simp [covE, overX, failX, pageX, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ (fal (hiff.2 (.inl (in1 hc.2.1))) hc.1).elim, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · obtain ⟨hc1, hc2, -⟩ := hc
    exact pag S hS st1 hm1 (hiff.2 (.inl (in1 hc2))) hc1 hpc1
  · obtain ⟨hc1, hc2, -⟩ := hc
    have c1 := b1 (eLo2.symm.trans hc1); have c2 := in0 hc2
    exact ovr S hS st1 hm1 (own0 (by omega)) hpc1
  · obtain ⟨hc1, hc2, hc3, -⟩ := hc
    have c1 := b1 (eHi2.symm.trans hc1); have c3 := in0 hc3
    exact ovr S hS st1 hm1 (own0 (by omega)) hpc1
  · obtain ⟨hc1, hc2, hc3, -⟩ := hc
    have c2 := b0 (eHi2.symm.trans hc2); have c3 := b0 (eLo2.symm.trans hc3)
    exact (fal (hiff.2 (.inr (by omega))) hc1).elim
  · obtain ⟨hc1, hc2, hc3, hc4, -⟩ := hc
    have c2 := b0 (eHi2.symm.trans hc2); have c3 := b0 (eLo2.symm.trans hc3)
    exact pag S hS st1 hm1 (hiff.2 (.inr (by omega))) hc1 hpc1

end

end ProverX64V3Clmul.Execute.SegWalk.ReadK
