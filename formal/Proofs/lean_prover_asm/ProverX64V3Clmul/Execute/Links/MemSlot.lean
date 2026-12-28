module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.PagesGrow
public import ProverX64V3Clmul.Execute.WalkMem.CellStore
public import ProverX64V3Clmul.Execute.Links.MemBody
public import ProverX64V3Clmul.Execute.Links.MemWalks
public import ProverX64V3Clmul.Execute.Links.SegSlot

/-!
# `Mem::link` (x86-64): the cell covered and marked

A half `(x, y)` before its push: `ensure(x)` inlined, then `x`'s state set to `linked` when it is
`unwritten` (`markM`).

- `cov_stage`: `Mem::grow` called when `x` is not covered (`grow_stageM`), from its run on the `Mem`
  (`MemGrowRun`, which `memGrow_run` proves);
- `cell_stage`: from the page's number to the hash: the page's pointer, the cell in place, its state
  byte tested and set; or the panic of an index past the pages.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.WalkMem.Swap
open ProverX64V3Clmul.Execute.SegRun (pageCells cellAddr cellBytes CellAt)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange inRange_of_off not_both_off)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegWalk.HeapBase (shr16_eq off32_eq mul8_eq)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt not_inRange_of_apart' not_isNone_of_isSome
  scratch_iff)
open ProverX64V3Clmul.Pool.Fixups (load_eval foldC)
open ProverAsm.Model.Execute (Mem Cell CellState)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **Cell `x` marked**: an unwritten cell is linked. -/
def markM (m : Mem GPow) (x : Nat) : Mem GPow :=
  if (m.cells x).state = .unwritten then m.setCell x { m.cells x with state := .linked } else m

/-- **`Mem::grow` as a run on the `Mem`**, each link at most `idx`. -/
def MemGrowRun [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (σ : RtState) (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr),
    SpecOrStop (Kraken.label! memGrowLabel)
      (fun m ↦ MemCallPre0 rt S σ (reg m .rdi) hm x tb m ∧ (reg m .rsi).toNat < 2 ^ 32 ∧
        ∀ c, ∀ p ∈ x.links c, p ≤ (reg m .rsi).toNat)
      (fun m m' ↦ ∃ σ' hm' old new keep, SwapRun rt S σ σ' (reg m .rdi) hm x (growW (reg m .rdi))
          old new keep m m' ∧
        MemFullAt m'.dmem (reg m .rdi) hm' (x.grow (reg m .rsi).toNat) ∧
        (hm'.blocks (x.grow (reg m .rsi).toNat)).Perm (new ++ keep) ∧ hm'.ctrl = hm.ctrl ∧
        hm'.t.mask = hm.t.mask)

/-- **The half's registers before its hash**: `x` in full in RDX, the multiplier in R9 in the second
half. -/
structure MRegs (c : MCtx) (h : MHalf) (x y : UInt32) (m : MachineData) : Prop where
  rsp : rspOf m = c.F + 8#64
  kR : (reg m h.L.kR).toNat % 2 ^ 32 = x.toNat
  yR : (reg m h.L.yR).toNat % 2 ^ 32 = y.toNat
  rdx : reg m .rdx = BitVec.ofNat 64 x.toNat
  r14 : reg m .r14 = c.ma
  r9 : h.k9 = true → reg m .r9 = foldC
  df : m.df = false

/-- **At `i`, on the `Mem` `x1`.** -/
def AtM [Host] (c : MCtx) (h : MHalf) (k i : Nat) (x y : UInt32) (x1 : Mem GPow)
    (st : MachineState) : Prop :=
  ∃ σ1 h1, MB c σ1 h1 x1 st.data.dmem ∧ MRegs c h x y st.data ∧ st.pc = Host.addrOf (k + i)

end

public section

/-- What `wfB` says of a half. -/
theorem MHalf.wf_facts {h : MHalf} (hw : h.wfB = true) :
    (calleeSaved h.L.kR = true ∧ calleeSaved h.L.yR = true) ∧ h.L.sz = 768 ∧ h.L.o = 696 ∧
      h.L.pool = memLinkPoolLabel := by
  simp only [MHalf.wfB, Bool.and_eq_true, List.all_cons, List.all_nil, and_true, beq_iff_eq] at hw
  exact ⟨⟨hw.1.1.1.1, hw.1.1.1.2.1⟩, hw.1.1.2, hw.1.2, hw.2⟩

/-- **The half's registers after a leaf** that keeps them. -/
theorem MRegs.of_leaf [Kraken.Labels] {c : MCtx} {h : MHalf} {x y : UInt32} {st st' : MachineData}
    (R : MRegs c h x y st) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    {vr : List (RegMm × List Sym)} {rv : List (Reg64 × Sym)} {mem : List Write} {S : SState}
    (O : OkAt (lenv c.F c.ma 768 st rs ro ret) true 8 h.ck vr rv mem S st') : MRegs c h x y st' :=
  ⟨by rw [O.rsp, lenv_base0]; rfl, by rw [O.ks _ (by simp [MHalf.ck])]; exact R.kR,
    by rw [O.ks _ (by simp [MHalf.ck])]; exact R.yR,
    (O.ks .rdx (by simp [MHalf.ck])).trans R.rdx, (O.r14 rfl).trans lenv_base1,
    fun h9 ↦ (O.ks .r9 (by simp [MHalf.ck, MHalf.r9s, h9])).trans (R.r9 h9), O.hm.df.trans R.df⟩

section
variable [Kraken.Labels] {c : MCtx} {σ1 σ2 : RtState} {h1 h2 : MemHdrs} {x1 x2 : Mem GPow}
  {d : DataMem} {m1 m2 : MachineData}

/-- **A call from the body**: its return address pushed and nothing else written, it is on the
`Mem` with `S` bytes of stack. -/
theorem MB.callPre (P : c.Pre) (B : MB c σ1 h1 x1 d) (hr : rspOf m1 = c.F) (hdf : m1.df = false)
    (hk : Kept d m1.dmem) (hw : SameOutside d m1.dmem (InRange c.F 8)) :
    MemCallPre0 c.rt c.S σ1 c.ma h1 x1 c.tb m1 := by
  have hT := P.S_le
  exact MemCallPre0.descend (n := c.S) (j := 64) (m := c.up d) B.on hr hdf hk fun p hp ↦
    hw p fun h ↦ hp (inRange_mono h (by decide))

/-- **The callee returned**: its run on the `Mem` is one of the body. -/
theorem MB.ofCall (P : c.Pre) (B : MB c σ1 h1 x1 d) {Wm2 : BitVec 64 → Prop}
    {old new keep : List Region} (hr : rspOf m1 = c.F) (hk : Kept d m1.dmem)
    (hw : SameOutside d m1.dmem (InRange c.F 8))
    (R : SwapRun c.rt c.S σ1 σ2 c.ma h1 x1 Wm2 old new keep m1 m2) (hW : ∀ p, Wm2 p → c.Wm p)
    (hfull : MemFull0 m2.dmem c.ma h2 x2) (hperm : (h2.blocks x2).Perm (new ++ keep))
    (hE : h2.t.mask = 0 → h1.t.mask = 0 ∧ h2.ctrl = h1.ctrl) : MB c σ2 h2 x2 m2.dmem := by
  have hT := P.S_le
  have hF := P.F_toNat
  have hsl : ∀ p, scratch m1 c.S p → c.Low p := fun p hp ↦ by
    rw [scratch_iff (by rw [hr]; omega), hr, hF] at hp
    rw [P.low_iff]; omega
  refine B.next P (SwapRun.rebase (m := c.up d) (m' := c.up m2.dmem) (n := c.S + 64) R hk
    (fun p hp ↦ hw p fun h ↦ hp (P.low_scratch (P.ret_low h)))
    (fun p hp ↦ P.low_scratch (hsl p hp)) rfl (fun _ _ ↦ rfl)
    P.call.df) hW hfull hperm hE fun p hp hl ↦ ?_
  obtain ⟨a1, a2, a3⟩ := B.stk hp
  refine (R.rt.2.2.2.1 p ?_).trans (hw p fun h ↦ hl (P.ret_low h))
  rintro (h | h | (h | ⟨b, hb, h⟩) | h)
  · exact a2 h
  · exact hl (hsl p h)
  · exact a3 ⟨_, List.mem_cons_self, R.wm p h⟩
  · exact a3 ⟨b, List.mem_cons_of_mem _ (R.perm.mem_iff.2 (List.mem_append_left _ hb)), h⟩
  · exact not_isNone_of_isSome (hk p a1) h

end

variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {k : Nat} {c : MCtx} {h : MHalf}
  {x y : UInt32} {x1 : Mem GPow}

/-- `used` as the walks load it. -/
theorem MB.used {σ1 : RtState} {h1 : MemHdrs} {d : DataMem} (B : MB c σ1 h1 x1 d) :
    WordAt d (c.ma + BitVec.ofNat 64 736) 8 x1.used ∧ x1.used < 2 ^ 64 := by
  have hu : WordAt d (c.ma + BitVec.ofNat 64 736) 8 x1.used := B.on.full.mem.used
  exact ⟨hu, lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hu) (by norm_num)⟩

/-- **`Mem::grow`'s call**, `x` not covered. -/
theorem grow_stageM (hp : Placed code k) (W : MHalfWalks code jt h) (P : c.Pre)
    (hg : MemGrowRun c.rt c.S) (hlk : ∀ c', ∀ p ∈ x1.links c', p ≤ x.toNat) (st : MachineState)
    (hA : AtM c h k h.grc x y x1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtM c h k h.bnd x y (x1.grow x.toNat) st' ∨ AtStop st')
      st := by
  obtain ⟨σ1, h1, B, Rg, hpc⟩ := hA
  obtain ⟨⟨csk, csy⟩, -, -, -⟩ := MHalf.wf_facts W.wf
  have hx := x.toNat_lt
  let env := lenv c.F c.ma 768 st.data [] [] (Host.addrOf (k + h.gret)).toBitVec
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (bodyS 768 [] []) st.data := match_body (rs := []) (noSelf := false) trivial
    Rg.rsp (fun _ ↦ Rg.r14) trivial trivial trivial trivial
  refine walk_exp hp W.grc hwf ⟨rfl, trivial⟩ hpc hm ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  obtain ⟨hk1, hw1⟩ := ret_writes hwf (by unfold NoWrap frameBytes; omega) O
  have hrsp1 : rspOf st1.data = c.F := by rw [O.rsp, lenv_base0]; exact ofInt0 _
  have hrdi1 : reg st1.data .rdi = c.ma := by
    rw [O.rv (.rdi, .ptr 1 0) (by simp)]
    show env.base 1 + BitVec.ofInt 64 0 = _
    rw [lenv_base1, ofInt0]
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 x.toNat :=
    (O.rv (.rsi, .reg .rdx) (by simp)).trans Rg.rdx
  have hr15 : reg st1.data .r15 = BitVec.ofNat 64 x.toNat :=
    (O.rv (.r15, .reg .rdx) (by simp)).trans Rg.rdx
  have hr12 : h.k9 = true → reg st1.data .r12 = foldC := fun h9 ↦
    (O.rv (.r12, .reg .r9) (by simp [h9])).trans (Rg.r9 h9)
  have hsiN : (reg st1.data .rsi).toNat = x.toNat := by
    rw [hrsi1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hpre := B.callPre P hrsp1 (hm1.df.trans Rg.df) hk1 hw1
  have hP : MemCallPre0 c.rt c.S σ1 (reg st1.data .rdi) h1 x1 c.tb st1.data ∧
      (reg st1.data .rsi).toNat < 2 ^ 32 ∧ ∀ c', ∀ p ∈ x1.links c', p ≤ (reg st1.data .rsi).toNat :=
    ⟨by rw [hrdi1]; exact hpre, by rw [hsiN]; omega, by rw [hsiN]; exact hlk⟩
  have hS := hg σ1 h1 x1 c.tb
  refine call_leafS (env := env)
    (Q := fun m m' ↦ ∃ σ' hm' old new keep, SwapRun c.rt c.S σ1 σ' (reg m .rdi) h1 x1
        (growW (reg m .rdi)) old new keep m m' ∧
      MemFullAt m'.dmem (reg m .rdi) hm' (x1.grow (reg m .rsi).toNat) ∧
      (hm'.blocks (x1.grow (reg m .rsi).toNat)).Perm (new ++ keep) ∧ hm'.ctrl = h1.ctrl ∧
      hm'.t.mask = h1.t.mask)
    hpc1 (fun m hm ↦ hS m hm) hP (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st' h' ↦ .done _ (.inr h')
  rw [hrdi1, hsiN] at hpost
  obtain ⟨σ2, h2, old, new, keep, R2, hfull, hperm, hctrl, hmask⟩ := hpost
  have B2 := B.ofCall P hrsp1 hk1 hw1 R2 (fun p hp' ↦ hp'.imp_left fun h' ↦
    inRange_mono h' (by decide)) hfull.full0 hperm fun h0 ↦ ⟨hmask ▸ h0, hctrl⟩
  have hsv : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := R2.rt.1.1
  -- Back: `x` again in RDX, the multiplier in R9.
  let env2 := lenv c.F c.ma 768 st2.data [] []
  have hwf2 : env2.WFRo := lenv_wf (B2.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hrsp2' : rspOf st2.data = c.F + 8#64 := by rw [hrsp2, hrsp1]
  have h142 : reg st2.data .r14 = c.ma := (hsv .r14 rfl).trans ((O.r14 rfl).trans lenv_base1)
  have hm2 : Match env2 (bodyS 768 [] []) st2.data := match_body (rs := []) (noSelf := false)
    trivial hrsp2' (fun _ ↦ h142) trivial trivial trivial trivial
  refine walk_exp hp W.gret hwf2 ⟨trivial, trivial⟩ hpc2 hm2 ⟨fun S2 hS2 st3 hm3 _ hpc3 ↦ ?_, trivial⟩
  have O3 := OkAt.of hm3 hS2
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 O3.mem
  have back : ∀ r ∈ [h.L.kR, h.L.yR], calleeSaved r = true →
      reg st3.data r = reg st.data r := fun r hr hcs ↦
    (O3.ks r hr).trans ((hsv r hcs).trans (O.ks r hr))
  refine .done _ (.inl ⟨σ2, h2, hd3 ▸ B2, ⟨by rw [O3.rsp, lenv_base0]; rfl, ?_, ?_, ?_,
    (O3.r14 rfl).trans lenv_base1, fun h9 ↦ ?_, hm3.df.trans R2.df⟩, hpc3⟩)
  · rw [back _ (by simp) csk]; exact Rg.kR
  · rw [back _ (by simp) csy]; exact Rg.yR
  · exact (O3.rv (.rdx, .reg .r15) (by simp)).trans ((hsv .r15 rfl).trans hr15)
  · exact (O3.rv (.r9, .reg .r12) (by simp [h9])).trans ((hsv .r12 rfl).trans (hr12 h9))

/-- **`x` covered**: `used` compared, `Mem::grow` called when it is at most `x`. -/
theorem cov_stage (hp : Placed code k) (W : MHalfWalks code jt h) (P : c.Pre)
    (hg : MemGrowRun c.rt c.S)
    (hlk : x1.used ≤ x.toNat → ∀ c', ∀ p ∈ x1.links c', p ≤ x.toNat) (st : MachineState)
    (hdi : h.ent = true → reg st.data .rdi = c.ma) (hA : AtM c h k h.cov x y x1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtM c h k h.bnd x y (x1.ensure x.toNat) st' ∨
      AtStop st') st := by
  obtain ⟨σ1, h1, B, Rg, hpc⟩ := hA
  have hx := x.toNat_lt
  let env := lenv c.F c.ma 768 st.data [] []
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env h.covS st.data := by
    refine match_body (rs := []) (noSelf := false) trivial Rg.rsp (fun _ ↦ Rg.r14) ?_ trivial
      trivial trivial
    split
    · rename_i he
      refine ⟨?_, trivial⟩
      show reg st.data .rdi = env.base 1 + BitVec.ofInt 64 0
      rw [lenv_base1, ofInt0]; exact hdi he
    · trivial
  obtain ⟨hu, hult⟩ := B.used
  have hz : MHalf.zUs.eval env = decide (x1.used ≤ x.toNat) := by
    have hl : env.load 1 736 8 = BitVec.ofNat 64 x1.used := LoopEnv.load_of_wordAt lenv_base1 hu
    have hr : env.regs .rdx = BitVec.ofNat 64 x.toNat := Rg.rdx
    show (CmpOp.apply .ult .W64 (env.load 1 736 8) (env.regs .rdx) ||
      CmpOp.apply .eq .W64 (env.load 1 736 8) (env.regs .rdx)) = _
    rw [hl, hr, LoopEnv.ult_eval hult (by omega), LoopEnv.eq_eval hult (by omega), Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  refine walk_exp hp W.cov hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · have O := OkAt.of hm1 hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
    have hle : x1.used ≤ x.toNat := by
      have h' : MHalf.zUs.eval env = true := hc.1
      rw [hz] at h'; exact of_decide_eq_true h'
    rw [show x1.ensure x.toNat = x1.grow x.toNat from ite_eq_left hle]
    exact grow_stageM hp W P hg (hlk hle) st1 ⟨σ1, h1, hd ▸ B, Rg.of_leaf O, hpc1⟩
  · have O := OkAt.of hm1 hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
    have hle : ¬ x1.used ≤ x.toNat := by
      have h' : MHalf.zUs.eval env = false := hc.1
      rw [hz] at h'; exact of_decide_eq_false h'
    rw [show x1.ensure x.toNat = x1 from ite_eq_right hle]
    exact .done _ (.inl ⟨σ1, h1, hd ▸ B, Rg.of_leaf O, hpc1⟩)

/-! ## The cell -/

/-- **A cell set in place**: memory changed only in its 32 bytes, which hold `v`. -/
theorem MB.setCell {σ1 : RtState} {h1 : MemHdrs} {d d' : DataMem} (P : c.Pre)
    (B : MB c σ1 h1 x1 d) {i : Nat} (hi : i < pageCells * x1.pages) (hk : Kept d d')
    (hw : ∀ p, ¬ InRange (cellAddr h1.pg i) 32 p → d'.get? p = d.get? p) {v : Cell}
    (hv : CellAt d' (cellAddr h1.pg i) v) : MB c σ1 h1 (x1.setCell i v) d' := by
  have O := B.on
  have hj : i / pageCells < x1.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hi
  have hmod := Nat.mod_lt i (show 0 < pageCells by decide)
  have hmp : (h1.pg (i / pageCells), pageBytes) ∈ pageRegs h1.pg x1.pages :=
    List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
  have hmb : (h1.pg (i / pageCells), pageBytes) ∈ h1.blocks x1 := by
    simp only [MemHdrs.blocks, List.mem_append]; tauto
  have hnwb : NoWrap (h1.pg (i / pageCells)) pageBytes := (O.live _ hmb).2.2
  have hpage : ∀ p, InRange (cellAddr h1.pg i) 32 p → InRange (h1.pg (i / pageCells)) pageBytes p :=
    fun p hp ↦ inRange_of_off (o := cellBytes * (i % pageCells)) (k := 32) hnwb (by
      show cellBytes * (i % pageCells) + 32 ≤ cellBytes * pageCells
      unfold cellBytes; omega) hp
  -- A region of the `Mem` apart from the page is kept.
  have hoff : ∀ {r : Region}, NoWrap r.1 r.2 → Apart r.1 r.2 (h1.pg (i / pageCells)) pageBytes →
      AgreeAt d d' r.1 r.2 := fun h1' h2' ↦ AgreeAt.of_inRange fun p hp ↦
    hw p fun h ↦ not_inRange_of_apart' h1' hnwb h2' hp (hpage p h)
  have hdj := O.disj.2
  have hMem : AgreeAt d d' c.ma memBytes :=
    hoff (r := (c.ma, memBytes)) O.noWrap ((List.pairwise_cons.1 hdj).1 _ hmb)
  have hpw := (List.pairwise_cons.1 hdj).2
  unfold MemHdrs.blocks at hpw
  rw [List.pairwise_append, List.pairwise_append, List.pairwise_append, List.pairwise_append,
    List.pairwise_append] at hpw
  obtain ⟨⟨⟨⟨⟨-, hpg, hA⟩, -, hB⟩, -, hC⟩, -, hD⟩, -, hE⟩ := hpw
  have inP : (h1.pg (i / pageCells), pageBytes) ∈ h1.pt.block 8 ++ pageRegs h1.pg x1.pages :=
    List.mem_append_right _ hmp
  have nwB : ∀ {b}, b ∈ h1.blocks x1 → NoWrap b.1 b.2 := fun hb ↦ (O.live _ hb).2.2
  have hfull : MemFull0 d' c.ma h1 (x1.setCell i v) := by
    obtain ⟨hL, hG, hV⟩ := links_agree_of (d' := d') O.full.mem.links O.full.linksGen
      O.full.linkVecs (fun h0 ↦ (O.emptyGroup h0).2.1) (hMem.sub (o := 696) (k := 32) (by decide))
      (fun r hr ↦ by
        unfold ProverAsm.Runtime.HashTable.regions at hr
        split at hr
        · rename_i h0
          rw [List.mem_singleton.1 hr]
          obtain ⟨hcn, -, -, -, hcr⟩ := O.emptyGroup h0
          exact hoff (r := (h1.ctrl, 16)) hcn (hcr _ (List.mem_cons_of_mem _ hmb))
        · exact hoff (nwB (by simp only [MemHdrs.blocks, List.mem_append]; tauto)) (apart_symm
            (hB _ inP r hr)))
      (fun r hr ↦ hoff (nwB (by simp only [MemHdrs.blocks, List.mem_append]; tauto)) (apart_symm
        (hC _ (List.mem_append_left _ inP) r hr)))
    refine O.full.update (cells' := (x1.setCell i v).cells) (SegWalk.AgreeAt.sub0 hMem (by decide))
      (hMem.sub (o := 728) (k := 40) (by decide))
      (fun b hb ↦ hoff (nwB (by simp only [MemHdrs.blocks, List.mem_append]; tauto)) (hA b hb _ hmp))
      (fun b hb ↦ hoff (nwB (by simp only [MemHdrs.blocks, List.mem_append]; tauto)) (apart_symm
        (hD _ (List.mem_append_left _ (List.mem_append_left _ inP)) b hb)))
      (fun b hb ↦ hoff (nwB (by simp only [MemHdrs.blocks, List.mem_append]; tauto)) (apart_symm
        (hE _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ inP))) b hb)))
      (fun j hj' ↦ ?_) (fun j hj' ↦ ?_) hL hG hV
    · show CellAt d' (cellAddr h1.pg j) (if j = i then v else x1.cells j)
      split
      · rename_i e; rw [e]; exact hv
      · rename_i hne
        have hdp : Disjoint (pageRegs h1.pg x1.pages) := ⟨fun b hb ↦ nwB (by
          simp only [MemHdrs.blocks, List.mem_append]; tauto), hpg⟩
        have hcn : ∀ {l}, l < pageCells * x1.pages → NoWrap (cellAddr h1.pg l) 32 := fun {l} hl ↦ by
          have hl' : l / pageCells < x1.pages := by
            rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hl
          have hlm := Nat.mod_lt l (show 0 < pageCells by decide)
          have hn : NoWrap (h1.pg (l / pageCells)) (cellBytes * pageCells) :=
            hdp.1 _ (List.mem_map.2 ⟨_, List.mem_range.2 hl', rfl⟩)
          unfold cellBytes at hn
          unfold NoWrap at hn ⊢
          unfold cellAddr cellBytes
          rw [toNat_add_of_lt (by omega)]
          omega
        refine SegWalk.CellAt.agree (O.full.mem.pages.cell j hj') (AgreeAt.of_inRange fun p hp ↦
          hw p fun h ↦ ?_)
        exact not_inRange_of_apart' (hcn hj') (hcn hi) (cells_apart hdp hj' hi hne) hp h
    · show (if j = i then v else x1.cells j) = _
      rw [ite_eq_right (by rintro rfl; exact absurd hi (Nat.not_lt.2 hj'))]
      exact O.full.fresh j hj'
  have hperm : (h1.blocks x1).Perm ([(h1.pg (i / pageCells), pageBytes)] ++
      (h1.blocks x1).erase (h1.pg (i / pageCells), pageBytes)) := List.perm_cons_erase hmb
  refine B.next P (SwapRun.writes (m := c.up d) (m' := c.up d') O hperm hk (fun p hp ↦ hw p fun h ↦
    hp (.inl ⟨_, List.mem_singleton_self _, hpage p h⟩)) ⟨fun _ _ ↦ rfl, hk⟩ P.call.df)
    (fun _ h ↦ h.elim) hfull hperm (fun h0 ↦ ⟨h0, rfl⟩) fun p hp _ ↦ hw p fun h ↦
      (B.stk hp).2.2 ⟨_, List.mem_cons_of_mem _ hmb, hpage p h⟩

/-- **The cell marked**: its state byte tested and set. -/
theorem mark_stageM (hp : Placed code k) (W : MHalfWalks code jt h) (P : c.Pre)
    (hi : x.toNat < pageCells * x1.pages) {σ1 : RtState} {h1 : MemHdrs} (st : MachineState)
    (B : MB c σ1 h1 x1 st.data.dmem) (Rg : MRegs c h x y st.data)
    (hrcx : reg st.data .rcx = h1.pg (x.toNat / 65536))
    (hrax : reg st.data .rax = BitVec.ofNat 64 (32 * (x.toNat % 65536)))
    (hpc : st.pc = Host.addrOf (k + h.cell)) :
    Eventually (step1 Host.exe) (AtM c h k h.hash x y (markM x1 x.toNat)) st := by
  set A : BitVec 64 := cellAddr h1.pg x.toNat with hA
  have hAe : A = h1.pg (x.toNat / 65536) + BitVec.ofNat 64 (32 * (x.toNat % 65536)) := rfl
  have hj : x.toNat / pageCells < x1.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hi
  have hmb : (h1.pg (x.toNat / 65536), pageBytes) ∈ h1.blocks x1 := by
    have : (h1.pg (x.toNat / 65536), pageBytes) ∈ pageRegs h1.pg x1.pages :=
      List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
    simp only [MemHdrs.blocks, List.mem_append]; tauto
  have hoff : Off c.F c.ma 768 st.data.dmem A 32 := by
    rw [hAe]
    exact B.off P hmb (by show 32 * (x.toNat % 65536) + 32 ≤ 32 * 65536; omega) (Nat.succ_pos 31)
  have hv : CellAt st.data.dmem A (x1.cells x.toNat) := B.on.full.mem.pages.cell _ hi
  let rs : List (BitVec 64 × Nat) := [(A, 32)]
  let env := lenv c.F c.ma 768 st.data rs []
  have hwf : env.WFRo := by
    refine lenv_wf (B.base P) (fun e he ↦ ?_) fun i' hi' _ j hj hne ↦ ?_
    · rw [List.mem_singleton.1 he]; exact hoff
    · have hi2 : i' < 1 := hi'
      have hj2 : j < 1 := hj
      omega
  have hb2 : env.base 2 = A := lenv_base (r := 0) rfl
  have hr2 : env.regions[2]? = some (A, 32) := rfl
  have hm : Match env MHalf.cellMS st.data := by
    refine match_body (rs := rs) (noSelf := false) ⟨rfl, trivial⟩ Rg.rsp (fun _ ↦ Rg.r14) trivial
      ⟨?_, ?_, trivial⟩ trivial trivial
    · dsimp only
      rw [eval_mkAdd64, hb2, ofInt0]
      show reg st.data .rcx + reg st.data .rax = _
      rw [hrcx, hrax]; exact hAe.symm
    · dsimp only
      rw [hb2, ofInt0]
      show BinOp.apply .add .W64 (reg st.data .rax) (reg st.data .rcx) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hrcx, hrax, BitVec.add_comm]; exact hAe.symm
  have hz : Half.zWr.eval env = !decide ((x1.cells x.toNat).state = .unwritten) := eval_zWr hb2 hv
  refine walk_exp hp W.cell hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · -- Not `unwritten`: kept.
    have O := OkAt.of hm1 hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
    have hu : ¬ (x1.cells x.toNat).state = .unwritten := by
      have : Half.zWr.eval env = true := hc.1
      rw [hz] at this; simpa using this
    refine .done _ ⟨σ1, h1, ?_, Rg.of_leaf O, hpc1⟩
    rw [markM, ite_eq_right hu, hd]; exact B
  · -- `unwritten`: linked.
    have O := OkAt.of hm1 hS
    have hu : (x1.cells x.toNat).state = .unwritten := by
      have : Half.zWr.eval env = false := hc.1
      rw [hz] at this; simpa using this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
    have hnw : NoWrap A 32 := hoff.2.1
    have hg28 : ∀ p, ¬ InRange (A + BitVec.ofNat 64 28) 1 p →
        st1.data.dmem.get? p = st.data.dmem.get? p := by
      intro p hp'
      refine hm1.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1', h2'⟩ ↦ hp' ?_
      rw [O.mem, List.mem_singleton] at hw'
      subst hw'
      rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact Links.inRange_add h1' h2'
    have hg1 : ∀ p, ¬ InRange A 32 p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp' ↦
      hg28 p fun h' ↦ hp' (inRange_of_off hnw (by decide) h')
    have hag : ∀ o n, o + n ≤ 28 → AgreeAt st.data.dmem st1.data.dmem (A + BitVec.ofNat 64 o) n :=
      fun o n ho ↦ AgreeAt.of_inRange fun p hp' ↦ hg28 p
        (not_both_off hnw (by omega) (by decide) (.inl (by omega)) hp')
    have hag0 : AgreeAt st.data.dmem st1.data.dmem A 8 := by
      have := hag 0 8 (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have hcell : CellAt st1.data.dmem A { x1.cells x.toNat with state := .linked } :=
      ⟨WordAt.of_agree hv.c0 hag0, WordAt.of_agree hv.c1 (hag 8 8 (by decide)),
        WordAt.of_agree hv.c2 (hag 16 8 (by decide)), WordAt.of_agree hv.count (hag 24 4 (by decide)),
        Links.word_of_write hm1 hr2 (o := 28) (n := 1) (by decide) (v := .lit 1)
          (fun j hj ↦ by rw [O.mem]; exact findWrite_head hj) rfl
          (by show 1 < 256 ^ 1; decide)⟩
    refine .done _ ⟨σ1, h1, ?_, Rg.of_leaf O, hpc1⟩
    rw [markM, ite_eq_left hu]
    exact B.setCell P hi hk1 hg1 hcell

/-- **From the page's number to the hash**: the cell marked, or the panic. -/
theorem cell_stage (hp : Placed MemLink.code k)
    (W : MHalfWalks MemLink.code (jumpTable MemLink.code) h) (P : c.Pre) (st : MachineState)
    (hA : AtM c h k h.bnd x y x1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtM c h k h.hash x y (markM x1 x.toNat) st' ∨
      AtStop st') st := by
  obtain ⟨σ1, h1, B, Rg, hpc⟩ := hA
  have hx := x.toNat_lt
  have hP := B.on.full.mem.pages
  let env := lenv c.F c.ma 768 st.data [] []
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (bodyS 768 [] []) st.data := match_body (rs := []) (noSelf := false) trivial
    Rg.rsp (fun _ ↦ Rg.r14) trivial trivial trivial trivial
  have hrdx : env.regs .rdx = BitVec.ofNat 64 x.toNat := Rg.rdx
  have hno : MHalf.pgNo.eval env = BitVec.ofNat 64 (x.toNat / 65536) := by
    show BinOp.apply .shr .W32 ((t32 .rdx).eval env) (BitVec.ofNat 64 16) = _
    rw [eval_t32 (x := x) (by rw [hrdx]; exact ofNat_low32 x), shr16_eq hx]
  have hlen : WordAt st.data.dmem (c.ma + BitVec.ofNat 64 16) 8 x1.pages := hP.len
  have hplt : x1.pages < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hlen) (by norm_num)
  have hz : MHalf.zPg.eval env = !decide (x.toNat / 65536 < x1.pages) := by
    have hl : env.load 1 16 8 = BitVec.ofNat 64 x1.pages := LoopEnv.load_of_wordAt lenv_base1 hlen
    show (!CmpOp.apply .ult .W64 (MHalf.pgNo.eval env) (env.load 1 16 8)) = _
    rw [hno, hl, LoopEnv.ult_eval (by omega) hplt]
  refine walk_exp hp W.bnd hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · -- Past the pages: the panic.
    have O := OkAt.of hm1 hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
    let env2 := lenv c.F c.ma 768 st1.data [] [] (Host.addrOf (k + 307)).toBitVec
    have hwf2 : env2.WFRo := lenv_wf (hd ▸ B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
    have hm2 : Match env2 (bodyS 768 [] []) st1.data := match_body (rs := []) (noSelf := false)
      trivial (by rw [O.rsp, lenv_base0]; rfl) (fun _ ↦ (O.r14 rfl).trans lenv_base1) trivial
      trivial trivial trivial
    refine walk_exp hp mfail_walk hwf2 ⟨rfl, trivial⟩ hpc1 hm2
      ⟨fun _ _ st2 _ _ hpc2 ↦ .done _ (.inr ⟨boundsCheckLabel, by decide +kernel, hpc2.1⟩), trivial⟩
  have O := OkAt.of hm1 hS
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
  have hpage : x.toNat / 65536 < x1.pages := by
    have h' : MHalf.zPg.eval env = false := hc.1
    rw [hz] at h'; simpa using h'
  have hi : x.toNat < pageCells * x1.pages := by show x.toNat < 65536 * x1.pages; omega
  have Rg1 := Rg.of_leaf O
  have B1 : MB c σ1 h1 x1 st1.data.dmem := hd ▸ B
  have hrax1 : reg st1.data .rax = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 x.toNat) := by
    refine (O.rv (.rax, .un (.zext .W16) .W32 (.reg .rdx)) (by simp)).trans ?_
    show UnOp.apply (.zext .W16) .W32 (env.regs .rdx) = _
    rw [hrdx]
  have hrcx1 : reg st1.data .rcx = h1.pt.ptr := by
    refine (O.rv (.rcx, .load 1 8 8) (by simp)).trans ?_
    refine (load_eval (v := h1.pt.ptr.toNat) ?_).trans (Links.toNat_ofNat_toNat _)
    rw [lenv_base1]; exact hP.hdr.2
  have hrdi1 : reg st1.data .rdi = BitVec.ofNat 64 (x.toNat / 65536) :=
    (O.rv (.rdi, MHalf.pgNo) (by simp)).trans hno
  -- The page's pointer.
  set i := x.toNat / 65536 with hidef
  have hcap : h1.pt.cap ≠ 0 := fun h0 ↦ by
    have := hP.le
    rw [h0] at this
    exact absurd (Nat.lt_of_lt_of_le hpage this) (Nat.not_lt_zero _)
  have hpt : (h1.pt.ptr, 8 * h1.pt.cap.toNat) ∈ h1.blocks x1 := by
    have : (h1.pt.ptr, 8 * h1.pt.cap.toNat) ∈ h1.pt.block 8 := by
      simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]
    simp only [MemHdrs.blocks, List.mem_append]; tauto
  let rs : List (BitVec 64 × Nat) := [(h1.pt.ptr + BitVec.ofNat 64 (8 * i), 8)]
  let env2 := lenv c.F c.ma 768 st1.data rs [2]
  have hwf2 : env2.WFRo := by
    refine lenv_wf (B1.base P) (fun e he ↦ ?_) fun i' hi' _ j hj hne ↦ ?_
    · rw [List.mem_singleton.1 he]
      refine B1.off P hpt ?_ (Nat.succ_pos 7)
      show 8 * i + 8 ≤ 8 * h1.pt.cap.toNat
      have := hP.le
      omega
    · have hi2 : i' < 1 := hi'
      have hj2 : j < 1 := hj
      omega
  have hb2 : env2.base 2 = h1.pt.ptr + BitVec.ofNat 64 (8 * i) := lenv_base (r := 0) rfl
  have hm2 : Match env2 (pageS 768 .rcx .rdi) st1.data := by
    refine match_body (rs := rs) (noSelf := false) ⟨rfl, trivial⟩ Rg1.rsp (fun _ ↦ Rg1.r14) trivial
      ⟨?_, trivial⟩ trivial trivial
    dsimp only
    rw [eval_mkAdd64, eval_mkBin, ofInt0, hb2]
    show reg st1.data .rcx + BinOp.apply .mul .W64 (reg st1.data .rdi) (BitVec.ofNat 64 8) = _
    rw [hrcx1, hrdi1, mul8_eq]
  refine walk_exp hp W.page hwf2 ⟨trivial, trivial⟩ hpc1 hm2 ⟨fun S2 hS2 st2 hm3 _ hpc2 ↦ ?_, trivial⟩
  have O2 := OkAt.of hm3 hS2
  have hd2 : st2.data.dmem = st1.data.dmem := hm3.dmem_eq_ro hwf2 O2.mem
  refine (mark_stageM hp W P hi st2 (hd2 ▸ B1) (Rg1.of_leaf O2) ?_ ?_ hpc2).mono fun _ ↦ .inl
  · refine (O2.rv (.rcx, .load 2 0 8) (by simp)).trans ?_
    refine (load_eval (v := (h1.pg i).toNat) ?_).trans (Links.toNat_ofNat_toNat _)
    have h0 : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
    rw [hb2, h0]
    have := hP.ptr i hpage
    rwa [← hd] at this
  · refine (O2.rv (.rax, .bin .shl .W32 (.reg .rax) (.lit 5)) (by simp)).trans ?_
    show BinOp.apply .shl .W32 (reg st1.data .rax) (BitVec.ofNat 64 5) = _
    rw [hrax1, off32_eq]

end

end ProverX64V3Clmul.Execute.Links
