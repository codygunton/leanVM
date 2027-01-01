module

public import ProverX64V3Clmul.Execute.Links.SegBody
public import ProverX64V3Clmul.Execute.Links.SegWalks
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Cond

/-!
# `Segment::link` (x86-64): the cell marked

A half `(x, y)` before its push: `slot` of `x` inlined, its state set to `linked` when it is
`unwritten` (`markS`).

- `mark_stage`: from the slot's cell at RAX, its state byte tested and set;
- `over_stage`: the call of `Segment::over`, for a cell not the segment's own;
- `page_stage`: the page's pointer, for an own cell;
- `slot_stage`: from the ownership test to the hash, at the machine `markS`, or a stop.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Pool.Fixups (load_eval)
open ProverX64V3Clmul.Execute.SegWalk.HeapBase (below32 past32 ult32_r inRange_iff shr16_eq off32_eq
  mul8_eq lt_of_wordAt4)
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem inRange)

@[expose] public section

/-- **`slot` of `x`, marked**: an unwritten cell is linked. -/
def markS (s : SegMem GPow) (x : Nat) : SegMem GPow :=
  if (s.slot x).1.state = .unwritten then
    (s.slot x).2.setSlot x { (s.slot x).1 with state := .linked }
  else (s.slot x).2

/-- **At the hash**: the body of the machine `s2`, the half's registers, `x` in full in `cR`. -/
def AtHash [Host] (c : SCtx) (h : Half) (k : Nat) (x y : UInt32) (s2 : SegMem GPow)
    (st : MachineState) : Prop :=
  ∃ σ2 h2 tb2, SB c σ2 h2 s2 tb2 st.data.dmem ∧ Body (c.lctx h.L) x y 0 st.data ∧
    reg st.data .r14 = c.sa ∧ reg st.data h.cR = BitVec.ofNat 64 x.toNat ∧
    st.pc = Host.addrOf (k + h.hash)

end

public section

theorem setSlot_own (s : SegMem GPow) (x : Nat) (v : Cell) :
    (s.setSlot x v).seg.own = s.seg.own := by unfold SegMem.setSlot; split <;> rfl

theorem setSlot_g (s : SegMem GPow) (x : Nat) (v : Cell) : (s.setSlot x v).mem.g = s.mem.g := by
  unfold SegMem.setSlot; split <;> rfl

theorem over_own (s : SegMem GPow) (x : Nat) : (s.over x).2.seg.own = s.seg.own :=
  (Arith.Back.over_fields s x).1

/-- An own cell, by its ranges. -/
theorem own_iff (s : SegMem GPow) (x : Nat) : s.own x = true ↔
    (s.seg.own.1.1 ≤ x ∧ x < s.seg.own.1.2) ∨ (s.seg.own.2.1 ≤ x ∧ x < s.seg.own.2.2) := by
  simp only [SegMem.own, ProverX64V3Clmul.Execute.SegWalk.HeapBase.inRange_iff,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- What `wfB` says of a half. -/
theorem Half.wf_facts {h : Half} (hw : h.wfB = true) :
    (calleeSaved h.L.kR = true ∧ calleeSaved h.L.yR = true) ∧ h.L.sz = 272 ∧ h.L.o = 152 ∧
      h.L.pool = linkPoolLabel ∧ h.L.k9 = false := by
  simp only [Half.wfB, Bool.and_eq_true, List.all_cons, List.all_nil, and_true, beq_iff_eq,
    Bool.not_eq_true'] at hw
  exact ⟨⟨hw.1.1.1.1.1, hw.1.1.1.1.2.1⟩, hw.1.1.1.2, hw.1.1.2, hw.1.2, hw.2⟩

section
variable [Kraken.Labels] {env : Env} {x : UInt32}

/-- A register's low 32 bits. -/
theorem eval_t32 {r : Reg64} (h : (env.regs r).toNat % 2 ^ 32 = x.toNat) :
    (t32 r).eval env = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.regs r)).toNat = _
  have := x.toNat_lt
  rw [trunc32_toNat, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Kraken.Labels] in
theorem ofNat_low32 (x : UInt32) : (BitVec.ofNat 64 x.toNat).toNat % 2 ^ 32 = x.toNat := by
  have := x.toNat_lt
  rw [BitVec.toNat_ofNat]; omega

/-- **`used` raised.** -/
theorem eval_maxS {t : Sym} {u : Nat} (ht : t.eval env = BitVec.ofNat 64 x.toNat)
    (hu : env.load 1 248 8 = BitVec.ofNat 64 u) (hlt : u < 2 ^ 64) :
    ((maxS t).eval env).toNat = max u (x.toNat + 1) := by
  have hx := x.toNat_lt
  have h1 : (Sym.bin .add .W64 t (.lit 1)).eval env = BitVec.ofNat 64 (x.toNat + 1) := by
    show BinOp.apply .add .W64 (t.eval env) (BitVec.ofNat 64 1) = _
    rw [ht]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have hc : SBool.eval env (.and
      (.not (.cmp .ult .W64 (.bin .add .W64 t (.lit 1)) (.load 1 248 8)))
      (.not (.cmp .eq .W64 (.bin .add .W64 t (.lit 1)) (.load 1 248 8)))) =
      decide (u < x.toNat + 1) := by
    show ((!CmpOp.apply .ult .W64 ((Sym.bin .add .W64 t (.lit 1)).eval env) (env.load 1 248 8)) &&
      !CmpOp.apply .eq .W64 ((Sym.bin .add .W64 t (.lit 1)).eval env) (env.load 1 248 8)) = _
    rw [h1, hu, LoopEnv.ult_eval (by omega) hlt, LoopEnv.eq_eval (by omega) hlt, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  show (if SBool.eval env _ then (Sym.bin .add .W64 t (.lit 1)).eval env
    else env.load 1 248 8).toNat = _
  rw [hc, h1, hu]
  by_cases h : u < x.toNat + 1
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt]; omega

/-- The state byte's test: not `unwritten`. -/
theorem eval_zWr {A : BitVec 64} {v : Cell} (hb : env.base 2 = A) (h : CellAt env.mem0 A v) :
    Half.zWr.eval env = !decide (v.state = .unwritten) := by
  have hl : (Sym.load 2 28 1).eval env = BitVec.ofNat 64 (stateCode v.state) :=
    load_eval (by rw [hb]; exact h.state)
  show (!CmpOp.apply .eq .W8 ((Sym.load 2 28 1).eval env) (BitVec.ofNat 64 0)) = _
  rw [hl]
  cases v.state <;> decide

/-- `x`'s page. -/
theorem eval_pgNo {h : Half} (hc : env.regs h.cR = BitVec.ofNat 64 x.toNat) :
    h.pgNo.eval env = BitVec.ofNat 64 (x.toNat / 65536) := by
  show BinOp.apply .shr .W32 ((t32 h.cR).eval env) (BitVec.ofNat 64 16) = _
  rw [eval_t32 (x := x) (by rw [hc]; exact ofNat_low32 x), shr16_eq x.toNat_lt]

/-- `x`'s offset in its page. -/
theorem eval_pgOff {h : Half} (hc : env.regs h.cR = BitVec.ofNat 64 x.toNat) :
    h.pgOff.eval env = BitVec.ofNat 64 (32 * (x.toNat % 65536)) := by
  show BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (env.regs h.cR)) (BitVec.ofNat 64 5) = _
  rw [hc, off32_eq]

end

/-- **The half's registers after a leaf** that keeps them. -/
theorem Body.of_leaf [Kraken.Labels] {c : SCtx} {L : Lay} {x y : UInt32} {st st' : MachineData}
    (R : Body (c.lctx L) x y 0 st) (h9 : L.k9 = false) {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {ret : BitVec 64} {s : Bool} {ks : List Reg64} {vr : List (RegMm × List Sym)}
    {rv : List (Reg64 × Sym)} {mem : List Write} {S : SState}
    (O : OkAt (lenv c.F c.sa 272 st rs ro ret) s 8 ks vr rv mem S st') (hk : L.kR ∈ ks)
    (hy : L.yR ∈ ks) : Body (c.lctx L) x y 0 st' :=
  ⟨by rw [O.rsp, lenv_base0]; rfl, by rw [O.ks _ hk]; exact R.kR, by rw [O.ks _ hy]; exact R.yR,
    fun h ↦ absurd (h9.symm.trans h) (by decide), O.hm.df.trans R.df⟩

variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {k : Nat} {c : SCtx} {h : Half}
  {x y : UInt32} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr}

/-- **The cell at RAX marked**: from the slot's cell, its state byte set when it is zero. -/
theorem mark_stage (hp : Placed code k) (hwf0 : h.wfB = true) (P : c.Pre) {i : Nat} {src : Reg64}
    (hw : chk (run code jt segCuts2 i (cellS 272 (.reg .rax))) (h.cellE src) = true)
    {A : BitVec 64} {v : Cell} (st : MachineState) (hrax : reg st.data .rax = A)
    (B : SB c σ1 h1 s1 tb1 st.data.dmem) (Rg : Body (c.lctx h.L) x y 0 st.data)
    (h14 : reg st.data .r14 = c.sa) (hsrc : reg st.data src = BitVec.ofNat 64 x.toNat)
    (hv : CellAt st.data.dmem A v) (hoff : Off c.F c.sa 272 st.data.dmem A 32)
    (hAW : ∀ p, InRange A 32 p → SegW c.sa h1 s1.seg c.pg c.n p)
    (hset : ∀ d', Kept st.data.dmem d' →
      (∀ p, ¬ InRange A 32 p → d'.get? p = st.data.dmem.get? p) →
      CellAt d' A { v with state := .linked } →
      ∃ h2, SegHeld σ1 d' c.sa h2 (s1.setSlot x.toNat { v with state := .linked }) c.pg c.pgt c.ga
        c.n c.gh tb1 ∧ h2.blocks = h1.blocks ∧ emptyCtrls h2 = emptyCtrls h1)
    (hpc : st.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) (AtHash c h k x y (if v.state = .unwritten then
      s1.setSlot x.toNat { v with state := .linked } else s1)) st := by
  obtain ⟨-, -, -, -, h9⟩ := Half.wf_facts hwf0
  let rs : List (BitVec 64 × Nat) := [(A, 32)]
  let env := lenv c.F c.sa 272 st.data rs []
  have hwf : env.WFRo := by
    refine lenv_wf (B.base P) (fun e he ↦ ?_) fun i' hi' _ j hj hne ↦ ?_
    · rw [List.mem_singleton.1 he]; exact hoff
    · have hi2 : i' < 1 := hi'
      have hj2 : j < 1 := hj
      omega
  have hb2 : env.base 2 = A := lenv_base (r := 0) rfl
  have hr2 : env.regions[2]? = some (A, 32) := rfl
  have hm : Match env (cellS 272 (.reg .rax)) st.data := by
    refine match_body (rs := rs) (noSelf := false) ⟨rfl, trivial⟩ Rg.rsp (fun _ ↦ h14) trivial
      ⟨?_, trivial⟩ trivial trivial
    show reg st.data .rax = env.base 2 + BitVec.ofInt 64 0
    rw [hb2, ofInt0]; exact hrax
  have hz : Half.zWr.eval env = !decide (v.state = .unwritten) := eval_zWr hb2 hv
  refine walk_exp hp hw hwf (by simp [Half.cellE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · -- Not `unwritten`: kept.
    have O := OkAt.of hm1 hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
    have hu : ¬ v.state = .unwritten := by
      have : Half.zWr.eval env = true := hc.1
      rw [hz] at this; simpa using this
    refine .done _ ⟨σ1, h1, tb1, ?_, Rg.of_leaf h9 O (by simp) (by simp),
      (O.r14 rfl).trans lenv_base1, (O.rv _ List.mem_cons_self).trans hsrc, hpc1⟩
    rw [ite_eq_right hu, hd]; exact B
  · -- `unwritten`: linked.
    have O := OkAt.of hm1 hS
    have hu : v.state = .unwritten := by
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
      exact inRange_add h1' h2'
    have hg1 : ∀ p, ¬ InRange A 32 p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp' ↦
      hg28 p fun h' ↦ hp' (inRange_part hnw (by decide) h')
    have hag : ∀ o n, o + n ≤ 28 → AgreeAt st.data.dmem st1.data.dmem (A + BitVec.ofNat 64 o) n :=
      fun o n ho ↦ AgreeAt.of_inRange fun p hp' ↦ hg28 p
        (not_both_off hnw (by omega) (by decide) (.inl (by omega)) hp')
    have hag0 : AgreeAt st.data.dmem st1.data.dmem A 8 := by
      have := hag 0 8 (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have hcell : CellAt st1.data.dmem A { v with state := .linked } :=
      ⟨WordAt.of_agree hv.c0 hag0, WordAt.of_agree hv.c1 (hag 8 8 (by decide)),
        WordAt.of_agree hv.c2 (hag 16 8 (by decide)), WordAt.of_agree hv.count (hag 24 4 (by decide)),
        word_of_write hm1 hr2 (o := 28) (n := 1) (by decide) (v := .lit 1)
          (fun j hj ↦ by rw [O.mem]; exact findWrite_head hj) rfl
          (by show 1 < 256 ^ 1; decide)⟩
    obtain ⟨h2, hh, hb, he⟩ := hset _ hk1 hg1 hcell
    refine .done _ ⟨σ1, h2, tb1, ?_, Rg.of_leaf h9 O (by simp) (by simp),
      (O.r14 rfl).trans lenv_base1, (O.rv _ List.mem_cons_self).trans hsrc, hpc1⟩
    rw [ite_eq_left hu]
    exact B.write P hk1 (X := InRange A 32) hg1 (fun p hp' ↦ .inl (hAW p hp')) hb
      (fun e h' ↦ he ▸ h') hh (setSlot_g _ _ _) (setSlot_own _ _ _)

/-- **A cell not the segment's own**: `Segment::over`, then the cell marked. -/
theorem over_stage (hp : Placed code k) (W : HalfWalks code jt h) (P : c.Pre)
    (hO : OverSpec c.rt c.S) (st : MachineState) (B : SB c σ1 h1 s1 tb1 st.data.dmem)
    (Rg : Body (c.lctx h.L) x y 0 st.data) (h14 : reg st.data .r14 = c.sa)
    (hcR : reg st.data h.cR = BitVec.ofNat 64 x.toNat) (hown : s1.own x.toNat = false)
    (hpc : st.pc = Host.addrOf (k + h.ovc)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtHash c h k x y (markS s1 x.toNat) st' ∨ AtStop st')
      st := by
  obtain ⟨⟨csk, csy⟩, -, -, -, h9⟩ := Half.wf_facts W.wf
  let env := lenv c.F c.sa 272 st.data [] [] (Host.addrOf (k + h.over)).toBitVec
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (bodyS 272 [] []) st.data := match_body (rs := []) (noSelf := false) trivial
    Rg.rsp (fun _ ↦ h14) trivial trivial trivial trivial
  refine walk_exp hp W.ovc hwf ⟨rfl, trivial⟩ hpc hm ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  obtain ⟨hk1, hw1⟩ := ret_writes hwf (by
    have := P.F_lt; have := P.top; have := P.F_toNat; have := P.S_le
    unfold NoWrap frameBytes; omega) O
  have hrsp1 : rspOf st1.data = c.F := by rw [O.rsp, lenv_base0]; exact ofInt0 _
  have hrdi1 : reg st1.data .rdi = c.sa := by
    rw [O.rv (.rdi, .ptr 1 0) (by simp)]
    show env.base 1 + BitVec.ofInt 64 0 = _
    rw [lenv_base1, ofInt0]
  have hrsi1 : u32Arg st1.data .rsi = x.toNat := by
    show ((reg st1.data .rsi).setWidth 32).toNat = _
    rw [O.rv (.rsi, t32 h.L.kR) (by simp), eval_t32 (x := x) Rg.kR, BitVec.toNat_setWidth]
    exact ofNat_low32 x
  have hr15 : reg st1.data .r15 = BitVec.ofNat 64 x.toNat :=
    (O.rv (.r15, .reg h.cR) (by simp)).trans hcR
  have hpre := B.callPre P hrsp1 (hm1.df.trans Rg.df) hk1 hw1
  have hS := hO σ1 h1 s1 c.pg c.pgt c.ga c.n c.gh tb1
  unfold overLabel at hS
  refine call_leafS (env := env)
    (Q := fun m m' ↦ SegCallPost c.rt c.S σ1 (reg m .rdi) h1 s1 c.pg c.pgt c.ga c.n c.gh tb1
      (s1.over (u32Arg m .rsi)).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) (s1.over (u32Arg m .rsi)).1) m m')
    hpc1 (fun m hm ↦ hS m hm) (by rw [hrdi1]; exact hpre) (fun st2 hpc2 hrsp2 hpost ↦ ?_)
    fun st' h' ↦ .done _ (.inr h')
  rw [hrdi1, hrsi1] at hpost
  obtain ⟨σ2, h2, tb2, B2, ⟨j, hj, hfj, hkj, hrax2, hcell2⟩, hsv⟩ :=
    B.ofCall P hrsp1 hk1 hw1 hpost (over_own s1 x.toNat)
  have hdf2 : st2.data.df = false := hpost.1
  have hown2 : (s1.over x.toNat).2.own x.toNat = false := by
    unfold SegMem.own at hown ⊢
    rw [over_own]; exact hown
  have hsl : s1.slot x.toNat = s1.over x.toNat := by simp [SegMem.slot, hown]
  obtain ⟨b, hb, o, hle, hbo⟩ := B2.on.held.overCell_at hj hfj
  have hblk : ∀ p, InRange (reg st2.data .rax) 32 p → InRange b.1 b.2 p := fun p hp' ↦ by
    rw [hrax2, hbo] at hp'
    exact inRange_part (B2.on.held.disj.1 b (mem_segRegions hb)) hle hp'
  have Rg2 : Body (c.lctx h.L) x y 0 st2.data :=
    ⟨by rw [hrsp2, hrsp1], by
        show (reg st2.data h.L.kR).toNat % 2 ^ 32 = _
        rw [show reg st2.data h.L.kR = reg st.data h.L.kR from
          (hsv.1 _ csk).trans (O.ks _ (by simp))]
        exact Rg.kR,
      by
        show (reg st2.data h.L.yR).toNat % 2 ^ 32 = _
        rw [show reg st2.data h.L.yR = reg st.data h.L.yR from
          (hsv.1 _ csy).trans (O.ks _ (by simp))]
        exact Rg.yR,
      fun h' ↦ absurd (h9.symm.trans h') (by decide), hdf2⟩
  refine (mark_stage hp W.wf P W.over st2 rfl B2 Rg2
    ((hsv.1 .r14 rfl).trans ((O.r14 rfl).trans lenv_base1)) ((hsv.1 .r15 rfl).trans hr15) hcell2
    ?_ (fun p hp' ↦ .inr (.inl ⟨b, hb, hblk p hp'⟩)) (fun d' hk hg hc ↦ ?_) hpc2).mono
    fun st3 h3 ↦ .inl ?_
  · rw [hrax2, hbo]
    exact B2.off P (by simp [segRegions, hb]) hle (by decide)
  · refine ⟨h2.setOver j _, B2.on.held.setOver hk hown2 hj hfj hkj (fun p _ hp' ↦ hg p ?_) ?_,
      SegHdrs.setOver_blocks _ _ _, emptyCtrls_setOver _ _ _⟩
    · rw [hrax2]; exact hp'
    · rw [← hrax2]; exact hc
  · unfold markS
    rw [hsl]; exact h3

/-- **An own cell**: its page's pointer, then the cell marked. -/
theorem page_stage (hp : Placed code k) (W : HalfWalks code jt h) (P : c.Pre) (st : MachineState)
    (B : SB c σ1 h1 s1 tb1 st.data.dmem) (Rg : Body (c.lctx h.L) x y 0 st.data)
    (h14 : reg st.data .r14 = c.sa) (hcR : reg st.data h.cR = BitVec.ofNat 64 x.toNat)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (x.toNat / 65536)) (hpR : reg st.data h.pR = c.pgt)
    (hrax : reg st.data .rax = BitVec.ofNat 64 (32 * (x.toNat % 65536)))
    (hown : s1.own x.toNat = true) (hpage : x.toNat / 65536 < c.n)
    (hpc : st.pc = Host.addrOf (k + h.page)) :
    Eventually (step1 Host.exe) (AtHash c h k x y (markS s1 x.toNat)) st := by
  obtain ⟨-, -, -, -, h9⟩ := Half.wf_facts W.wf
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
  let rs : List (BitVec 64 × Nat) := [(q, 8)]
  let env := lenv c.F c.sa 272 st.data rs [2]
  have hwf : env.WFRo := by
    refine lenv_wf (B.base P) (fun e he ↦ ?_) fun i' hi' _ j hj hne ↦ ?_
    · rw [List.mem_singleton.1 he]
      exact B.off P hpt (by show 8 * i + 8 ≤ 8 * c.n; omega) (Nat.succ_pos 7)
    · have hi2 : i' < 1 := hi'
      have hj2 : j < 1 := hj
      omega
  have hb2 : env.base 2 = q := lenv_base (r := 0) rfl
  have hm : Match env (pageS 272 h.pR .rcx) st.data := by
    refine match_body (rs := rs) (noSelf := false) ⟨rfl, trivial⟩ Rg.rsp (fun _ ↦ h14) trivial
      ⟨?_, trivial⟩ trivial trivial
    dsimp only
    rw [eval_mkAdd64, eval_mkBin, ofInt0, hb2]
    show reg st.data h.pR + BinOp.apply .mul .W64 (reg st.data .rcx) (BitVec.ofNat 64 8) = _
    rw [hpR, hrcx, mul8_eq]
  refine walk_exp hp W.page hwf (by simp [Half.pageE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
  have hrax1 : reg st1.data .rax = cellAddr c.pg x.toNat := by
    rw [O.rv _ List.mem_cons_self]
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
  have hsl : s1.slot x.toNat = (s1.mem.cells x.toNat, s1) := by simp [SegMem.slot, hown]
  refine (mark_stage hp W.wf P W.cell (v := s1.mem.cells x.toNat) st1 hrax1 (hd ▸ B)
    (Rg.of_leaf h9 O (by simp) (by simp)) ((O.r14 rfl).trans lenv_base1)
    ((O.ks _ (by simp)).trans hcR) (hd ▸ H.cells _ hxn hr) ?_
    (fun p hp' ↦ .inr (.inr ⟨x.toNat, hxn, hown, hp'⟩)) (fun d' hk hg hc ↦ ?_) hpc1).mono
    fun st3 h3 ↦ ?_
  · rw [hca, hd]
    exact B.off P hpm (by show 32 * (x.toNat % 65536) + 32 ≤ 32 * 65536; omega) (by decide)
  · exact ⟨h1, H.setOwn (hd ▸ hk) hown hxn (fun p _ hp' ↦ (hg p hp').trans (by rw [hd]; rfl)) hc, rfl,
      rfl⟩
  · unfold markS
    rw [hsl]; exact h3

/-- **`slot` of `x` inlined, the cell marked**: from the ownership test to the hash. -/
theorem slot_stage (hp : Placed SegmentLink.code k)
    (W : HalfWalks SegmentLink.code (jumpTable SegmentLink.code) h) (P : c.Pre)
    (hO : OverSpec c.rt c.S) (st : MachineState) (B : SB c σ1 h1 s1 tb1 st.data.dmem)
    (Rg : Body (c.lctx h.L) x y 0 st.data) (h14 : reg st.data .r14 = c.sa)
    (hcR : reg st.data h.cR = BitVec.ofNat 64 x.toNat)
    (haR : (reg st.data h.aR).toNat % 2 ^ 32 = x.toNat)
    (hrdi : h.ent = true → reg st.data .rdi = c.sa) (hpc : st.pc = Host.addrOf (k + h.cov)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtHash c h k x y (markS s1 x.toNat) st' ∨ AtStop st')
      st := by
  obtain ⟨-, -, -, -, h9⟩ := Half.wf_facts W.wf
  have H := B.on.held
  have hs := H.full.seg
  have hx := x.toNat_lt
  let env := lenv c.F c.sa 272 st.data [] []
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env h.covS st.data := by
    refine match_body (rs := []) (noSelf := false) trivial Rg.rsp (fun _ ↦ h14) ?_ trivial trivial
      trivial
    cases he : h.ent
    · exact trivial
    · refine ⟨?_, trivial⟩
      show reg st.data .rdi = env.base 1 + BitVec.ofInt 64 0
      rw [lenv_base1, ofInt0]; exact hrdi he
  -- The conditions.
  have w224 : env.load 1 224 4 = BitVec.ofNat 64 s1.seg.own.1.1 :=
    LoopEnv.load_of_wordAt lenv_base1 hs.own.1
  have w228 : env.load 1 228 4 = BitVec.ofNat 64 s1.seg.own.1.2 :=
    LoopEnv.load_of_wordAt lenv_base1 hs.own.2.1
  have w232 : env.load 1 232 4 = BitVec.ofNat 64 s1.seg.own.2.1 :=
    LoopEnv.load_of_wordAt lenv_base1 hs.own.2.2.1
  have w236 : env.load 1 236 4 = BitVec.ofNat 64 s1.seg.own.2.2 :=
    LoopEnv.load_of_wordAt lenv_base1 hs.own.2.2.2
  have w80 : env.load 1 80 8 = BitVec.ofNat 64 c.n :=
    LoopEnv.load_of_wordAt lenv_base1 H.full.pages.2
  have hnlt : c.n < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt H.full.pages.2) (by norm_num)
  have eLo1 : h.zLo1.eval env = decide (x.toNat < s1.seg.own.1.1) := by
    show ((!CmpOp.apply .ult .W32 (env.load 1 224 4) (env.regs h.aR)) &&
      !CmpOp.apply .eq .W32 (env.load 1 224 4) (env.regs h.aR)) = _
    rw [w224, below32 (lt_of_wordAt4 hs.own.1)]
    exact congrArg (fun v ↦ decide (v < _)) haR
  have eHi1 : h.zHi1.eval env = decide (x.toNat < s1.seg.own.1.2) := by
    show CmpOp.apply .ult .W32 (env.regs h.L.kR) (env.load 1 228 4) = _
    rw [w228, ult32_r (lt_of_wordAt4 hs.own.2.1)]
    exact congrArg (fun v ↦ decide (v < _)) Rg.kR
  have eLo2 : h.zLo2.eval env = decide (x.toNat < s1.seg.own.2.1) := by
    show ((!CmpOp.apply .ult .W32 (env.load 1 232 4) (env.regs h.L.kR)) &&
      !CmpOp.apply .eq .W32 (env.load 1 232 4) (env.regs h.L.kR)) = _
    rw [w232, below32 (lt_of_wordAt4 hs.own.2.2.1)]
    exact congrArg (fun v ↦ decide (v < _)) Rg.kR
  have eHi2 : h.zHi2.eval env = decide (s1.seg.own.2.2 ≤ x.toNat) := by
    show (!CmpOp.apply .ult .W32 (env.regs h.L.kR) (env.load 1 236 4)) = _
    rw [w236, past32 (lt_of_wordAt4 hs.own.2.2.2)]
    exact congrArg (fun v ↦ decide (_ ≤ v)) Rg.kR
  have ePg : h.zPg.eval env = !decide (x.toNat / 65536 < c.n) := by
    show (!CmpOp.apply .ult .W64 (h.pgNo.eval env) (env.load 1 80 8)) = _
    rw [eval_pgNo (x := x) hcR, w80, LoopEnv.ult_eval (by omega) hnlt]
  have hiff := own_iff s1 x.toNat
  -- The three ends.
  have ovr : ∀ {cs : List (SBool × Bool)} (S : SState), (h.overX cs).ok S = true →
      ∀ st1 : MachineState, Match env S st1.data → s1.own x.toNat = false →
      st1.pc = Host.addrOf (k + h.ovc) → Eventually (step1 Host.exe)
        (fun st' ↦ AtHash c h k x y (markS s1 x.toNat) st' ∨ AtStop st') st1 := by
    intro cs S hS st1 hm1 ho hpc1
    have O := OkAt.of hm1 hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
    exact over_stage hp W P hO st1 (hd ▸ B) (Rg.of_leaf h9 O (by simp) (by simp))
      ((O.r14 rfl).trans lenv_base1) ((O.ks _ (by simp)).trans hcR) ho hpc1
  have pag : ∀ {cs : List (SBool × Bool)} (S : SState), (h.pageX cs).ok S = true →
      ∀ st1 : MachineState, Match env S st1.data → s1.own x.toNat = true →
      h.zPg.eval env = false → st1.pc = Host.addrOf (k + h.page) → Eventually (step1 Host.exe)
        (fun st' ↦ AtHash c h k x y (markS s1 x.toNat) st' ∨ AtStop st') st1 := by
    intro cs S hS st1 hm1 ho hz hpc1
    have O := OkAt.of hm1 hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
    rw [ePg] at hz
    refine (page_stage hp W P st1 (hd ▸ B) (Rg.of_leaf h9 O (by simp) (by simp))
      ((O.r14 rfl).trans lenv_base1) ((O.ks _ (by simp)).trans hcR)
      ((O.rv (.rcx, h.pgNo) (by simp)).trans (eval_pgNo hcR)) ?_
      ((O.rv (.rax, h.pgOff) (by simp)).trans (eval_pgOff hcR)) ho (by simpa using hz) hpc1).mono
      fun _ ↦ .inl
    refine (O.rv (h.pR, .load 1 72 8) (by simp)).trans ?_
    refine (load_eval (v := c.pgt.toNat) ?_).trans (toNat_ofNat_toNat _)
    rw [lenv_base1]; exact H.full.pages.1
  have fal : ∀ {cs : List (SBool × Bool)} (S : SState), (Half.failX cs).ok S = true →
      ∀ st1 : MachineState, Match env S st1.data → st1.pc = Host.addrOf (k + 276) →
      Eventually (step1 Host.exe)
        (fun st' ↦ AtHash c h k x y (markS s1 x.toNat) st' ∨ AtStop st') st1 := by
    intro cs S hS st1 hm1 hpc1
    have O := OkAt.of hm1 hS
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
    let env2 := lenv c.F c.sa 272 st1.data [] [] (Host.addrOf (k + 281)).toBitVec
    have hwf2 : env2.WFRo := lenv_wf (hd ▸ B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
    have hm2 : Match env2 (bodyS 272 [] []) st1.data := match_body (rs := []) (noSelf := false)
      trivial (by rw [O.rsp, lenv_base0]; rfl) (fun _ ↦ (O.r14 rfl).trans lenv_base1) trivial
      trivial trivial trivial
    refine walk_exp hp fail_walk hwf2 ⟨rfl, trivial⟩ hpc1 hm2
      ⟨fun _ _ st2 _ _ hpc2 ↦ .done _ (.inr ⟨expectFailedLabel, by decide +kernel, hpc2.1⟩), trivial⟩
  have b1 : ∀ {p : Prop} [Decidable p], decide p = true → p := fun h ↦ of_decide_eq_true h
  have b0 : ∀ {p : Prop} [Decidable p], decide p = false → ¬ p := fun h ↦ of_decide_eq_false h
  have own0 : ¬ ((s1.seg.own.1.1 ≤ x.toNat ∧ x.toNat < s1.seg.own.1.2) ∨
      (s1.seg.own.2.1 ≤ x.toNat ∧ x.toNat < s1.seg.own.2.2)) → s1.own x.toNat = false := fun hn ↦
    Bool.eq_false_iff.2 fun h' ↦ hn (hiff.1 h')
  refine walk_exp hp W.cov hwf (by simp [Half.covE, Half.overX, Half.failX, Half.pageX, AllOf,
    Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      fun S hS st1 hm1 _ hpc1 ↦ fal S hS st1 hm1 hpc1, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      fun S hS st1 hm1 _ hpc1 ↦ fal S hS st1 hm1 hpc1, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      fun S hS st1 hm1 _ hpc1 ↦ fal S hS st1 hm1 hpc1, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · obtain ⟨hc1, hc2, -⟩ := hc
    have c1 := b1 (eLo2.symm.trans hc1); have c2 := b1 (eLo1.symm.trans hc2)
    exact ovr S hS st1 hm1 (own0 (by omega)) hpc1
  · obtain ⟨hc1, hc2, hc3, -⟩ := hc
    have c1 := b1 (eHi2.symm.trans hc1); have c3 := b1 (eLo1.symm.trans hc3)
    exact ovr S hS st1 hm1 (own0 (by omega)) hpc1
  · obtain ⟨hc1, hc2, hc3, hc4, -⟩ := hc
    have c2 := b0 (eHi2.symm.trans hc2); have c3 := b0 (eLo2.symm.trans hc3)
    exact pag S hS st1 hm1 (hiff.2 (.inr (by omega))) hc1 hpc1
  · obtain ⟨hc1, hc2, hc3, -⟩ := hc
    have c2 := b1 (eHi1.symm.trans hc2); have c3 := b0 (eLo1.symm.trans hc3)
    exact pag S hS st1 hm1 (hiff.2 (.inl (by omega))) hc1 hpc1
  · obtain ⟨hc1, hc2, hc3, -⟩ := hc
    have c1 := b1 (eLo2.symm.trans hc1); have c2 := b0 (eHi1.symm.trans hc2)
    exact ovr S hS st1 hm1 (own0 (by omega)) hpc1
  · obtain ⟨hc1, hc2, hc3, hc4, -⟩ := hc
    have c1 := b1 (eHi2.symm.trans hc1); have c3 := b0 (eHi1.symm.trans hc3)
    exact ovr S hS st1 hm1 (own0 (by omega)) hpc1
  · obtain ⟨hc1, hc2, hc3, hc4, hc5, -⟩ := hc
    have c2 := b0 (eHi2.symm.trans hc2); have c3 := b0 (eLo2.symm.trans hc3)
    exact pag S hS st1 hm1 (hiff.2 (.inr (by omega))) hc1 hpc1

end

end ProverX64V3Clmul.Execute.Links
