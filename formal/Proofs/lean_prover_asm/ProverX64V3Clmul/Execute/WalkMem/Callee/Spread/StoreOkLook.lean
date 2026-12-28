module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkEnsure

/-!
# `Mem::spread` (x86-64): the cell looked up and stored

`look_step`: from the page's bound (`149`, `AtBound`), `p < used`, `wBound` checks the page (its
panic is dead), `wPage` reads the page's pointer, `wCell` reads the cell: written with another
word, the call of `Mem::conflict` (`ConfAt`); else `v` and the state written stored, at `180`
(`AtLinked`), AL `1` exactly when the cell was linked.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt errBytes)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes stateCode)
open ProverAsm.Model.Execute (Mem Cell CellState)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)

@[expose] public section

variable [Host]

/-- **At the end of the cell's store** (`180`): a cell of a pass, `p` the `i`th of the moved `Vec`
with `ps0` after it, R14 `p`; the `Mem` `x`; AL `1` exactly when `lk`. -/
def AtLinked (c : SCtx) (k : Nat) (x : Mem GPow) (todo : List Nat) (p : Nat) (ps0 : List Nat)
    (lk : Bool) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 180) ∧ ∃ s th mh ps i, s.x = x ∧ ps.drop i = p :: ps0 ∧
    Elem c s th todo mh ps i st.data ∧ reg st.data .r14 = BitVec.ofNat 64 p ∧
    CmpOp.apply .eq .W8 (reg st.data .rax) (BitVec.ofNat 64 1) = lk

/-- **At the call of `Mem::conflict(frame + 200, self, p, v)`**, back at `196`: a cell of a pass at
`m0` (R14 `p`), the run's invariant at the call, RSP at the frame's base, the frame from `8` and
`spread`'s own blocks as at `m0`, RBX, RBP, R13, R14 kept. -/
def ConfAt (c : SCtx) (k : Nat) (x : Mem GPow) (todo : List Nat) (p : Nat) (ps0 : List Nat)
    (st : MachineState) : Prop :=
  st.pc = Kraken.label! memConflictLabel ∧ retOf st.data = Host.addrOf (k + 196) ∧
    ∃ (s : St) (th mh : VecHdr) (ps : List Nat) (i : Nat) (m0 : MachineData), s.x = x ∧ ps.drop i = p :: ps0 ∧
      Elem c s th todo mh ps i m0 ∧ reg m0 .r14 = BitVec.ofNat 64 p ∧
      SInv c s (th.block 4 ++ mh.block 4) st.data ∧ rspOf st.data = c.F ∧
      reg st.data .r12 = c.ma ∧ reg st.data .r15 = c.vp ∧ FrameAgree c 8 m0.dmem st.data.dmem ∧
      (∀ q, InRegions (th.block 4 ++ mh.block 4) q → st.data.dmem.get? q = m0.dmem.get? q) ∧
      reg st.data .rdi = c.F + 200#64 ∧ reg st.data .rsi = c.ma ∧
      reg st.data .rdx = UnOp.apply .trunc .W32 (BitVec.ofNat 64 p) ∧ reg st.data .rcx = c.vp ∧
      ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], reg st.data r = reg m0 r

end

public section

/-- A state keeps a part of the registers it keeps. -/
theorem keepsAll_sub {S : SState} {rs rs' : List Reg64} (h : keepsAll S rs = true)
    (hs : ∀ r ∈ rs', r ∈ rs) : keepsAll S rs' = true :=
  List.all_eq_true.mpr fun r hr ↦ List.all_eq_true.mp h r (hs r hr)

/-- Two words with equal lanes are equal. -/
theorem word_eq {x y : E} (h0 : x.c0.lane.toNat = y.c0.lane.toNat)
    (h1 : x.c1.lane.toNat = y.c1.lane.toNat) (h2 : x.c2.lane.toNat = y.c2.lane.toNat) : x = y :=
  E.ext_c (K.lane_injective (UInt64.toNat_inj.mp h0)) (K.lane_injective (UInt64.toNat_inj.mp h1))
    (K.lane_injective (UInt64.toNat_inj.mp h2))

/-- **A part of a range apart from another** is apart from it. -/
theorem apart_sub_right {a b : BitVec 64} {n N o k : Nat} (h : Apart a n b N) (hnw : NoWrap b N)
    (hk : o + k ≤ N) (hk0 : 0 < k) : Apart a n (b + BitVec.ofNat 64 o) k := by
  unfold NoWrap at hnw
  have hb : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := KeccakGkr.toNat_add_of_lt (by omega)
  unfold Apart at *
  omega

open NativeRustcX64.Sym in
/-- **An index below its bound fails no check** `¬ i < b`. -/
theorem not_ult_dead [Kraken.Labels] {env : Env} {i b : Sym} {x n : Nat}
    (hc : (SBool.not (.cmp .ult .W64 i b)).eval env = true) (hi : i.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 n) (h : x < n) (hn : n < 2 ^ 64) : False := by
  have e : (!CmpOp.apply .ult .W64 (i.eval env) (b.eval env)) = true := hc
  rw [hi, hb] at e
  simp only [CmpOp.apply, low_W64, BitVec.ult, WalkMem.E1.toNat_ofNat_lt hn,
    WalkMem.E1.toNat_ofNat_lt (h.trans hn), h, decide_true, Bool.not_true, Bool.false_eq_true] at e

variable [Host] {c : SCtx} {k : Nat}

/-- **The cell looked up and stored**: from the page's bound with `p < used`, the call of
`Mem::conflict` when the cell is written with another word, else the cell stored, at `180`. -/
theorem look_step (hP : c.Pre) (hp : Placed code k) (x1 : Mem GPow) (todo : List Nat) (p : Nat)
    (ps0 : List Nat) (st : MachineState) (h : AtBound c k x1 todo p ps0 st) (hlt : p < x1.used)
    {R : MachineState → Prop}
    (hconf : ∀ st', ConfAt c k x1 todo p ps0 st' → (x1.cells p).state = .written →
      (x1.cells p).word ≠ c.v → Eventually (step1 Host.exe) R st')
    (hstore : ∀ st', ¬ ((x1.cells p).state = .written ∧ (x1.cells p).word ≠ c.v) →
      AtLinked c k (x1.setCell p { x1.cells p with word := c.v, state := .written }) todo p ps0
        (decide ((x1.cells p).state = .linked)) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpc, s, th, mh, ps, i, rfl, hrest, E, h14⟩ := h
  have H := E.inv.held
  have hM := H.full.mem
  have hpg : p < pageCells * s.x.pages := lt_of_lt_of_le hlt hM.usedLe
  have hpgi : p / pageCells < s.x.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have hp32 : p < 2 ^ 32 := by
    obtain ⟨hi, hpi, -⟩ := drop_cons hrest
    have hw := E.words i hi
    rw [hpi] at hw
    have := ProverX64V3Clmul.Execute.WalkMem.E1.wordAt_lt hw
    simpa using this
  have hpages64 : s.x.pages < 2 ^ 64 := by
    have := ProverX64V3Clmul.Execute.WalkMem.E1.wordAt_lt hM.pages.len; simpa using this
  /- `wBound` (`149`): the page's bound. -/
  let env1 := senv c.F c.ma c.vp st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + 271)).toBitVec
  have hwf1 : env1.WFRo := E.inv.wf0 hP
  have hm1 : Match env1 plainS st.data :=
    match_body trivial trivial E.regs.1 E.regs.2.1 E.regs.2.2 trivial trivial
  obtain ⟨hb1, hrax1, hrcx1, hrdi1, hk1, hmem1⟩ := wBound_S1
  refine walk_then hp wBound_eq hwf1 ⟨rfl, trivial, trivial⟩ hpc hm1
    ⟨fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ (not_ult_dead hc (eval_pageIdx h14 hp32)
        (ProverX64V3Clmul.Execute.WalkMem.E1.load_of_wordAt (off := 16) (by rw [senv_base1]; exact hM.pages.len)) hpgi hpages64).elim,
      fun st1 ⟨hm1', _, hpc1⟩ ↦ ?_, trivial⟩
  have E1' := E.leaf0 hP hwf1 hm1' hb1 hmem1 (keepsAll_sub hk1 (by simp))
  have h14' : reg st1.data .r14 = BitVec.ofNat 64 p :=
    (leaf_keep hm1' hk1 (by simp)).trans h14
  have hrax : reg st1.data .rax = s.hm.pt.ptr := (hm1'.regs .rax _ hrax1).trans
    (eval_load8 (o := 8) (by rw [senv_base1]; exact hM.pages.hdr.2))
  have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (p / pageCells) :=
    (hm1'.regs .rdi _ hrdi1).trans (eval_pageIdx h14 hp32)
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 (p % pageCells) :=
    (hm1'.regs .rcx _ hrcx1).trans (eval_low16 h14)
  /- `wPage` (`157`): the page's pointer from the page table. -/
  have hcap : s.hm.pt.cap ≠ 0 := fun h0 ↦ by
    have h1 := hM.pages.le
    have h2 : s.hm.pt.cap.toNat = 0 := by rw [h0]; rfl
    have h3 : s.x.pages = 0 := by omega
    rw [h3] at hpgi
    exact absurd hpgi (Nat.not_lt_zero _)
  have hptB : (s.hm.pt.ptr, 8 * s.hm.pt.cap.toNat) ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4) :=
    List.mem_append_left _ (by
      simp only [MemHdrs.blocks, List.mem_append]
      left; left; left; left; left
      rw [VecHdr.block_of_ne hcap]; exact List.mem_singleton_self _)
  set ea := s.hm.pt.ptr + BitVec.ofNat 64 (8 * (p / pageCells)) with hea
  have hoffE : Off c.F c.ma st1.data.dmem ea 8 :=
    (E1'.inv.off_held hP hptB).sub (by have := hM.pages.le; omega) (by decide)
  let env2 := senv c.F c.ma c.vp st1.data [(ea, 8)] [3]
  have hwf2 : env2.WFRo := senv_wf (E1'.inv.base hP) (fun e he ↦ by
      rw [List.mem_singleton.mp he]; exact hoffE) fun j hj hro ↦ by
    rcases j with _ | j
    · exact absurd (List.mem_singleton_self 3) hro
    · simp at hj
  have hb2 : env2.base 3 = ea := senv_base (r := 0) rfl
  have hm2 : Match env2 pageS st1.data := match_body (sizes := [8]) ⟨rfl, trivial⟩ trivial
    E1'.regs.1 E1'.regs.2.1 E1'.regs.2.2 trivial ⟨by
      show (mkAdd64 (.reg .rax) (mkBin .mul .W64 (.reg .rdi) (.lit 8))).eval env2 =
        env2.base 3 + BitVec.ofInt 64 0
      rw [eval_mkAdd64, eval_mkBin, hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      change reg st1.data .rax + BinOp.apply .mul .W64 (reg st1.data .rdi) (BitVec.ofNat 64 8) = _
      rw [hrax, hrdi]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← BitVec.ofNat_mul, Nat.mul_comm], trivial⟩
  obtain ⟨hb2', hrdx2, hrcx2, hk2, hmem2⟩ := wPage_S0
  refine walk_then hp wPage_eq hwf2 ⟨trivial, trivial⟩ hpc1 hm2
    ⟨fun st2 ⟨hm2', _, hpc2⟩ ↦ ?_, trivial⟩
  have E2 := E1'.leaf0 hP hwf2 hm2' hb2' hmem2 (keepsAll_sub hk2 (by simp))
  have h14'' : reg st2.data .r14 = BitVec.ofNat 64 p :=
    (leaf_keep hm2' hk2 (by simp)).trans h14'
  set j := p / pageCells with hj
  have hrdx : reg st2.data .rdx = s.hm.pg j := (hm2'.regs .rdx _ hrdx2).trans
    (eval_load8 (o := 0) (by
      rw [hb2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hea]
      exact E1'.inv.held.full.mem.pages.ptr j hpgi))
  have hrcx' : reg st2.data .rcx = BitVec.ofNat 64 (cellBytes * (p % pageCells)) :=
    (hm2'.regs .rcx _ hrcx2).trans (eval_shl5 hrcx (Nat.mod_lt _ (by decide)))
  /- `wCell` (`159`): the cell. -/
  set ca := cellAddr s.hm.pg p with hca
  have hpgB : (s.hm.pg j, pageBytes) ∈ s.hm.blocks s.x :=
    (s.hm.blocks_perm s.x).mem_iff.mpr (List.mem_append_left _ (page_mem hpg))
  have hpgBT : (s.hm.pg j, pageBytes) ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4) :=
    List.mem_append_left _ hpgB
  have hcle : cellBytes * (p % pageCells) + 32 ≤ pageBytes := by
    have := Nat.mod_lt p (show 0 < pageCells by decide)
    simp only [pageBytes, cellBytes, pageCells] at this ⊢; omega
  have hoffC : Off c.F c.ma st2.data.dmem ca 32 :=
    (E2.inv.off_held hP hpgBT).sub hcle (by decide)
  have hvC : Apart c.vp 24 ca 32 :=
    apart_sub_right (E2.inv.apart hP hpgBT (by show 0 < pageBytes; decide) (by decide) hP.v_ext)
      (E2.inv.off_held hP hpgBT).2.1 hcle (by decide)
  let env3 := senv c.F c.ma c.vp st2.data [(ca, 32)] [] (fun _ ↦ 0) (Host.addrOf (k + 196)).toBitVec
  have hwf3 : env3.WFRo := senv_wf (E2.inv.base hP) (fun e he ↦ by
      rw [List.mem_singleton.mp he]; exact hoffC) fun j' hj' _ ↦ by
    rcases j' with _ | j'
    · exact ⟨hvC, fun j'' hj'' hne ↦ absurd (by simp only [List.length_singleton] at hj''; omega) hne⟩
    · simp at hj'
  have hb3 : env3.base 3 = ca := senv_base (r := 0) rfl
  have hb3r : env3.regions[3]? = some (ca, 32) := rfl
  have hm3 : Match env3 cellS st2.data := match_body (sizes := [32]) ⟨rfl, trivial⟩ trivial
    E2.regs.1 E2.regs.2.1 E2.regs.2.2 trivial ⟨by
      show (mkAdd64 (.reg .rdx) (.reg .rcx)).eval env3 = env3.base 3 + BitVec.ofInt 64 0
      rw [eval_mkAdd64, hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      change reg st2.data .rdx + reg st2.data .rcx = _
      rw [hrdx, hrcx']; rfl, trivial⟩
  -- The cell's words, as the walk loads them.
  have hcell : CellAt st2.data.dmem ca (s.x.cells p) := E2.inv.held.full.mem.pages.cell p hpg
  have hld28 : env3.load 3 28 1 = BitVec.ofNat 64 (stateCode (s.x.cells p).state) :=
    load_of_wordAt' (by rw [hb3]; exact hcell.state)
  have hld0 : env3.load 3 0 8 = BitVec.ofNat 64 (s.x.cells p).word.c0.lane.toNat :=
    load_of_wordAt' (by rw [hb3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0)
  have hld8 : env3.load 3 8 8 = BitVec.ofNat 64 (s.x.cells p).word.c1.lane.toNat :=
    load_of_wordAt' (by rw [hb3]; exact hcell.c1)
  have hld16 : env3.load 3 16 8 = BitVec.ofNat 64 (s.x.cells p).word.c2.lane.toNat :=
    load_of_wordAt' (by rw [hb3]; exact hcell.c2)
  have hv96 : env3.load 0 96 8 = BitVec.ofNat 64 c.v.c0.lane.toNat :=
    load_of_wordAt' (by rw [senv_base0]; exact E2.v.1)
  have hv88 : env3.load 0 88 8 = BitVec.ofNat 64 c.v.c1.lane.toNat :=
    load_of_wordAt' (by rw [senv_base0]; exact E2.v.2.1)
  have hv80 : env3.load 0 80 8 = BitVec.ofNat 64 c.v.c2.lane.toNat :=
    load_of_wordAt' (by rw [senv_base0]; exact E2.v.2.2)
  have hl64 : ∀ q : K, q.lane.toNat < 2 ^ 64 := fun q ↦ q.lane.toNat_lt
  have hW := eval_notW hld28
  have hL0 := eval_laneNe hld0 hv96 (hl64 _) (hl64 _)
  have hL1 := eval_laneNe hld8 hv88 (hl64 _) (hl64 _)
  have hL2 := eval_laneNe hld16 hv80 (hl64 _) (hl64 _)
  -- **The conflict leaves.**
  have conf : ∀ (S : SState) (st4 : MachineState), confOk S = true → Match env3 S st4.data →
      Stop.Ok env3 k st4 (.call memConflictLabel 196) → (s.x.cells p).state = .written →
      (s.x.cells p).word ≠ c.v → Eventually (step1 Host.exe) R st4 := by
    intro S st4 hS hm4 hpc4 hw hne
    simp only [confOk, Bool.and_eq_true, beq_iff_eq] at hS
    obtain ⟨⟨⟨⟨⟨hcall, hrdi4⟩, hrsi4⟩, hrdx4⟩, hrcx4⟩, hk4⟩ := hS
    obtain ⟨I4, hrsp4, hr124, hr154, hA4, hT4⟩ := E2.callLeaf hP hwf3 hm4 hcall
    have hkr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], reg st4.data r = reg st2.data r :=
      fun r hr ↦ leaf_keep hm4 hk4 hr
    refine hconf st4 ⟨hpc4.1, hpc4.2, s, th, mh, ps, i, st2.data, rfl, hrest, E2, h14'', I4, hrsp4,
      hr124, hr154, hA4, hT4, ?_, ?_, ?_, ?_, hkr⟩ hw hne
    · rw [show reg st4.data .rdi = _ from hm4.regs .rdi _ hrdi4]
      show env3.base 0 + BitVec.ofInt 64 200 = _
      rw [senv_base0, show BitVec.ofInt 64 200 = 200#64 from rfl]
    · rw [show reg st4.data .rsi = _ from hm4.regs .rsi _ hrsi4]
      show env3.base 1 + BitVec.ofInt 64 0 = _
      rw [senv_base1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [show reg st4.data .rdx = _ from hm4.regs .rdx _ hrdx4]
      show UnOp.apply .trunc .W32 (reg st2.data .r14) = _
      rw [h14'']
    · rw [show reg st4.data .rcx = _ from hm4.regs .rcx _ hrcx4]
      show env3.base 2 + BitVec.ofInt 64 0 = _
      rw [senv_base2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- **The store leaves.**
  obtain ⟨hb4, hrax4, hk4, hmem4⟩ := wCell_S0
  have store : ∀ st4 : MachineState, Match env3 wCell.S0 st4.data →
      st4.pc = Host.addrOf (k + 180) → ¬ ((s.x.cells p).state = .written ∧ (s.x.cells p).word ≠ c.v) →
      Eventually (step1 Host.exe) R st4 := by
    intro st4 hm4 hpc4 hnc
    have hv := E2.inv.v_word hP
    have hy := Match.storeCellFrom (rv := 2) (o0 := 0) (o8 := 8) (o16 := 16) hm4 hb3r
      (fun i hi ↦ by rw [hmem4]; interval_cases i <;> rfl)
      (fun i hi ↦ by rw [hmem4]; interval_cases i <;> rfl)
      (fun i hi ↦ by rw [hmem4]; interval_cases i <;> rfl)
      (fun i hi ↦ by rw [hmem4]; interval_cases i <;> rfl)
      (by rw [hmem4]; rfl) (v := c.v) hcell
      (by rw [senv_base2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv.1)
      (by rw [senv_base2]; exact hv.2.1) (by rw [senv_base2]; exact hv.2.2)
    have hnwC : NoWrap ca 32 := hoffC.2.1
    have hag : ∀ q, ¬ InRange ca 32 q → st4.data.dmem.get? q = st2.data.dmem.get? q :=
      fun q hq ↦ hm4.get?_mem0_ro hwf3 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
        rw [hmem4] at hw
        have hw3 : w.r = 3 ∧ w.off + w.n ≤ 32 := by
          simp only [cellW, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩
        rw [hw3.1, hb3r, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [Sym.inRange_iff hnwC]
        omega)
    have I4 := E2.inv.setCell hP hpg (hm4.kept_ro hwf3) hag hy (hm4.df.trans E2.inv.df)
    have hnwP := (E2.inv.off_held hP hpgBT).2.1
    have hT : ∀ q, InRegions (th.block 4 ++ mh.block 4) q →
        st4.data.dmem.get? q = st2.data.dmem.get? q := fun q ⟨b, hb, hq⟩ ↦ hag q fun hqc ↦ by
      have hbnw := (E2.inv.off_held hP (List.mem_append_right _ hb)).2.1
      exact not_inRange_of_apart' hbnw hnwP
        ((E2.inv.tmpLive b hb).2.2 _ (List.mem_cons_of_mem _ hpgB)) hq
        (cell_in_page hnwP hqc)
    have E4 := E2.carry I4 (body_leaf hm4 hb4)
      (leaf_frameAgree hm4 rfl fun w hw hr ↦ by
        rw [hmem4] at hw
        simp only [cellW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact absurd hr (by decide))
      hT (leaf_keep hm4 hk4 (by simp)) (leaf_keep hm4 hk4 (by simp)) (leaf_keep hm4 hk4 (by simp))
    refine hstore st4 hnc ⟨hpc4, _, th, mh, ps, i, rfl, hrest, E4,
      (leaf_keep hm4 hk4 (by simp)).trans h14'', ?_⟩
    rw [show reg st4.data .rax = _ from hm4.regs .rax _ hrax4]
    exact eval_linkedA hld28
  obtain ⟨hc1, hc2, hc3⟩ := wCell_conf
  refine walk_then hp wCell_eq hwf3 ⟨trivial, rfl, rfl, rfl, trivial, trivial⟩ hpc2 hm3
    ⟨fun st4 ⟨hm4, hc, hpc4⟩ ↦ ?_, fun st4 ⟨hm4, hc, hpc4⟩ ↦ ?_, fun st4 ⟨hm4, hc, hpc4⟩ ↦ ?_,
      fun st4 ⟨hm4, hc, hpc4⟩ ↦ ?_, fun st4 ⟨hm4, hc, hpc4⟩ ↦ ?_, trivial⟩
  · -- Not written: stored.
    have h1 : notW.eval env3 = true := hc.1
    rw [hW] at h1
    exact store st4 hm4 hpc4 fun h' ↦ by simp at h1; exact h1 h'.1
  · have h1 : (laneNe 0 96).eval env3 = true := hc.1
    have h2 : notW.eval env3 = false := hc.2.1
    rw [hL0] at h1; rw [hW] at h2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not] at h1 h2
    exact conf _ st4 hc1 hm4 hpc4 h2 fun he ↦ h1 (by rw [he])
  · have h1 : (laneNe 8 88).eval env3 = true := hc.1
    have h2 : notW.eval env3 = false := hc.2.2.1
    rw [hL1] at h1; rw [hW] at h2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not] at h1 h2
    exact conf _ st4 hc2 hm4 hpc4 h2 fun he ↦ h1 (by rw [he])
  · have h1 : (laneNe 16 80).eval env3 = true := hc.1
    have h2 : notW.eval env3 = false := hc.2.2.2.1
    rw [hL2] at h1; rw [hW] at h2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not] at h1 h2
    exact conf _ st4 hc3 hm4 hpc4 h2 fun he ↦ h1 (by rw [he])
  · -- Written with `v`: stored.
    have h1 : (laneNe 16 80).eval env3 = false := hc.1
    have h2 : (laneNe 8 88).eval env3 = false := hc.2.1
    have h3 : (laneNe 0 96).eval env3 = false := hc.2.2.1
    rw [hL2] at h1; rw [hL1] at h2; rw [hL0] at h3
    simp only [decide_eq_false_iff_not, not_not] at h1 h2 h3
    exact store st4 hm4 hpc4 fun h' ↦ h'.2 (word_eq h3 h2 h1)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
