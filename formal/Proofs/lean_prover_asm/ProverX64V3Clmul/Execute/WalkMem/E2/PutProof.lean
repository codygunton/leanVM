module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCall
public import ProverX64V3Clmul.Execute.WalkMem.E2.Model

/-!
# `walk::<Mem>`'s inlined `Machine::put` of one cell (x86-64): `put_cell`

- `put_look`: from the lookup (`iL`), the cell `a` below `used`: its page's bound's panic (a
  stop), another word written (`put_conf`), or the store (`On.store_leaf`) then `put_after`.
- `put_grow`: from `Mem::grow`'s block (`iG`), `a` at or past `used`: the call, its return to the
  lookup, then `put_look` with the grown `Mem`.
- `put_cell : PutCellOk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE errBytes NewErrAt u32Arg)
open ProverX64V3Clmul.Execute.SegRun (ErrAt CellAt cellAddr pageCells stateCode)
open ProverAsm.Model.Execute (maxCells Cell Fault CellState)
open LeanVM.Parameters (E K)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat} {hl : Bool}

/-- A machine state at directive `i` is `⟨data, addr (k + i)⟩`. -/
theorem ev_at {R : MachineState → Prop} {st : MachineState} {i : Nat}
    (hpc : st.pc = Host.addrOf (k + i))
    (h : Eventually (step1 Host.exe) R ⟨st.data, Host.addrOf (k + i)⟩) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  cases hpc
  exact h

/-- `PutPost` depends on the loop's `Mem` only through its `put`. -/
theorem PutPost.congr {P : PutCode} {s0 s s' : LS} {m0 m1 : MachineData} {a : Nat} {v : E}
    (he : s'.mem.put a v = s.mem.put a v) {st : MachineState}
    (h : PutPost c k hl s0 L m0 P m1 s' a v st) : PutPost c k hl s0 L m0 P m1 s a v st := by
  unfold PutPost at h ⊢
  rw [he] at h
  exact h

/-- **A lane's comparand** (`laneSymOk`) has the same value in any walk's environment at `m` as at
`m1`, the registers `rs ++ rl` and the frame above `R` but `144(%rsp)`'s result kept. -/
theorem laneSym_eval {P : PutCode} {e : Sym} (hok : laneSymOk P e = true) {m1 m : MachineData}
    (hreg : ∀ x ∈ P.rs ++ P.rl, reg m x = reg m1 x) (hfr : FrameKept c m1 m)
    (hnw : NoWrap (c.R - 8#64) frameBytes) {ex : List Region} {ro : List Nat} {ret : BitVec 64} :
    e.eval (c.env m ex ro ret) = e.eval (c.env m1 [] [] 0) := by
  unfold laneSymOk at hok
  split at hok
  · rename_i x
    exact hreg x (memR_iff.mp hok)
  · rfl
  · rename_i o
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨h0, h1⟩, h2⟩ := hok
    show (c.env m ex ro ret).load 0 o 8 = (c.env m1 [] [] 0).load 0 o 8
    unfold Env.load
    rw [E1.env_base0, E1.env_base0]
    congr 2
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' := List.mem_range.mp hi
    obtain ⟨hp, hn⟩ := frame_off hnw (o := o + i) (by omega) (by omega) (by omega)
    exact congrArg (·.getD 0) (hfr _ hp hn)
  · cases hok

omit [Host] in
/-- `c.slot o` plus `n`. -/
theorem slot_plus (c : Ctx) (o n : Nat) : c.slot o + BitVec.ofNat 64 n = c.slot (o + n) := by
  unfold Ctx.slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- Where a lookup's leaf stops. -/
theorem lookLeafOk_stop {P : PutCode} {lf : Leaf} (h : lookLeafOk P lf = true) :
    stopLeaf P.jP lf = true ∨ lf.stop = .at P.iC ∨ lf.stop = .at P.iA := by
  unfold lookLeafOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
  tauto

/-- A lookup's leaf's return address. -/
theorem lookLeafOk_ret [Kraken.Labels] {env : Env} {k : Nat} {P : PutCode} {lf : Leaf}
    (h : lookLeafOk P lf = true) (hret : env.ret = (Host.addrOf (k + P.jP)).toBitVec) :
    lf.stop.RetOk env k := by
  rcases lookLeafOk_stop h with h | h | h
  · unfold stopLeaf at h
    split at h
    · rename_i l i he
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [he]
      show env.ret = _
      rw [hret, h.2]
    · cases h
  · rw [h]; trivial
  · rw [h]; trivial

/-- **The lookup** (from `iL`): the cell `a` below `used`, the loop at `s` (`PutSt`) at `m`, the
registers `rs ++ rl` as at the put's start `m1`. -/
theorem put_look (hpl : Placed ExecuteMem.code k) (hC : MemConflictSpec c.rt c.S)
    (hSp : MemSpreadSpec c.rt c.S) (hbaby : BabyBlocksPos) {P : PutCode} (hW : PutWalks P hl)
    {s0 s : LS} {m0 m1 m : MachineData} (h : PutSt c hl s0 L m0 P.rs m1 s m) {a : Nat} {v : E}
    (ha : a < maxCells) (hlt : a < s.mem.used)
    (hreg : ∀ x ∈ P.rs ++ P.rl, reg m x = reg m1 x)
    (hr : reg m1 P.r = BitVec.ofNat 64 a) (hrr : reg m1 P.rr = BitVec.ofNat 64 a)
    (hmr : reg m1 P.mr = c.ma) (hv : WordE m1.dmem (c.slot P.q) v)
    (he0 : P.e0.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c0.lane.toNat)
    (he8 : P.e8.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c1.lane.toNat)
    (he16 : P.e16.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c2.lane.toNat) :
    Eventually (step1 Host.exe) (PutPost c k hl s0 L m0 P m1 s a v)
      ⟨m, Host.addrOf (k + P.iL)⟩ := by
  obtain ⟨hmrR, hrR, -, hq, hqF, hl0, hl8, hl16, -, -⟩ := PutCode.wf_spec hW.wf
  obtain ⟨lvL, hwL, hcL⟩ := hW.look
  have H := h.on.held
  have hnw := h.on.frame_noWrap
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  have ha32 : a < 2 ^ 32 := by unfold maxCells at ha; omega
  set env := c.env m (E3.cellEx s.hm a) [5] (Host.addrOf (k + P.jP)).toBitVec with henv
  have hwf : env.WFRo := E3.On.cell_wf h.on hpg _
  have hb5 := E3.cellEx_base5 (c := c) (s := s) m a [5] (Host.addrOf (k + P.jP)).toBitVec
  have hb6 := E3.cellEx_base6 (c := c) (s := s) m a [5] (Host.addrOf (k + P.jP)).toBitVec
  have hb6r : env.regions[6]? = some (cellAddr s.hm.pg a, 32) := rfl
  have hb2 : env.regions[2]? = some (c.ma, memBytes) := rfl
  have hrA : env.regs P.r = BitVec.ofNat 64 a := (hreg _ hrR).trans hr
  have hptr : env.load 2 8 8 = s.hm.pt.ptr :=
    (E3.mem_load (o := 8) H.mem.mem.pages.hdr.2).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgi : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have hpgp : env.load 5 0 8 = s.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hm : Match env (lookS P.mr P.r) m := by
    refine h.on.handler_match (regs := [(P.mr, .ptr 2 0)]) (ws := []) (labs := []) (bd := [])
      (al := [(ptA P.r, 5, 0), (cellA 5 P.r, 6, 0)]) (by simp) (by simp) (fun p hp ↦ ?_) (by simp)
      (fun p hp ↦ ?_)
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ((hreg _ hmrR).trans hmr).trans ((eval_ptr hb2 0).trans (BitVec.add_zero _)).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show (ptA P.r).eval env = env.base 5 + BitVec.ofInt 64 0
        rw [hb5, hz]
        exact E3.entry_eval hptr (E3.pageS_eval hrA ha32)
      · show (cellA 5 P.r).eval env = env.base 6 + BitVec.ofInt 64 0
        rw [hb6, hz]
        exact E3.cell_eval hpgp (E3.low16_eval hrA) (Nat.mod_lt _ (by decide))
  -- The cell's words, as the walk loads them.
  have hcell := H.mem.mem.pages.cell a hpg
  have hld28 : env.load 6 28 1 = BitVec.ofNat 64 (stateCode (s.mem.cells a).state) := by
    apply E1.load_of_wordAt; rw [hb6]; exact hcell.state
  have hlane : ∀ {off w : Nat}, WordAt m.dmem (cellAddr s.hm.pg a + BitVec.ofNat 64 off) 8 w →
      env.load 6 off 8 = BitVec.ofNat 64 w := fun hw ↦ by
    apply E1.load_of_wordAt; rw [hb6]; exact hw
  have hld0 := hlane (off := 0) (w := (s.mem.cells a).word.c0.lane.toNat)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0)
  have hld8 := hlane (off := 8) hcell.c1
  have hld16 := hlane (off := 16) hcell.c2
  have hsc := E3.Set.stateCode_lt (s.mem.cells a).state
  have hL : ∀ q : K, q.lane.toNat < 2 ^ 64 := fun q ↦ q.lane.toNat_lt
  have hE : ∀ {e : Sym}, laneSymOk P e = true → e.eval env = e.eval (c.env m1 [] [] 0) :=
    fun hok ↦ laneSym_eval hok hreg h.frame hnw
  have hL0 := laneC_eval (o := 0) (e := P.e0) hld0 (hL _) ((hE hl0).trans he0) (hL _)
  have hL8 := laneC_eval (o := 8) (e := P.e8) hld8 (hL _) ((hE hl8).trans he8) (hL _)
  have hL16 := laneC_eval (o := 16) (e := P.e16) hld16 (hL _) ((hE hl16).trans he16) (hL _)
  have hst2 : stateC.eval env = decide ((s.mem.cells a).state = .written) := by
    rw [show stateC.eval env = _ from E3.Set.state_eval hld28 hsc (v := 2) (by decide)]
    exact decide_eq_decide.mpr (E3.Set.stateCode_eq_two _)
  have hokL : ∀ lf ∈ lvL, lookLeafOk P lf = true := fun lf hlf ↦ List.all_eq_true.mp hcL lf hlf
  refine walk_cases hpl hwL hwf (fun lf hlf ↦ lookLeafOk_ret (hokL lf hlf) rfl) rfl hm
    fun lf hlf st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_
  have hlf' := hokL lf hlf
  unfold lookLeafOk at hlf'
  simp only [Bool.or_eq_true, Bool.and_eq_true, isStop, hasC, decide_eq_true_eq] at hlf'
  rcases hlf' with (hstop | ⟨⟨⟨hstop, hns⟩, hany⟩, hq'⟩) | hstore
  · -- The page's bound's panic: a stop.
    unfold stopLeaf at hstop
    split at hstop
    · rename_i l i he
      simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hstop
      rw [he] at hpc1
      exact .done _ (.inl ⟨l, hstop.1, hpc1.1⟩)
    · cases hstop
  · -- Another word written: `Mem::conflict`.
    rw [hstop] at hpc1
    have hw : (s.mem.cells a).state = .written := by
      have := cond_of hcs hns
      simp only [SBool.eval, Bool.not_eq_false'] at this
      rw [hst2] at this
      exact of_decide_eq_true this
    have hne : (s.mem.cells a).word ≠ v := by
      intro hwv
      subst hwv
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hany
      rcases hany with hc | hc | hc
      · have := cond_of hcs hc
        simp only [SBool.eval, Bool.not_eq_true'] at this
        rw [hL0] at this; simp at this
      · have := cond_of hcs hc
        simp only [SBool.eval, Bool.not_eq_true'] at this
        rw [hL8] at this; simp at this
      · have := cond_of hcs hc
        simp only [SBool.eval, Bool.not_eq_true'] at this
        rw [hL16] at this; simp at this
    obtain ⟨fl, hput⟩ := put_conflict s.mem hlt ⟨hw, hne⟩
    obtain ⟨hst1, -⟩ := h.quietM (E3.On.cell_wf h.on hpg _) hm1 hq' ((hreg _ hmrR).trans hmr)
      (fun x hx ↦ List.mem_append_left _ hx)
    exact ev_at hpc1 (put_conf hpl hC hbaby hW hst1 ha hlt hrr hmr hv hput)
  · -- The store.
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hnc⟩, hww⟩, h0⟩, h8⟩, h16⟩, hcnt⟩, hst⟩, hrsp⟩, hlk⟩, hk⟩ := hstore
    rw [hstop] at hpc1
    have hnot : ¬ ((s.mem.cells a).state = .written ∧ (s.mem.cells a).word ≠ v) := by
      rintro ⟨hw, hne⟩
      rcases hnc with hc | hc
      · have := cond_of hcs hc
        simp only [SBool.eval, Bool.not_eq_true'] at this
        rw [hst2] at this
        exact absurd hw (of_decide_eq_false this)
      · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          decide_eq_true_eq] at hc
        obtain ⟨c0, c8, c16⟩ := hc
        have e0 := cond_of hcs c0
        have e8 := cond_of hcs c8
        have e16 := cond_of hcs c16
        simp only [SBool.eval, Bool.not_eq_false'] at e0 e8 e16
        rw [hL0] at e0; rw [hL8] at e8; rw [hL16] at e16
        exact hne (E3.Set.word_eq (of_decide_eq_true e0) (of_decide_eq_true e8)
          (of_decide_eq_true e16))
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h0 h8 h16 hcnt
    have hvm := h.frame.wordE hnw hq hqF hv
    obtain ⟨hon1, hstep1, kl1, hfr1⟩ := h.on.store_leaf (q0 := P.q) (q8 := P.q + 8)
      (q16 := P.q + 16) hlt hm1 (beq_iff_eq.mp hrsp) hww h0
      (fun i hi ↦ by rw [show P.q + 8 + 8 = P.q + 16 by omega]; exact h8 i hi)
      (fun i hi ↦ by rw [show P.q + 16 + 8 = P.q + 24 by omega]; exact h16 i hi) hcnt
      (beq_iff_eq.mp hst) hvm.1 (by rw [← slot_plus]; exact hvm.2.1)
      (by rw [← slot_plus]; exact hvm.2.2)
    set s1 : LS := { s with mem := s.mem.setCell a { s.mem.cells a with word := v, state := .written } }
      with hs1
    have hreg1 : ∀ x ∈ P.rs, reg st1.data x = reg m x := fun x hx ↦
      keeps_regM hm1 hk ((hreg _ hmrR).trans hmr) hx
    have hst1 : PutSt c hl s0 L m0 P.rs m1 s1 st1.data :=
      ⟨h.on0, hon1, Step.trans h.on0 h.on h.step hstep1, h.keeps.trans (KeepsLocals.of_true kl1),
        h.same, fun x hx ↦ (hreg1 x hx).trans (h.regs x hx),
        fun p hp hn ↦ (hfr1 p (frame_of_walk hnw hp)).trans (h.frame p hp hn)⟩
    -- The `linked` flag.
    have hlkx : ∃ x, lf.S.reg P.lk = some x := by
      revert hlk
      cases lf.S.reg P.lk with
      | none => intro h'; cases h'
      | some x => intro _; exact ⟨x, rfl⟩
    obtain ⟨x, hx⟩ := hlkx
    have hlk' : CmpOp.apply .eq .W8 (reg st1.data P.lk) (BitVec.ofNat 64 1) =
        decide ((s.mem.cells a).state = .linked) := by
      rw [show reg st1.data P.lk = x.eval env from hm1.regs _ _ hx, lk_eval hld28 hsc hlk hx]
      exact decide_eq_decide.mpr (E3.Set.stateCode_eq_one _)
    refine ev_at hpc1 (put_after hpl hSp hbaby hW hst1 ha hrr hmr hv hlk' ?_)
    rw [put_store s.mem hlt hnot]
    by_cases hl2 : (s.mem.cells a).state = .linked
    · simp only [hl2, ↓reduceIte, decide_true]; rfl
    · simp only [hl2, ↓reduceIte, decide_false, Bool.false_eq_true]; rfl

omit [Host] in
/-- `growOk`, as propositions. -/
theorem growOk_spec {P : PutCode} {hl : Bool} {S : SState} (h : growOk P hl S = true) :
    writesWithin S [(0, 0, 8)] = true ∧ frameFree hl [] [(0, 0, 8)] = true ∧
      S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.reg P.mr) ∧
      S.reg .rsi = some (.reg P.r) ∧ keepsRegs (P.rs ++ P.rl) S = true := by
  simp only [growOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **`Mem::grow`** (from `iG`), `a` at or past `used`: the call, its return to the lookup with the
grown `Mem`, then `put_look`. -/
theorem put_growCall (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {P : PutCode} (hW : PutWalks P hl)
    {s0 s : LS} {m0 m1 : MachineData} (h : PutSt c hl s0 L m0 P.rs m1 s m1) {a : Nat} {v : E}
    (ha : a < maxCells) (hge : s.mem.used ≤ a)
    (hr : reg m1 P.r = BitVec.ofNat 64 a) (hrr : reg m1 P.rr = BitVec.ofNat 64 a)
    (hmr : reg m1 P.mr = c.ma) (hv : WordE m1.dmem (c.slot P.q) v)
    (he0 : P.e0.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c0.lane.toNat)
    (he8 : P.e8.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c1.lane.toNat)
    (he16 : P.e16.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c2.lane.toNat) :
    Eventually (step1 Host.exe) (PutPost c k hl s0 L m0 P m1 s a v)
      ⟨m1, Host.addrOf (k + P.iG)⟩ := by
  obtain ⟨hmrR, hrR, -, -, -, -, -, -, hcs, -⟩ := PutCode.wf_spec hW.wf
  obtain ⟨SG, hwG, hcG⟩ := hW.grow
  obtain ⟨SGR, hwGR, hcGR⟩ := hW.growRet
  have ha32 : a < 2 ^ 32 := by unfold maxCells at ha; omega
  have hwf : (c.env m1 [] [] (Host.addrOf (k + P.jG)).toBitVec).WFRo :=
    h.on.env_wf (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match (c.env m1 [] [] (Host.addrOf (k + P.jG)).toBitVec) putS0 m1 :=
    h.on.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hw1, hff1, hrsp1, hrdi1, hrsi1, hk1⟩ := growOk_spec hcG
  refine walk_then hpl hwG hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hrdi : reg st1.data .rdi = c.ma := (hm1.regs .rdi _ hrdi1).trans hmr
  have hrsiN : (reg st1.data .rsi).toNat = a := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi1]
    show (reg m1 P.r).toNat = a
    rw [hr, E1.toNat_ofNat_lt (by omega)]
  refine memCallE h.on hwf hm1 hrsp1 hw1 hff1 hpc1 (hG s.σ s.hm s.mem s.tb)
    (fun _ _ _ _ hP ↦ ⟨by rw [hrdi]; exact hP, by rw [hrsiN]; exact ha32, by rw [hrsiN]; exact hge⟩)
    (ret' := fun x' eb _ _ ↦ x' = s.mem.grow a ∧ eb = []) (Wc := fun _ ↦ False)
    (fun m' hQ ↦ ?_) (fun _ hp ↦ hp.elim) hbaby (fun st hs ↦ .done _ (.inl hs)) ?_
  · rw [hrdi, hrsiN] at hQ
    obtain ⟨hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hQ
    exact ⟨s.mem.grow a, [], hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, rfl⟩
  intro st2 hpc2 x' eb σ' hm' tb' hon hstep ⟨hx', heb⟩ _ hkeep hsv hfrm hs
  subst hx' heb
  obtain ⟨hst2, hreg2⟩ := h.of_call hm1 hk1 (fun x hx ↦ List.mem_append_left _ hx) hcs hon hstep
    ⟨rfl, rfl, rfl, rfl, rfl⟩ hkeep hsv hfrm (fun _ hp ↦ hp.elim) hs
  have hwf2 : (c.env st2.data [] [] 0).WFRo :=
    hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match (c.env st2.data [] [] 0) putS0 st2.data :=
    hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
  refine walk_then hpl hwGR hwf2 ⟨trivial, trivial⟩ hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  obtain ⟨hst3, hreg3⟩ := hst2.quiet hwf2 hm3 hcGR (fun x hx ↦ List.mem_append_left _ hx)
  have hlt : a < (s.mem.grow a).used := by
    simp [ProverAsm.Model.Execute.Mem.grow, ProverAsm.Model.Execute.Mem.reserve]
  refine ev_at hpc3 ((put_look hpl hC hSp hbaby hW hst3 ha hlt
    (fun x hx ↦ (hreg3 x hx).trans (hreg2 x hx)) hr hrr hmr hv he0 he8 he16).mono fun st hp ↦ PutPost.congr ?_ hp)
  exact (E2.put_grow s.mem v hge).symm

/-- **One inlined put** (`PutCellOk`). -/
theorem put_cell : PutCellOk := by
  intro k hpl c hG hC hSp hbaby P hl hW s0 s L m0 m1 h a v ha hr hrr hmr hv he0 he8 he16 i hi
  rcases hi with ⟨rfl, hlt⟩ | ⟨rfl, hge⟩
  · exact put_look hpl hC hSp hbaby hW h ha hlt (fun _ _ ↦ rfl) hr hrr hmr hv he0 he8 he16
  · exact put_growCall hpl hG hC hSp hbaby hW h ha hge hr hrr hmr hv he0 he8 he16

#guard_axioms put_cell

end

end ProverX64V3Clmul.Execute.WalkMem.E2
