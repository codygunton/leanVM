module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCall
public import ProverX64V3Clmul.Execute.WalkMem.E2.Model

/-!
# `walk::<Mem>`'s inlined `Machine::put` of one cell (x86-64): `put_cell`

- `put_look`: from the lookup (`iL`), the cell `a` below `used`: its page's bound's panic (a
  stop), another word written (`put_conf`), or the store (`On.store_leaf`) then `put_after`.
- `put_grow`: from `Mem::grow`'s block (`iG`), `a` at or past `used`: the call, its return to the
  lookup, then `put_look` with the grown `Mem`.
- `put_cellG : PutCellGOk` (the error tail either shape),
  `put_cell : PutCellOk`.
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

/-- **A lane's comparand** (`laneSymOk`) has the same value in any walk's environment at `m` as at
`m1`, the registers `rs ++ rl` and the frame above `R` but the calls' result kept. -/
theorem laneSym_eval {P : PutCode} (heo : P.eo + 112 ≤ frameBytes) {e : Sym}
    (hok : laneSymOk P e = true) {m1 m : MachineData}
    (hreg : ∀ x ∈ P.rs ++ P.rl, reg m x = reg m1 x) (hfr : FrameKeptAt c P.eo m1 m)
    (hnw : NoWrap (c.R - 8#64) frameBytes) {ex : List Region} {ro : List Nat} {ret : BitVec 64} :
    e.eval (c.env m ex ro ret) = e.eval (c.env m1 [] [] 0) := by
  unfold laneSymOk at hok
  split at hok
  · rename_i x
    exact hreg x (memR_iff.mp hok)
  · rfl
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨h0, h1⟩, h2⟩ := hok
    exact frameLoad_eval heo hfr hnw h0 h1 h2
  · cases hok

/-- **A value of `rk`** (`rkSymOk`) has the same value in any walk's environment at `m` as at
`m1`, as `laneSym_eval`. -/
theorem rkSym_eval {P : PutCode} (heo : P.eo + 112 ≤ frameBytes) {e : Sym}
    (hok : rkSymOk P e = true) {m1 m : MachineData}
    (hreg : ∀ x ∈ P.rs ++ P.rl, reg m x = reg m1 x) (hfr : FrameKeptAt c P.eo m1 m)
    (hnw : NoWrap (c.R - 8#64) frameBytes) {ex : List Region} {ro : List Nat} {ret : BitVec 64} :
    e.eval (c.env m ex ro ret) = e.eval (c.env m1 [] [] 0) := by
  unfold rkSymOk at hok
  split at hok
  · rename_i x
    simp only [Sym.eval, laneSym_eval heo hok hreg hfr hnw]
  · rename_i x
    simp only [Sym.eval, laneSym_eval heo hok hreg hfr hnw]
  · exact laneSym_eval heo hok hreg hfr hnw

section
variable [Kraken.Labels] {env : Env} {a : Nat}

omit [Host] in
/-- `a >> 16` in 32 bits (`movl; shrl $16`), of a value `a < 2^32`: its page. -/
theorem pageS_evalS {e : Sym} (h : e.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.bin .shr .W32 (.un .trunc .W32 e) (.lit 16)).eval env =
      BitVec.ofNat 64 (a / pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask, h,
    Nat.shiftRight_eq_div_pow, pageCells]
  omega

omit [Host] in
/-- `a & 0xffff` in 32 bits (`movzwl`), of a value `a`: its index in its page. -/
theorem low16_evalS {e : Sym} (h : e.eval env = BitVec.ofNat 64 a) :
    (Sym.un (.zext .W16) .W32 e).eval env = BitVec.ofNat 64 (a % pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, UnOp.apply, low, ext, Width.bits, h, pageCells]

end

/-- **A frame slot `16`-aligned** (`alignFactAt`): region `0`'s `o`, `o ≡ 8 (mod 16)`, is
`R + (o - 8)`, `R` `16`-aligned (`On`). -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.alignAt {s : LS} {m : MachineData}
    (h : On c s L m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} {o : Nat} (ho : o % 16 = 8) (hle : o ≤ frameBytes) :
    ((alignFactAt 0 o 16).1.eval (c.env m ex ro ret)).toNat < (alignFactAt 0 o 16).2 := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hal := h.align
  obtain ⟨hS, hR⟩ := h.stackN
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hF : frameBytes = 2696 := rfl
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [Env.base_eq hb0, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, hR8, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (b := 2 ^ 64) (by omega),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 2 ^ 64)]
  omega

/-- **`mr` holds the `Mem`** at a lookup's leaf (`memAt`), from the lookup's start `m` where the
lookup takes it there (`mrPre`). -/
theorem memAt_spec {P : PutCode} {m : MachineData} {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} {S : SState} {st : MachineData} (hm : Match (c.env m ex ro ret) S st)
    (hS : memAt P S = true) (hpre : P.mrPre = true → reg m P.mr = c.ma) :
    P.mrKept = true → reg st P.mr = c.ma := by
  intro hK
  have hb2 : (c.env m ex ro ret).regions[2]? = some (c.ma, memBytes) := rfl
  simp only [memAt, hK, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hS
  rcases hS with h1 | ⟨hp, h1⟩
  · exact (hm.regs _ _ h1).trans ((eval_ptr hb2 0).trans (BitVec.add_zero _))
  · exact (hm.regs _ _ h1).trans (hpre hp)

omit [Host] in
/-- `c.slot o` plus `n`. -/
theorem slot_plus (c : Ctx) (o n : Nat) : c.slot o + BitVec.ofNat 64 n = c.slot (o + n) := by
  unfold Ctx.slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- A test the leaf's conditions say false (`condFalse`). -/
theorem condFalse_of [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} (h : CondsOk env cs)
    {x : SBool} (hx : condFalse cs x = true) : x.eval env = false := by
  simp only [condFalse, hasC, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with hx | hx
  · have := cond_of h hx
    simp only [SBool.eval, Bool.not_eq_true'] at this
    exact this
  · exact cond_of h hx

omit [Host] in
/-- A test the leaf's conditions say true (`condTrue`). -/
theorem condTrue_of [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} (h : CondsOk env cs)
    {x : SBool} (hx : condTrue cs x = true) : x.eval env = true := by
  simp only [condTrue, hasC, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with hx | hx
  · have := cond_of h hx
    simp only [SBool.eval, Bool.not_eq_false'] at this
    exact this
  · exact cond_of h hx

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
    (hSp : MemSpreadSpec c.rt c.S) {P : PutCode} (hW : PutCore P hl) (hT : PutTail P)
    {s0 s : LS} {m0 m1 m : MachineData} (h : PutSt c hl s0 L m0 P.rs m1 s m P.eo) {a : Nat}
    {v : E} (ha : a < maxCells) (hlt : a < s.mem.used)
    (hreg : ∀ x ∈ P.rs ++ P.rl, reg m x = reg m1 x)
    (hr : P.r.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a)
    (hrr : P.rr.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a)
    (hmr : P.mrPre = true → reg m1 P.mr = c.ma) (hv : WordE m1.dmem (c.slot P.q) v)
    (hvS : WordE m1.dmem (c.slot P.qS) v)
    (he0 : P.e0.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c0.lane.toNat)
    (he8 : P.e8.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c1.lane.toNat)
    (he16 : P.e16.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c2.lane.toNat) :
    Eventually (step1 Host.exe) (PutPostF c k hl s0 L m0 P P.eo P.tE m1 s a v)
      ⟨m, Host.addrOf (k + P.iL)⟩ := by
  obtain ⟨hmrR, hrR, -, hal, hq, hqF, hl0, hl8, hl16, -, -, hrkOk, hres⟩ := PutCode.wf_spec hW.wf
  have heo := (PutCode.resOk_spec hres).2.1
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
  have hE : ∀ {e : Sym}, laneSymOk P e = true → e.eval env = e.eval (c.env m1 [] [] 0) :=
    fun hok ↦ laneSym_eval heo hok hreg h.frame hnw
  have hrA : P.r.eval env = BitVec.ofNat 64 a := (hE hrR).trans hr
  -- The `Mem` in `mr` at the lookup's start, where the lookup takes it there.
  have hpre : P.mrPre = true → reg m P.mr = c.ma := fun hp ↦ (hreg _ (hmrR.mp hp)).trans (hmr hp)
  have hmrK : ∀ {rs' : List Reg64}, (∀ x ∈ rs', x ∈ P.rs ++ P.rl) → P.mr ∈ rs' →
      reg m P.mr = c.ma := fun hsub hx ↦ hpre (hmrR.mpr (hsub _ hx))
  have hptr : env.load 2 8 8 = s.hm.pt.ptr :=
    (E3.mem_load (o := 8) H.mem.mem.pages.hdr.2).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgi : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have hpgp : env.load 5 0 8 = s.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hm : Match env P.lookS m := by
    refine h.on.handler_match (regs := if P.mrPre then [(P.mr, .ptr 2 0)] else []) (ws := [])
      (labs := []) (bd := P.al.map (alignFactAt 0 · 16))
      (al := [(ptAS P.r, 5, 0), (cellAS 5 P.r, 6, 0)]) (by simp) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
      (by simp) (fun p hp ↦ ?_)
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
      exact h.on.alignAt (hal o ho).1 (hal o ho).2
    · cases hp' : P.mrPre
      · simp [hp'] at hp
      · simp only [hp', ↓reduceIte, List.mem_singleton] at hp
        subst hp
        exact (hpre hp').trans ((eval_ptr hb2 0).trans (BitVec.add_zero _)).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show (ptAS P.r).eval env = env.base 5 + BitVec.ofInt 64 0
        rw [hb5, hz]
        exact E3.entry_eval hptr (pageS_evalS hrA ha32)
      · show (cellAS 5 P.r).eval env = env.base 6 + BitVec.ofInt 64 0
        rw [hb6, hz]
        exact E3.cell_eval hpgp (low16_evalS hrA) (Nat.mod_lt _ (by decide))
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
  rcases hlf' with (⟨-, hpgc⟩ | ⟨⟨⟨⟨hstop, hns⟩, hany⟩, hq'⟩, hmA⟩) | hstore
  · -- The page's bound's panic: dead, the cell's page in the table (`a < used`).
    exfalso
    have hlen : env.load 2 16 8 = BitVec.ofNat 64 s.mem.pages :=
      E3.mem_load (o := 16) H.mem.mem.pages.len
    have hp64 : s.mem.pages < 2 ^ 64 := by
      have := E1.wordAt_lt H.mem.mem.pages.len; simpa using this
    have hpq : a / pageCells < 2 ^ 64 := by unfold pageCells; omega
    have hlt' : (pageLtC P.r).eval env = true := by
      show CmpOp.apply .ult .W64 (Sym.eval env (.bin .shr .W32 (.un .trunc .W32 P.r) (.lit 16)))
        (env.load 2 16 8) = true
      rw [pageS_evalS hrA ha32, hlen]
      simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
        E1.toNat_ofNat_lt hpq, E1.toNat_ofNat_lt hp64]
      simpa using hpgi
    rcases hpgc with h1 | h1
    · have := cond_of hcs h1
      simp only [SBool.eval, hlt', Bool.not_true] at this
      cases this
    · have := cond_of hcs h1
      rw [hlt'] at this
      cases this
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
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hany
      rcases hany with hc | hc | hc
      · have := condFalse_of hcs hc
        rw [hL0] at this; simp at this
      · have := condFalse_of hcs hc
        rw [hL8] at this; simp at this
      · have := condFalse_of hcs hc
        rw [hL16] at this; simp at this
    obtain ⟨fl, hput⟩ := put_conflict s.mem hlt ⟨hw, hne⟩
    obtain ⟨hst1, -⟩ := h.quietM (E3.On.cell_wf h.on hpg _) hm1 hq'
      (hmrK fun _ hx ↦ List.mem_append_left _ hx) (fun _ hx ↦ hx)
    exact ev_at hpc1 (put_conf hpl hC hW hT hst1 ha hlt hrr (memAt_spec hm1 hmA hpre) hv hput)
  · -- The store.
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hnc⟩, hww⟩, h0⟩, h8⟩, h16⟩, hcnt⟩, hst⟩, hrsp⟩, hlk⟩, hk⟩, hmA⟩,
      hrkS⟩ := hstore
    rw [hstop] at hpc1
    have hnot : ¬ ((s.mem.cells a).state = .written ∧ (s.mem.cells a).word ≠ v) := by
      rintro ⟨hw, hne⟩
      rcases hnc with hc | hc
      · have := cond_of hcs hc
        simp only [SBool.eval, Bool.not_eq_true'] at this
        rw [hst2] at this
        exact absurd hw (of_decide_eq_false this)
      · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hc
        obtain ⟨c0, c8, c16⟩ := hc
        have e0 := condTrue_of hcs c0
        have e8 := condTrue_of hcs c8
        have e16 := condTrue_of hcs c16
        rw [hL0] at e0; rw [hL8] at e8; rw [hL16] at e16
        exact hne (E3.Set.word_eq (of_decide_eq_true e0) (of_decide_eq_true e8)
          (of_decide_eq_true e16))
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h0 h8 h16 hcnt
    have hvm := h.frame.wordE hnw hq hqF hv heo
    obtain ⟨hon1, hstep1, kl1, hfr1⟩ := h.on.store_leaf (q0 := P.q) (q8 := P.q + 8)
      (q16 := P.q + 16) hlt hm1 (beq_iff_eq.mp hrsp) hww h0
      (fun i hi ↦ by rw [show P.q + 8 + 8 = P.q + 16 by omega]; exact h8 i hi)
      (fun i hi ↦ by rw [show P.q + 16 + 8 = P.q + 24 by omega]; exact h16 i hi) hcnt
      (beq_iff_eq.mp hst) hvm.1 (by rw [← slot_plus]; exact hvm.2.1)
      (by rw [← slot_plus]; exact hvm.2.2)
    set s1 : LS := { s with mem := s.mem.setCell a { s.mem.cells a with word := v, state := .written } }
      with hs1
    have hreg1 : ∀ x ∈ P.rs, reg st1.data x = reg m x := fun x hx ↦
      keeps_regM hm1 hk (hmrK fun _ hx' ↦ List.mem_append_left _ hx') hx
    have hst1 : PutSt c hl s0 L m0 P.rs m1 s1 st1.data P.eo :=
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
    -- The registers `rk`, their values at the put's start.
    have hrkA : ∀ p ∈ P.rk, reg st1.data p.1 = p.2.eval (c.env m1 [] [] 0) := fun p hp ↦ by
      have h1 : (lf.S.reg p.1 == some p.2) = true := List.all_eq_true.mp hrkS p hp
      rw [show reg st1.data p.1 = p.2.eval env from hm1.regs _ _ (beq_iff_eq.mp h1)]
      exact rkSym_eval heo (hrkOk p hp).2 hreg h.frame hnw
    refine ev_at hpc1 (put_after hpl hSp hW hT hst1 ha hrr (memAt_spec hm1 hmA hpre) hvS hrkA hlk' ?_)
    rw [put_store s.mem hlt hnot]
    by_cases hl2 : (s.mem.cells a).state = .linked
    · simp only [hl2, ↓reduceIte, decide_true]; rfl
    · simp only [hl2, ↓reduceIte, decide_false, Bool.false_eq_true]; rfl

omit [Host] in
/-- `growOk`, as propositions. -/
theorem growOk_spec {P : PutCode} {hl : Bool} {S : SState} (h : growOk P hl S = true) :
    writesWithin S [(0, 0, 8)] = true ∧ frameFree hl [] [(0, 0, 8)] = true ∧
      S.reg .rsp = some (.ptr 0 0) ∧
      (S.reg .rdi = some (.ptr 2 0) ∨ (P.mrPre = true ∧ S.reg .rdi = some (.reg P.mr))) ∧
      S.reg .rsi = some P.r ∧ keepsRegs (P.rs ++ P.rl) S = true ∧ savedOk P (·.2.2) S = true := by
  simp only [growOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **`Mem::grow`** (from `iG`), `a` at or past `used`: the call, its return to the lookup with the
grown `Mem`, then `put_look`. -/
theorem put_growCall (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    {P : PutCode} (hW : PutCore P hl) (hT : PutTail P) (hWG : PutGrowWalks P hl)
    {s0 s : LS} {m0 m1 : MachineData} (h : PutSt c hl s0 L m0 P.rs m1 s m1 P.eo) {a : Nat}
    {v : E} (ha : a < maxCells) (hge : s.mem.used ≤ a)
    (hr : P.r.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a)
    (hrr : P.rr.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a)
    (hmr : P.mrPre = true → reg m1 P.mr = c.ma) (hv : WordE m1.dmem (c.slot P.q) v)
    (hvS : WordE m1.dmem (c.slot P.qS) v)
    (he0 : P.e0.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c0.lane.toNat)
    (he8 : P.e8.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c1.lane.toNat)
    (he16 : P.e16.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c2.lane.toNat) :
    Eventually (step1 Host.exe) (PutPostF c k hl s0 L m0 P P.eo P.tE m1 s a v)
      ⟨m1, Host.addrOf (k + P.iG)⟩ := by
  obtain ⟨-, hrR, -, -, -, -, -, -, -, hcs, -, -, hres⟩ := PutCode.wf_spec hW.wf
  obtain ⟨-, heo, hff⟩ := PutCode.resOk_spec hres
  obtain ⟨SG, hwG, hcG⟩ := hWG.grow
  obtain ⟨SGR, hwGR, hcGR⟩ := hWG.growRet
  have ha32 : a < 2 ^ 32 := by unfold maxCells at ha; omega
  have hwf : (c.env m1 [] [] (Host.addrOf (k + P.jG)).toBitVec).WFRo :=
    h.on.env_wf (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match (c.env m1 [] [] (Host.addrOf (k + P.jG)).toBitVec) putS0 m1 :=
    h.on.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hw1, hff1, hrsp1, hrdi1, hrsi1, hk1, hsv1⟩ := growOk_spec hcG
  refine walk_then hpl hwG hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hb2 : (c.env m1 [] [] (Host.addrOf (k + P.jG)).toBitVec).regions[2]? =
    some (c.ma, memBytes) := rfl
  have hrdi : reg st1.data .rdi = c.ma := by
    rcases hrdi1 with h1 | ⟨hp, h1⟩
    · exact (hm1.regs .rdi _ h1).trans ((eval_ptr hb2 0).trans (BitVec.add_zero _))
    · exact (hm1.regs .rdi _ h1).trans (hmr hp)
  have hrJ : P.r.eval (c.env m1 [] [] (Host.addrOf (k + P.jG)).toBitVec) =
      P.r.eval (c.env m1 [] [] 0) :=
    laneSym_eval heo hrR (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) h.on.frame_noWrap
  have hrsiN : (reg st1.data .rsi).toNat = a := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi1, hrJ, hr, E1.toNat_ofNat_lt (by omega)]
  refine memCallE h.on hwf hm1 hrsp1 hw1 hff1 hpc1 ((hG s.σ s.hm s.mem s.tb).at _)
    (fun _ _ _ _ hP ↦ ⟨by rw [hrdi]; exact hP, by rw [hrsiN]; exact ha32, by rw [hrsiN]; exact hge⟩)
    (ret' := fun x' eb _ _ ↦ x' = s.mem.grow a ∧ eb = []) (Wc := fun _ ↦ False)
    (fun m' hQ ↦ ?_) (fun _ hp ↦ hp.elim) (fun st hs ↦ .done _ (PutPostF.stop (.inl hs))) ?_
  · rw [hrdi, hrsiN] at hQ
    obtain ⟨hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hQ
    exact ⟨s.mem.grow a, [], hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, rfl⟩
  intro st2 hpc2 x' eb σ' hm' tb' hon hstep ⟨hx', heb⟩ _ hkeep hsv hfrm hs
  subst hx' heb
  have hwf2 : (c.env st2.data [] [] 0).WFRo :=
    hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match (c.env st2.data [] [] 0) putS0 st2.data :=
    hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
  refine walk_then hpl hwGR hwf2 ⟨trivial, trivial⟩ hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  obtain ⟨hst3, hreg3, -⟩ := h.of_callSv hm1 hk1 (fun x hx ↦ List.mem_append_left _ hx) hcs.1
    (fun t ht ↦ (hcs.2.1 t ht).2) hsv1 hon hstep ⟨rfl, rfl, rfl, rfl, rfl⟩ hkeep hsv hfrm
    (fun _ hp ↦ hp.elim) hs heo (hff hl) hwf2 hm3 hcGR
  have hlt : a < (s.mem.grow a).used := by
    simp [ProverAsm.Model.Execute.Mem.grow, ProverAsm.Model.Execute.Mem.reserve]
  refine ev_at hpc3 ((put_look hpl hC hSp hW hT hst3 ha hlt
    hreg3 hr hrr hmr hv hvS he0 he8 he16).mono
      fun st hp ↦ PutPostF.congr ?_ hp)
  exact (E2.put_grow s.mem v hge).symm

/-- **One inlined put, with `rk`** (`PutCellGOk`). -/
theorem put_cellG : PutCellGOk := by
  intro k hpl c hG hC hSp P hl hW hT s0 s L m0 m1 h a v ha hr hrr hmr hv hvS he0 he8 he16 i hi
  rcases hi with ⟨rfl, hlt⟩ | ⟨rfl, hge, hWG⟩
  · exact put_look hpl hC hSp hW hT h ha hlt (fun _ _ ↦ rfl) hr hrr hmr hv hvS he0 he8 he16
  · exact put_growCall hpl hG hC hSp hW hT hWG h ha hge hr hrr hmr hv hvS he0 he8 he16

/-- **One inlined put** (`PutCellOk`): its calls' result at `144(%rsp)` (`resOk`, its tails not
direct). -/
theorem put_cell : PutCellOk := by
  intro k hpl c hG hC hSp P hl hW s0 s L m0 m1 h a v ha hr hrr hmr hv hvS he0 he8 he16 i hi
  have he : P.eo = 144 :=
    (PutCode.resOk_spec (PutCode.wf_spec hW.wf).2.2.2.2.2.2.2.2.2.2.2.2).1.resolve_left
      (by rw [hW.nDirect]; decide)
  have := (put_cellG k hpl c hG hC hSp P hl hW.toPutCore hW.tail s0 s L m0 m1 (he ▸ h) a v ha hr
    hrr hmr hv hvS he0 he8 he16 i (hi.imp_right fun h ↦ ⟨h.1, h.2.1, h.2.2.toPutGrowWalks⟩)).mono
    fun _ h ↦ h.1
  rwa [he, hW.tExit] at this

#guard_axioms put_cellG
#guard_axioms put_cell

end

end ProverX64V3Clmul.Execute.WalkMem.E2
