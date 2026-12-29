module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.ErrPath
public import ProverX64V3Clmul.Execute.WalkMem.E3.Cell
public import ProverAsm.Runtime.X64.Reserve

/-!
# `walk::<Mem>`'s `FieldLimbs` handler (x86-64): `Mem::get` and `run`'s check

At 914 the value's cell `fp + value` is below `MAX_CELLS`. `Mem::get` (`w914`) reads it below
`used` (918: the page's entry and the cell, `w918`) or takes `Cell::UNWRITTEN`'s word (1752,
`w1752`); either way the word's lanes go to RBP, RBX and slot `112`, and `run(fp, base, len)`'s
check sends the handler to the first limb (1781) or to `ExecError::new` (1768). `get_step`: from
`AtCell` at 914, `GotWord` or a stop. `err2_step`: from `GotWord` at 1768, `HintPost`'s error
branch or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint maxCells Cell runHint)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)

@[expose] public section

/-! ## The values the walks compute -/

section
variable [Kraken.Labels] {env : Env}

/-- A 64-bit sum of two numbers. -/
theorem add_eval {e1 e2 : Sym} {a b : Nat} (h1 : e1.eval env = BitVec.ofNat 64 a)
    (h2 : e2.eval env = BitVec.ofNat 64 b) :
    (Sym.bin .add .W64 e1 e2).eval env = BitVec.ofNat 64 (a + b) := by
  show BinOp.apply .add .W64 (e1.eval env) (e2.eval env) = _
  rw [h1, h2]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

/-- An unsigned compare with a literal. -/
theorem ult_lit_eval {e : Sym} {a l : Nat} (h : e.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 64)
    (hl : l < 2 ^ 64) : (SBool.cmp .ult .W64 e (.lit l)).eval env = decide (a < l) := by
  show CmpOp.apply .ult .W64 (e.eval env) (BitVec.ofNat 64 l) = _
  rw [h]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hl]

/-- **`Mem::get`'s test**: `used ≤ cell`, the cell in RAX. -/
theorem usedC_eval {used cell : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : env.regs .rax = BitVec.ofNat 64 cell) (hcl : cell < 2 ^ 32) :
    usedC.eval env = decide (used ≤ cell) := by
  have ht : (Sym.un .trunc .W32 (.reg .rax)).eval env = BitVec.ofNat 64 cell := by
    apply BitVec.eq_of_toNat_eq
    simp [Sym.eval, UnOp.apply, low, ext, Width.bits, hc]
    omega
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 (.reg .rax)).eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 (.reg .rax)).eval env)) = _
  rw [ht, hu]
  have hcl' : cell < 2 ^ 64 := by omega
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
    Nat.mod_eq_of_lt hcl']
  by_cases h : used = cell
  · subst h; simp
  · have hne : (BitVec.ofNat 64 used == BitVec.ofNat 64 cell) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
        Nat.mod_eq_of_lt hcl'] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

/-- **The `cmove`'s test at 918**: the cell's address is not null. -/
theorem nullC_eval {a : BitVec 64} (h : (cellA 5 .rax).eval env = a) (ha : a ≠ 0) :
    nullC.eval env = false := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((cellA 5 .rax).eval env)
    ((cellA 5 .rax).eval env)) (BitVec.ofNat 64 0) = false
  rw [h]
  simp [CmpOp.apply, BinOp.apply]
  exact ha

/-- The `cmove`'s value, the cell's address not null. -/
theorem sel_eval {x y : Sym} (h : nullC.eval env = false) :
    (Sym.ite nullC x y).eval env = y.eval env := by
  show (if nullC.eval env then x.eval env else y.eval env) = _
  rw [h]; rfl

end

/-! ## The model's word -/

section
variable {T : Type}

/-- `Mem::get` of a cell below `used`: its word. -/
theorem word_of_lt {x : ProverAsm.Model.Execute.Mem T} {a : Nat} (h : a < x.used) :
    x.word a = (x.cells a).word := by
  simp [ProverAsm.Model.Execute.Mem.word, ProverAsm.Model.Execute.Mem.covered, h]

/-- `Mem::get` of a cell at or past `used`: `0`. -/
theorem word_of_ge {x : ProverAsm.Model.Execute.Mem T} {a : Nat} (h : x.used ≤ a) :
    x.word a = 0 := by
  simp [ProverAsm.Model.Execute.Mem.word, ProverAsm.Model.Execute.Mem.covered, Nat.not_lt.mpr h]

end

/-! ## Past `Mem::get` -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **A frame slot a leaf wrote**: its newest writes to region `0`'s bytes `o + 8` to `o + 16`
are the bytes of `e`; the slot `o` holds `e`'s value. -/
theorem Match.slotWord {m' : MachineData} {env : Env} {S : SState} (hm : Match env S m')
    (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes)) {o : Nat} (ho : o + 16 ≤ frameBytes)
    {e : Sym} (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (e, i)) :
    WordAt m'.dmem (c.slot o) 8 (e.eval env).toNat := by
  have hB := hm.bytesAt_write hb0 (o := o + 8) (n := 8) (by omega) hw
  have e0 : c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := by
    simpa using (c.slot_add o 0).symm
  rw [e0] at hB
  exact ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes fun i hi ↦ by
    have := hB i (by simpa using hi)
    simpa using this

/-- **Past `Mem::get` and `run`'s check**, from the entry `m` with the loop at `s`: the loop still
at `s` (`On`), the locals kept, a `Step` from `m`; R15 the run's base `fp + base`, R14 `len`, the
word `v`'s lanes in RBP, RBX and slot `112`; at 1781 with the run within `MAX_CELLS`, or at 1768
past it. -/
def GotWord (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (fp base len : Nat) (v : E)
    (st : MachineState) : Prop :=
  On c s L st.data ∧ KeepsLocals c true m st.data ∧ Step c s s [] m st.data ∧
    reg st.data .r15 = BitVec.ofNat 64 (fp + base) ∧ reg st.data .r14 = BitVec.ofNat 64 len ∧
    (reg st.data .rbp).toNat = v.c0.lane.toNat ∧ (reg st.data .rbx).toNat = v.c1.lane.toNat ∧
    WordAt st.data.dmem (c.slot 112) 8 v.c2.lane.toNat ∧
    ((st.pc = Host.addrOf (k + 1781) ∧ fp + base + len ≤ maxCells) ∨
      (st.pc = Host.addrOf (k + 1768) ∧ maxCells < fp + base + len))

/-- **The run's leaf**: from the loop at `s` at `m1` (memory as at the entry `m`), a leaf of the
walk from 918 or 1752 whose RSP is `R`, which wrote only slot `112` (`frameFree`) and whose R15,
R14, RBP, RBX and slot `112` hold the run's base, `len` and `v`'s lanes, with the run's check
`hc`, is `GotWord`. -/
theorem got_leaf {ex : List Region} {ro : List Nat} {ret : BitVec 64} {m1 : MachineData}
    (hon : On c s L m1) (hd : m1.dmem = m.dmem) (hr : rspOf m1 = rspOf m)
    (hwf : (c.env m1 ex ro ret).WFRo) {S : SState} {st : MachineState}
    (hm : Match (c.env m1 ex ro ret) S st.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hww : writesWithin S [(0, 120, 128)] = true) (hff : frameFree true ro [(0, 120, 128)] = true)
    {fp base len : Nat} {v : E} {e15 e14 eBp eBx e112 : Sym}
    (h15 : S.reg .r15 = some e15) (v15 : e15.eval (c.env m1 ex ro ret) = BitVec.ofNat 64 (fp + base))
    (h14 : S.reg .r14 = some e14) (v14 : e14.eval (c.env m1 ex ro ret) = BitVec.ofNat 64 len)
    (hBp : S.reg .rbp = some eBp) (vBp : (eBp.eval (c.env m1 ex ro ret)).toNat = v.c0.lane.toNat)
    (hBx : S.reg .rbx = some eBx) (vBx : (eBx.eval (c.env m1 ex ro ret)).toNat = v.c1.lane.toNat)
    (h112 : ∀ i < 8, findWrite 0 (120 + i) S.mem = some (e112, i))
    (v112 : (e112.eval (c.env m1 ex ro ret)).toNat = v.c2.lane.toNat)
    (hpc : (st.pc = Host.addrOf (k + 1781) ∧ fp + base + len ≤ maxCells) ∨
      (st.pc = Host.addrOf (k + 1768) ∧ maxCells < fp + base + len)) :
    GotWord c k s L m fp base len v st := by
  obtain ⟨hon', kl, hstep⟩ := hon.leaf hwf hm hrsp hww hff
  have hb0 : (c.env m1 ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  refine ⟨hon', kl.congr hd.symm, hstep.congr hd.symm hr.symm, ?_, ?_, ?_, ?_, ?_, hpc⟩
  · rw [show reg st.data .r15 = _ from hm.regs .r15 _ h15, v15]
  · rw [show reg st.data .r14 = _ from hm.regs .r14 _ h14, v14]
  · rw [show reg st.data .rbp = _ from hm.regs .rbp _ hBp, vBp]
  · rw [show reg st.data .rbx = _ from hm.regs .rbx _ hBx, vBx]
  · have := Match.slotWord hm hb0 (o := 112) (by decide) h112
    rwa [v112] at this

/-- **`Mem::get` and `run`'s check**: from `AtCell` at 914, the cell below `MAX_CELLS`, a stop
(`run`'s page bound's panic) or `GotWord` of the cell's word. -/
theorem get_step (hpl : Placed ExecuteMem.code k) {value base len : Nat}
    (H : HintPre c s L i n hp sp (.fieldLimbs value base len) sid m) {st0 : MachineState}
    (hA : AtCell k m (s.r.fp + value) st0) (hpc : st0.pc = Host.addrOf (k + 914))
    (hlt : s.r.fp + value < maxCells) :
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨
      GotWord c k s L m s.r.fp base len (s.mem.word (s.r.fp + value)) st) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, hrbp0, hr140, hrax0, -⟩ := hA
  have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
  have Hh := H.on.held
  have hF : fieldLimbsFields m.dmem (hintAt hp i) value base len := H.hint.1
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt Hh.fp; simpa using this
  have hbLt : base < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have hlLt : len < 2 ^ 32 := by have := lt_of_wordAt hF.2.2; simpa using this
  have hcl : s.r.fp + value < 2 ^ 32 := by unfold maxCells at hlt; omega
  have hul : s.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  -- The hint and `Cell::UNWRITTEN` as read-only regions.
  have hint_ok : ∀ {d : DataMem}, d = m.dmem → (Mapped d (hintAt hp i) 40 ∧
      NoWrap (hintAt hp i) 40) ∧ ∀ r ∈ c.fixedRegs, Apart (hintAt hp i) 40 r.1 r.2 := by
    rintro d rfl; exact H.hint_ok
  -- The words every walk below loads: `fp` (slot `48`), the hint's `base` and `len`.
  have loadFp : ∀ {m1 : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64},
      m1.dmem = m.dmem → (c.env m1 ex ro ret).load 0 56 8 = BitVec.ofNat 64 s.r.fp := by
    intro m1 ex ro ret hd
    exact E3.slot_load (o := 48) (by rw [hd]; exact H.iter.2.2.2.2.1)
  have loadHint : ∀ {env : Env} {j o v : Nat}, env.base j = hintAt hp i → env.mem0 = m.dmem →
      WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) 4 v → env.load j o 4 = BitVec.ofNat 64 v := by
    intro env j o v hb hm hw
    exact load_of_wordAt hb (by rw [hm]; exact hw)
  have runSum : ∀ {env : Env} {j : Nat}, env.load 0 56 8 = BitVec.ofNat 64 s.r.fp →
      env.base j = hintAt hp i → env.mem0 = m.dmem →
      (Sym.bin .add .W64 (.load 0 56 8) (.load j 8 4)).eval env =
        BitVec.ofNat 64 (s.r.fp + base) ∧
      (Sym.load j 12 4).eval env = BitVec.ofNat 64 len ∧
      (runC j).eval env = decide (s.r.fp + base + len < 268435457) := by
    intro env j hfp hb hm
    have h8 := loadHint (o := 8) hb hm hF.2.1
    have h12 := loadHint (o := 12) hb hm hF.2.2
    have hs := add_eval (env := env) (e1 := .load 0 56 8) (e2 := .load j 8 4) hfp h8
    exact ⟨hs, h12, ult_lit_eval (add_eval hs h12) (by omega) (by decide)⟩
  have runPc : ∀ {st : MachineState} {b : Bool},
      decide (s.r.fp + base + len < 268435457) = b →
      (b = true → st.pc = Host.addrOf (k + 1781)) → (b = false → st.pc = Host.addrOf (k + 1768)) →
      (st.pc = Host.addrOf (k + 1781) ∧ s.r.fp + base + len ≤ maxCells) ∨
        (st.pc = Host.addrOf (k + 1768) ∧ maxCells < s.r.fp + base + len) := by
    intro st b hb h1 h2
    cases b
    · exact .inr ⟨h2 rfl, by have := of_decide_eq_false hb; unfold maxCells; omega⟩
    · exact .inl ⟨h1 rfl, by have := of_decide_eq_true hb; unfold maxCells; omega⟩
  -- `w914`: the test `used ≤ cell`.
  set env0 := c.env st0.data (hintEx hp i) [5] 0 with henv0
  have hb05 : env0.regions[5]? = some (hintAt hp i, 40) := rfl
  have hwf0 : env0.WFRo := hon0.env_wf_ro (fun e he ↦ by
      rw [hintEx, List.mem_singleton] at he; subst he; exact hint_ok hd0)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm0 : Match env0 sEnt st0.data := by
    refine hon0.handler_match (regs := [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)]) (ws := []) (al := [])
      (labs := []) (bd := []) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) ?_ (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact hr140.trans (H.r14.trans ((eval_ptr hb05 0).trans (BitVec.add_zero _)).symm)
    · exact hrbp0.trans (H.rbp.trans ((eval_ptr (c.env_base_fixed st0.data (hintEx hp i) [5] 0
        (j := 2) rfl) 0).trans (BitVec.add_zero _)).symm)
  obtain ⟨hmem1, hrax1, hrbp1, hr141, hrsp1⟩ := w914_leaf
  have hused : env0.load 2 736 8 = BitVec.ofNat 64 s.mem.used :=
    E3.mem_load (o := 736) (by rw [hd0]; exact Hh.mem.mem.used)
  have hu := usedC_eval (env := env0) hused hul hrax0 hcl
  refine walk_then hpl w914 hwf0 ⟨trivial, trivial, trivial⟩ hpc hm0
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hon0.leaf_quiet hwf0 hm1 hmem1 hrsp1
    have hd1m : st1.data.dmem = m.dmem := hd1.trans hd0
    have hr1m : rspOf st1.data = rspOf m := hr1.trans hrsp0
    have hrax : reg st1.data .rax = BitVec.ofNat 64 (s.r.fp + value) := by
      rw [show reg st1.data .rax = _ from hm1.regs .rax _ hrax1]
      apply BitVec.eq_of_toNat_eq
      simp [Sym.eval, UnOp.apply, low, ext, Width.bits, show env0.regs .rax = _ from hrax0]
      omega
    have hr14 : reg st1.data .r14 = hintAt hp i :=
      (hm1.regs .r14 _ hr141).trans ((eval_ptr hb05 0).trans (BitVec.add_zero _))
    have hc1' : usedC.eval env0 = _ := hc1
    rw [hu] at hc1'
  · -- 1752: the cell at or past `used`, `Cell::UNWRITTEN`'s word.
    have hge : s.mem.used ≤ s.r.fp + value := of_decide_eq_true hc1'
    rw [word_of_ge hge]
    set env1 := c.env st1.data (hintEx hp i ++ [(addrOf zeroWordLabel, 24)]) [5, 6] 0 with henv1
    have hb15 : env1.regions[5]? = some (hintAt hp i, 40) := rfl
    have hb16 : env1.regions[6]? = some (addrOf zeroWordLabel, 24) := rfl
    have hwf1 : env1.WFRo := hon1.env_wf_ro (fun e he ↦ by
        simp only [hintEx, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at he
        rcases he with rfl | rfl
        · exact hint_ok hd1m
        · exact hon1.roData_ok zeroWord_mem_roData)
      (fun j hj ↦ by simp [hintEx] at hj; interval_cases j <;> simp)
    have hm1' : Match env1 s1752 st1.data := by
      refine hon1.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := [])
        (labs := [(zeroWordLabel, 6)]) (bd := []) (fun l hl ↦ ?_)
        (fun _ h ↦ absurd h List.not_mem_nil) ?_ (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil)
      · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb16
      · intro p hp'
        simp only [List.mem_singleton] at hp'
        subst hp'
        exact hr14.trans ((eval_ptr hb15 0).trans (BitVec.add_zero _)).symm
    have hZ : ∀ j < 3, env1.load 6 (8 * j) 8 = BitVec.ofNat 64 0 := fun j hj ↦
      load_of_wordAt (Env.base_eq hb16) (by
        show WordAt st1.data.dmem _ _ _; rw [hd1m]; exact Hh.wconsts.2.2.2.2.1.2.2.1 j hj)
    obtain ⟨hR15, hR14, hRbp, hRbx, hRsp, h112, hww, hff⟩ := w1752_leaf
    obtain ⟨vs, v14, vc⟩ := runSum (env := env1) (j := 5) (loadFp hd1m)
      (Env.base_eq hb15) hd1m
    refine walk_then hpl w1752 hwf1 ⟨trivial, trivial, trivial⟩ hpc1 hm1'
      ⟨fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ .done _ (.inr ?_),
        fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ .done _ (.inr ?_), trivial⟩
    all_goals
      have hc2' : (runC 5).eval env1 = _ := hc2
      rw [vc] at hc2'
      refine got_leaf hon1 hd1m hr1m hwf1 hm2 hRsp hww hff hR15 vs hR14 v14 hRbp ?_ hRbx ?_ h112
        ?_ (runPc hc2' (fun hb ↦ by first | exact hpc2 | exact absurd hb (by decide))
          fun hb ↦ by first | exact hpc2 | exact absurd hb (by decide))
      · rw [show (Sym.load 6 0 8).eval env1 = _ from hZ 0 (by decide)]; simp
      · rw [show (Sym.load 6 8 8).eval env1 = _ from hZ 1 (by decide)]; simp
      · rw [show (Sym.load 6 16 8).eval env1 = _ from hZ 2 (by decide)]; simp
  · -- 918: the cell below `used`, read from its page.
    have hlu : s.r.fp + value < s.mem.used := Nat.lt_of_not_le (of_decide_eq_false hc1')
    rw [word_of_lt hlu]
    set a := s.r.fp + value with ha
    have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlu Hh.mem.mem.usedLe
    have hpgi : a / pageCells < s.mem.pages := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
    obtain ⟨-, -, hnz⟩ := E3.On.cellEx_ok hon1 hpg
    set env2 := c.env st1.data (E3.cellEx s.hm a ++ [(hintAt hp i, 40),
      (addrOf zeroWordLabel, 24)]) [5, 6, 7, 8] (Host.addrOf (k + 8090)).toBitVec with henv2
    have hb25 : env2.regions[5]? =
        some (s.hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells)), 8) := rfl
    have hb26 : env2.regions[6]? = some (cellAddr s.hm.pg a, 32) := rfl
    have hb27 : env2.regions[7]? = some (hintAt hp i, 40) := rfl
    have hb28 : env2.regions[8]? = some (addrOf zeroWordLabel, 24) := rfl
    have hwf2 : env2.WFRo := E3.On.cell_wf_ro hon1 hpg (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hint_ok hd1m
        · exact hon1.roData_ok zeroWord_mem_roData)
      (fun j hj ↦ by simp at hj; interval_cases j <;> simp) _
    have hrax2 : env2.regs .rax = BitVec.ofNat 64 a := hrax
    have hptr : env2.load 2 8 8 = s.hm.pt.ptr :=
      (E3.mem_load (o := 8) (by rw [hd1m]; exact Hh.mem.mem.pages.hdr.2)).trans
        (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have hpgp : env2.load 5 0 8 = s.hm.pg (a / pageCells) := by
      refine (load_of_wordAt (v := (s.hm.pg (a / pageCells)).toNat) (Env.base_eq hb25) ?_).trans
        (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      show WordAt st1.data.dmem _ _ _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hd1m]
      exact Hh.mem.mem.pages.ptr _ hpgi
    have hcellA : (cellA 5 .rax).eval env2 = cellAddr s.hm.pg a :=
      E3.cell_eval hpgp (E3.low16_eval hrax2) (Nat.mod_lt _ (by decide))
    have hm2 : Match env2 s918 st1.data := by
      refine hon1.handler_match (regs := [(.r14, .ptr 7 0), (.rbp, .ptr 2 0)]) (ws := [])
        (al := [(ptA .rax, 5, 0), (cellA 5 .rax, 6, 0)]) (labs := [(zeroWordLabel, 8)]) (bd := [])
        (fun l hl ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) ?_
        (fun _ h ↦ absurd h List.not_mem_nil) ?_
      · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb28
      · intro p hp'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · exact hr14.trans ((eval_ptr hb27 0).trans (BitVec.add_zero _)).symm
        · rw [show st1.data.regs.get64 .rbp = _ from hm1.regs .rbp _ hrbp1]
          exact (eval_ptr (c.env_base_fixed st0.data (hintEx hp i) [5] 0 (j := 2) rfl) 0).trans
            (eval_ptr (c.env_base_fixed st1.data _ [5, 6, 7, 8] _ (j := 2) rfl) 0).symm
      · intro p hp'
        have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · show (ptA .rax).eval env2 = env2.base 5 + BitVec.ofInt 64 0
          rw [Env.base_eq hb25, hz]
          exact E3.entry_eval hptr (E3.pageS_eval hrax2 hcl)
        · show (cellA 5 .rax).eval env2 = env2.base 6 + BitVec.ofInt 64 0
          rw [Env.base_eq hb26, hz]
          exact hcellA
    have hnull := nullC_eval hcellA hnz
    have hcell := Hh.mem.mem.pages.cell a hpg
    have hlane : ∀ {o w : Nat}, WordAt m.dmem (cellAddr s.hm.pg a + BitVec.ofNat 64 o) 8 w →
        env2.load 6 o 8 = BitVec.ofNat 64 w := fun hw ↦
      load_of_wordAt (Env.base_eq hb26) (by show WordAt st1.data.dmem _ _ _; rw [hd1m]; exact hw)
    have hl0 := hlane (o := 0) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0)
    have hl8 := hlane (o := 8) hcell.c1
    have hl16 := hlane (o := 16) hcell.c2
    have hL64 : ∀ q : K, q.lane.toNat < 2 ^ 64 := fun q ↦ q.lane.toNat_lt
    obtain ⟨hR15, hR14, hRbp, hRbx, hRsp, h112, hww, hff⟩ := w918_leaf
    obtain ⟨vs, v14, vc⟩ := runSum (env := env2) (j := 7) (loadFp hd1m)
      (Env.base_eq hb27) hd1m
    refine walk_then hpl w918 hwf2 ⟨rfl, trivial, trivial, trivial⟩ hpc1 hm2
      ⟨fun st ⟨_, ⟨hc, _⟩, _⟩ ↦ (hon1.page_dead hc hpg (E3.pageS_eval hrax2 hcl)).elim,
        fun st2 ⟨hm3, ⟨hc2, _, _⟩, hpc2⟩ ↦ .done _ (.inr ?_),
        fun st2 ⟨hm3, ⟨hc2, _, _⟩, hpc2⟩ ↦ .done _ (.inr ?_), trivial⟩
    all_goals
      have hc2' : (runC 7).eval env2 = _ := hc2
      rw [vc] at hc2'
      refine got_leaf hon1 hd1m hr1m hwf2 hm3 hRsp hww hff hR15 vs hR14 v14 hRbp ?_ hRbx ?_ h112
        ?_ (runPc hc2' (fun hb ↦ by first | exact hpc2 | exact absurd hb (by decide))
          fun hb ↦ by first | exact hpc2 | exact absurd hb (by decide))
      · rw [sel_eval hnull, show (Sym.load 6 0 8).eval env2 = _ from hl0]
        exact E1.toNat_ofNat_lt (hL64 _)
      · rw [sel_eval hnull, show (Sym.load 6 8 8).eval env2 = _ from hl8]
        exact E1.toNat_ofNat_lt (hL64 _)
      · rw [sel_eval hnull, show (Sym.load 6 16 8).eval env2 = _ from hl16]
        exact E1.toNat_ofNat_lt (hL64 _)

/-- **The run past `MAX_CELLS`**: from `GotWord` at 1768, `HintPost`'s error branch
(`ExecError::new`'s `OutOfMemory` at the result) or a stop. -/
theorem err2_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {value base len : Nat}
    (H : HintPre c s L i n hp sp (.fieldLimbs value base len) sid m)
    (hlt : s.r.fp + value < maxCells) {v : E} {st0 : MachineState}
    (hG : GotWord c k s L m s.r.fp base len v st0) (hpc : st0.pc = Host.addrOf (k + 1768))
    (hgt : maxCells < s.r.fp + base + len) :
    Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st0 := by
  obtain ⟨hon0, kl0, hstep0, -⟩ := hG
  have hrun : runHint s.mem s.r (.fieldLimbs value base len) sid = .error .outOfMemory := by
    rw [runHint_fieldLimbs]
    simp [hlt, show ¬ (s.r.fp + base + len ≤ maxCells) by omega]
  obtain ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1, hdx1⟩ := err2_leaf
  obtain ⟨hcopy, hww3, hrsp3⟩ := errRet2_leaf
  refine (oom_exit hpl hS hbaby wErr2 ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1, hdx1⟩ wErr2Ret
    ⟨hcopy, hww3, hrsp3⟩ hon0 hpc (by
      show (c.env st0.data [] [] _).load 0 48 8 = _
      rw [load_of_wordAt (o := 48) (b := c.R - 8#64) (Env.base_eq rfl) (by
        rw [slot_eq c 40]; exact hon0.slot (w := (40, 8, c.ph.program.toNat)) (by simp [slotWords]))]
      simp)).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
  · exact .inl ⟨kl0.trans kl, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
      Step.trans H.on hon0 hstep0 hstep, herr, hfresh, hrun, hks, hes⟩⟩
  · exact .inr (.of_alloc ⟨_, hrun⟩ hstop)

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
