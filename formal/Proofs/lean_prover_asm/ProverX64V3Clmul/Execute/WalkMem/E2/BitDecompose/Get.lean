module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.ErrPath
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Get

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): `Mem::get` and `bits_base`'s branch

At 503 the value's cell `fp + value` is below `MAX_CELLS`. `Mem::get` (`w503`) reads it below
`used` (507: the page's entry and the cell, `w507`) or takes `Cell::UNWRITTEN`'s word (1720,
`w1720`); either way the word's lanes go to slots `112`, `120` and `96`, and `bits_base` sends the
handler to a frame run's start (2100), past `MAX_CELLS` (7096), or to a heap run (1734).
`get_step`: from `AtCell` at 503, `GotBits` or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (usedC nullC usedC_eval nullC_eval sel_eval
  add_eval ult_lit_eval word_of_lt word_of_ge Match.slotWord)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes)
open ProverAsm.Model.Execute (RHint maxCells Cell runHint)
open LeanVM.Parameters (E K)
open LeanVM.Prover (Exec.BitsDest)

@[expose] public section

/-- **Past `Mem::get`**, from the entry `m` with the loop at `s`: the loop still at `s` (`On`), the
locals kept, a `Step` from `m`; the word `v`'s lanes at slots `112`, `120`, `96`, RBX `nbits`;
for a frame run from `off`, at 2100 with RDX its start `fp + off` within `MAX_CELLS`, or at
7096 past it; for a heap run from cell `ptr`, at 1734 with RDX `ptr`, RBP the `Mem`, R14 the
hint. -/
def GotBits [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (h : BitVec 64)
    (bits : Exec.BitsDest) (nbits : Nat) (v : E) (st : MachineState) : Prop :=
  On c s L st.data ∧ KeepsLocals c true m st.data ∧ Step c s s [] m st.data ∧
    WordAt st.data.dmem (c.slot 112) 8 v.c0.lane.toNat ∧
    WordAt st.data.dmem (c.slot 120) 8 v.c1.lane.toNat ∧
    WordAt st.data.dmem (c.slot 96) 8 v.c2.lane.toNat ∧
    reg st.data .rbx = BitVec.ofNat 64 nbits ∧
    ((∃ off, bits = .stack off ∧
      ((st.pc = Host.addrOf (k + 2100) ∧ reg st.data .rdx = BitVec.ofNat 64 (s.r.fp + off) ∧
          s.r.fp + off + nbits ≤ maxCells) ∨
        (st.pc = Host.addrOf (k + 7096) ∧ maxCells < s.r.fp + off + nbits))) ∨
      (∃ ptr, bits = .heap ptr ∧ st.pc = Host.addrOf (k + 1734) ∧
        reg st.data .rdx = BitVec.ofNat 64 ptr ∧ reg st.data .rbp = c.ma ∧ reg st.data .r14 = h))

/-- `ja` past `MAX_CELLS`: `a > 2^28`, as the walks test it. -/
def gtC (e : Sym) : SBool :=
  (SBool.cmp .ult .W64 e (.lit 268435456)).not.and (SBool.cmp .eq .W64 e (.lit 268435456)).not

/-- `bits_base`'s tag test: the hint's `BitsDest` is not `Heap` (its tag, in region `h`). -/
def stackC (h : Nat) : SBool := (SBool.cmp .eq .W32 (.load h 12 4) (.lit 1)).not

section
variable [Kraken.Labels] {env : Env}

theorem gtC_eval {e : Sym} {a : Nat} (h : e.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) :
    (gtC e).eval env = decide (maxCells < a) := by
  show (!CmpOp.apply .ult .W64 (e.eval env) (BitVec.ofNat 64 268435456) &&
    !CmpOp.apply .eq .W64 (e.eval env) (BitVec.ofNat 64 268435456)) = _
  rw [h]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  by_cases h1 : a = 268435456
  · subst h1; decide
  · have hne : (BitVec.ofNat 64 a == BitVec.ofNat 64 268435456) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
      exact h1 this
    rw [hne]
    simp only [maxCells, Bool.not_false, Bool.and_true]
    rcases (show a < 268435456 ∨ 268435456 < a by omega) with h2 | h2
    · have h3 : ¬ 268435456 < a := by omega
      simp [h2, h3]
    · have h3 : ¬ a < 268435456 := by omega
      simp [h2, h3]

theorem stackC_eval {h : Nat} {t : Nat} (ht : env.load h 12 4 = BitVec.ofNat 64 t)
    (htl : t < 2 ^ 32) : (stackC h).eval env = !decide (t = 1) := by
  show (!CmpOp.apply .eq .W32 (env.load h 12 4) (BitVec.ofNat 64 1)) = _
  rw [ht]
  congr 1
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h1 : t = 1
  · subst h1; decide
  · rw [beq_eq_false_iff_ne.mpr, decide_eq_false h1]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := t) (by omega)] at this
    exact h1 this

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **The `vmovdqa` slots are aligned**: RSP `R` is 16-aligned (`On`), so region `0`'s `120` and
`152` (`R + 112`, `R + 144`) are. -/
theorem alignW_ok (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64} :
    ∀ q ∈ alignW, (q.1.eval (c.env m ex ro ret)).toNat < q.2 := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hal := h.align
  obtain ⟨hS, hR⟩ := h.stackN
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  intro q hq
  simp only [alignW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;>
  · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [Env.base_eq hb0, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, hR8]
    simp only [BitVec.toNat_ofInt]
    norm_num
    omega

/-- **A leaf past `Mem::get`** (`GetLeaf`): from the loop at `s` at `m1` (memory as at the entry
`m`), `GotBits` of the word whose lanes the leaf stored, at the pc `bits_base`'s branch gives. -/
theorem got_leaf {ex : List Region} {ro : List Nat} {ret : BitVec 64} {m1 : MachineData}
    (hon : On c s L m1) (hd : m1.dmem = m.dmem) (hr : rspOf m1 = rspOf m)
    (hwf : (c.env m1 ex ro ret).WFRo) {S : SState} {st : MachineState}
    (hm : Match (c.env m1 ex ro ret) S st.data) {hr7 : Nat} {l0 l1 l2 : Sym}
    (hL : GetLeaf S ro hr7 l0 l1 l2) {v : E}
    (v0 : (l0.eval (c.env m1 ex ro ret)).toNat = v.c0.lane.toNat)
    (v1 : (l1.eval (c.env m1 ex ro ret)).toNat = v.c1.lane.toNat)
    (v2 : (l2.eval (c.env m1 ex ro ret)).toNat = v.c2.lane.toNat) {nbits : Nat}
    (vbx : (Sym.load hr7 8 4).eval (c.env m1 ex ro ret) = BitVec.ofNat 64 nbits)
    {h : BitVec 64} {bits : Exec.BitsDest}
    (hpc : (∃ off, bits = .stack off ∧
      ((st.pc = Host.addrOf (k + 2100) ∧ reg st.data .rdx = BitVec.ofNat 64 (s.r.fp + off) ∧
          s.r.fp + off + nbits ≤ maxCells) ∨
        (st.pc = Host.addrOf (k + 7096) ∧ maxCells < s.r.fp + off + nbits))) ∨
      (∃ ptr, bits = .heap ptr ∧ st.pc = Host.addrOf (k + 1734) ∧
        reg st.data .rdx = BitVec.ofNat 64 ptr ∧ reg st.data .rbp = c.ma ∧
        reg st.data .r14 = h)) :
    GotBits c k s L m h bits nbits v st := by
  unfold GetLeaf at hL
  obtain ⟨hww, hff, h0, h1, h2, hbx, hrsp⟩ := hL
  obtain ⟨hon', kl, hstep⟩ := hon.leaf hwf hm hrsp hww hff
  have hb0 : (c.env m1 ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  refine ⟨hon', kl.congr hd.symm, hstep.congr hd.symm hr.symm, ?_, ?_, ?_, ?_, hpc⟩
  · have := Match.slotWord hm hb0 (o := 112) (by decide) h0
    rwa [v0] at this
  · have := Match.slotWord hm hb0 (o := 120) (by decide) h1
    rwa [v1] at this
  · have := Match.slotWord hm hb0 (o := 96) (by decide) h2
    rwa [v2] at this
  · rw [show reg st.data .rbx = _ from hm.regs .rbx _ hbx, vbx]

/-- **`Mem::get` and `bits_base`'s branch**: from `AtCell` at 503, the cell below `MAX_CELLS`, a
stop (the page bound's panic) or `GotBits` of the cell's word. -/
theorem get_step (hpl : Placed ExecuteMem.code k) {value : Nat} {bits : Exec.BitsDest}
    {nbits : Nat} (H : HintPre c s L i n hp sp (.bitDecompose value bits nbits) sid m)
    {st0 : MachineState} (hA : AtCell k m (s.r.fp + value) nbits st0)
    (hpc : st0.pc = Host.addrOf (k + 503)) (hlt : s.r.fp + value < maxCells) :
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨
      GotBits c k s L m (hintAt hp i) bits nbits (s.mem.word (s.r.fp + value)) st) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, hrbp0, hr140, hrax0, -, -⟩ := hA
  have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
  have Hh := H.on.held
  have hF : bitDecomposeFields m.dmem (hintAt hp i) value bits nbits := H.hint.1
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt Hh.fp; simpa using this
  have hnLt : nbits < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have htLt : bitsTag bits < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.1; simpa using this
  have hoLt : bitsOff bits < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2; simpa using this
  have hcl : s.r.fp + value < 2 ^ 32 := by unfold maxCells at hlt; omega
  have hul : s.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  have hint_ok : ∀ {d : DataMem}, d = m.dmem → (Mapped d (hintAt hp i) 40 ∧
      NoWrap (hintAt hp i) 40) ∧ ∀ r ∈ c.fixedRegs, Apart (hintAt hp i) 40 r.1 r.2 := by
    rintro d rfl; exact H.hint_ok
  -- The words every walk below loads: `fp` (slot `48`), the hint's `nbits`, tag and offset.
  have loadFp : ∀ {m1 : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64},
      m1.dmem = m.dmem → (c.env m1 ex ro ret).load 0 56 8 = BitVec.ofNat 64 s.r.fp := by
    intro m1 ex ro ret hd
    exact E3.slot_load (o := 48) (by rw [hd]; exact H.iter.2.2.2.2.1)
  have loadHint : ∀ {env : Env} {j o v : Nat}, env.base j = hintAt hp i → env.mem0 = m.dmem →
      WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) 4 v → env.load j o 4 = BitVec.ofNat 64 v := by
    intro env j o v hb hm hw
    exact load_of_wordAt hb (by rw [hm]; exact hw)
  have hw16 : WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 16) 4 (bitsOff bits) := by
    have := hF.2.2.2
    rwa [BitVec.add_assoc] at this
  -- `bits_base`'s branch, the same from 507 and 1720 (the hint in region `j`).
  have branch : ∀ {env : Env} {j : Nat} {st : MachineState} {b1 b2 : Bool},
      env.load 0 56 8 = BitVec.ofNat 64 s.r.fp → env.base j = hintAt hp i → env.mem0 = m.dmem →
      (stackC j).eval env = b1 → (b1 = false → st.pc = Host.addrOf (k + 1734)) →
      (b1 = true → (gtC (.bin .add .W64 (.bin .add .W64 (.load 0 56 8) (.load j 16 4))
        (.load j 8 4))).eval env = b2) →
      (b1 = true → b2 = false → st.pc = Host.addrOf (k + 2100)) →
      (b1 = true → b2 = true → st.pc = Host.addrOf (k + 7096)) →
      (b1 = true → reg st.data .rdx =
        (Sym.bin .add .W64 (.load 0 56 8) (.load j 16 4)).eval env) →
      (b1 = false → reg st.data .rdx = (Sym.load j 16 4).eval env ∧ reg st.data .rbp = c.ma ∧
        reg st.data .r14 = hintAt hp i) →
      (∃ off, bits = .stack off ∧
        ((st.pc = Host.addrOf (k + 2100) ∧ reg st.data .rdx = BitVec.ofNat 64 (s.r.fp + off) ∧
            s.r.fp + off + nbits ≤ maxCells) ∨
          (st.pc = Host.addrOf (k + 7096) ∧ maxCells < s.r.fp + off + nbits))) ∨
        (∃ ptr, bits = .heap ptr ∧ st.pc = Host.addrOf (k + 1734) ∧
          reg st.data .rdx = BitVec.ofNat 64 ptr ∧ reg st.data .rbp = c.ma ∧
          reg st.data .r14 = hintAt hp i) := by
    intro env j st b1 b2 hfp hb hm hc1 hp1 hc2 hp2 hp3 hdx1 hdx2
    have ht := loadHint hb hm hF.2.2.1
    have ho := loadHint hb hm hw16
    have hn := loadHint hb hm hF.2.1
    rw [stackC_eval ht htLt] at hc1
    cases bits with
    | heap ptr =>
      subst hc1
      obtain ⟨e1, e2, e3⟩ := hdx2 rfl
      exact .inr ⟨ptr, rfl, hp1 rfl, e1.trans ho, e2, e3⟩
    | stack off =>
      subst hc1
      have hs := add_eval (env := env) (e1 := .load 0 56 8) (e2 := .load j 16 4) hfp ho
      have hg := gtC_eval (add_eval (e2 := .load j 8 4) hs hn) (by
        have h3 : off < 2 ^ 32 := hoLt; omega)
      rw [hc2 rfl] at hg
      refine .inl ⟨off, rfl, ?_⟩
      cases b2
      · exact .inl ⟨hp2 rfl rfl, (hdx1 rfl).trans hs, by
          have := of_decide_eq_false hg.symm; simp only [bitsOff] at this ⊢; omega⟩
      · exact .inr ⟨hp3 rfl rfl, by
          have := of_decide_eq_true hg.symm; simp only [bitsOff] at this ⊢; omega⟩
  -- `w503`: the test `used ≤ cell`.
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
  obtain ⟨hmem1, hrax1, hrbp1, hr141, hrsp1⟩ := w503_leaf
  have hused : env0.load 2 736 8 = BitVec.ofNat 64 s.mem.used :=
    E3.mem_load (o := 736) (by rw [hd0]; exact Hh.mem.mem.used)
  have hu := usedC_eval (env := env0) hused hul hrax0 hcl
  refine walk_then hpl w503 hwf0 ⟨trivial, trivial, trivial⟩ hpc hm0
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
    have hrbp : reg st1.data .rbp = c.ma :=
      (hm1.regs .rbp _ hrbp1).trans ((eval_ptr (c.env_base_fixed st0.data (hintEx hp i) [5] 0
        (j := 2) rfl) 0).trans (BitVec.add_zero _))
    have hc1' : usedC.eval env0 = _ := hc1
    rw [hu] at hc1'
  · -- 1720: the cell at or past `used`, `Cell::UNWRITTEN`'s word.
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
    have hm1' : Match env1 s1720 st1.data := by
      refine hon1.handler_match (regs := [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)]) (ws := [])
        (al := []) (labs := [(zeroWordLabel, 6)]) (bd := alignW) (fun l hl ↦ ?_)
        (alignW_ok hon1) ?_ (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil)
      · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb16
      · intro p hp'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · exact hr14.trans ((eval_ptr hb15 0).trans (BitVec.add_zero _)).symm
        · exact hrbp.trans ((eval_ptr (c.env_base_fixed st1.data _ [5, 6] 0 (j := 2) rfl) 0).trans
            (BitVec.add_zero _)).symm
    have hZ : ∀ j < 3, env1.load 6 (8 * j) 8 = BitVec.ofNat 64 0 := fun j hj ↦
      load_of_wordAt (Env.base_eq hb16) (by
        show WordAt st1.data.dmem _ _ _; rw [hd1m]; exact Hh.wconsts.2.2.2.2.1.2.2.1 j hj)
    have z0 : ((Sym.load 6 0 8).eval env1).toNat = (0 : E).c0.lane.toNat := by
      rw [show (Sym.load 6 0 8).eval env1 = _ from hZ 0 (by decide)]; simp
    have z1 : ((Sym.load 6 8 8).eval env1).toNat = (0 : E).c1.lane.toNat := by
      rw [show (Sym.load 6 8 8).eval env1 = _ from hZ 1 (by decide)]; simp
    have z2 : ((Sym.load 6 16 8).eval env1).toNat = (0 : E).c2.lane.toNat := by
      rw [show (Sym.load 6 16 8).eval env1 = _ from hZ 2 (by decide)]; simp
    have hfp1 := loadFp (ex := hintEx hp i ++ [(addrOf zeroWordLabel, 24)]) (ro := [5, 6])
      (ret := 0) hd1m
    have hnb : (Sym.load 5 8 4).eval env1 = BitVec.ofNat 64 nbits :=
      loadHint (Env.base_eq hb15) hd1m hF.2.1
    obtain ⟨hL0, hdx0⟩ := w1720_leaf0
    obtain ⟨hL1, hdx1, hbp1, hr141'⟩ := w1720_leaf1
    refine walk_then hpl w1720 hwf1 ⟨trivial, trivial, trivial, trivial⟩ hpc1 hm1'
      ⟨fun st2 ⟨hm2, ⟨hc2, hc3, _⟩, hpc2⟩ ↦ .done _ (.inr ?_),
        fun st2 ⟨hm2, ⟨hc2, hc3, _⟩, hpc2⟩ ↦ .done _ (.inr ?_),
        fun st2 ⟨hm2, ⟨hc3, _⟩, hpc2⟩ ↦ .done _ (.inr ?_), trivial⟩
    · refine got_leaf hon1 hd1m hr1m hwf1 hm2 hL0 z0 z1 z2 hnb
        (branch hfp1 (Env.base_eq hb15) hd1m hc3 (by simp) (fun _ ↦ hc2)
          (by simp) (fun _ _ ↦ hpc2) (fun _ ↦ hm2.regs .rdx _ hdx0) (by simp))
    · refine got_leaf hon1 hd1m hr1m hwf1 hm2 hL0 z0 z1 z2 hnb
        (branch hfp1 (Env.base_eq hb15) hd1m hc3 (by simp) (fun _ ↦ hc2)
          (fun _ _ ↦ hpc2) (by simp) (fun _ ↦ hm2.regs .rdx _ hdx0) (by simp))
    · refine got_leaf hon1 hd1m hr1m hwf1 hm2 hL1 z0 z1 z2 hnb
        (branch (b2 := false) hfp1 (Env.base_eq hb15) hd1m hc3
          (fun _ ↦ hpc2) (by simp) (by simp) (by simp) (by simp) fun _ ↦
          ⟨hm2.regs .rdx _ hdx1, ?_, ?_⟩)
      · rw [show reg st2.data .rbp = _ from hm2.regs .rbp _ hbp1]
        exact (eval_ptr (c.env_base_fixed st1.data _ [5, 6] 0 (j := 2) rfl) 0).trans
          (BitVec.add_zero _)
      · rw [show reg st2.data .r14 = _ from hm2.regs .r14 _ hr141']
        exact (eval_ptr hb15 0).trans (BitVec.add_zero _)
  · -- 507: the cell below `used`, read from its page.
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
    have hcellA : (FieldLimbs.cellA 5 .rax).eval env2 = cellAddr s.hm.pg a :=
      E3.cell_eval hpgp (E3.low16_eval hrax2) (Nat.mod_lt _ (by decide))
    have hm2 : Match env2 s507 st1.data := by
      refine hon1.handler_match (regs := [(.r14, .ptr 7 0), (.rbp, .ptr 2 0)]) (ws := [])
        (al := [(FieldLimbs.ptA .rax, 5, 0), (FieldLimbs.cellA 5 .rax, 6, 0)])
        (labs := [(zeroWordLabel, 8)]) (bd := alignW)
        (fun l hl ↦ ?_) (alignW_ok hon1) ?_ (fun _ h ↦ absurd h List.not_mem_nil) ?_
      · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb28
      · intro p hp'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · exact hr14.trans ((eval_ptr hb27 0).trans (BitVec.add_zero _)).symm
        · exact hrbp.trans ((eval_ptr (c.env_base_fixed st1.data _ [5, 6, 7, 8] _ (j := 2) rfl)
            0).trans (BitVec.add_zero _)).symm
      · intro p hp'
        have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · show (FieldLimbs.ptA .rax).eval env2 = env2.base 5 + BitVec.ofInt 64 0
          rw [Env.base_eq hb25, hz]
          exact E3.entry_eval hptr (E3.pageS_eval hrax2 hcl)
        · show (FieldLimbs.cellA 5 .rax).eval env2 = env2.base 6 + BitVec.ofInt 64 0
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
    have v0 : ((lane507 0).eval env2).toNat = (s.mem.cells a).word.c0.lane.toNat := by
      show ((Sym.ite nullC (.load 8 0 8) (.load 6 0 8)).eval env2).toNat = _
      rw [sel_eval hnull, show (Sym.load 6 0 8).eval env2 = _ from hl0]
      exact E1.toNat_ofNat_lt (hL64 _)
    have v1 : ((lane507 8).eval env2).toNat = (s.mem.cells a).word.c1.lane.toNat := by
      show ((Sym.ite nullC (.load 8 8 8) (.load 6 8 8)).eval env2).toNat = _
      rw [sel_eval hnull, show (Sym.load 6 8 8).eval env2 = _ from hl8]
      exact E1.toNat_ofNat_lt (hL64 _)
    have v2 : ((lane507 16).eval env2).toNat = (s.mem.cells a).word.c2.lane.toNat := by
      show ((Sym.ite nullC (.load 8 16 8) (.load 6 16 8)).eval env2).toNat = _
      rw [sel_eval hnull, show (Sym.load 6 16 8).eval env2 = _ from hl16]
      exact E1.toNat_ofNat_lt (hL64 _)
    have hfp2 := loadFp (ex := E3.cellEx s.hm a ++ [(hintAt hp i, 40),
      (addrOf zeroWordLabel, 24)]) (ro := [5, 6, 7, 8]) (ret := (Host.addrOf (k + 8090)).toBitVec)
      hd1m
    have hnb : (Sym.load 7 8 4).eval env2 = BitVec.ofNat 64 nbits :=
      loadHint (Env.base_eq hb27) hd1m hF.2.1
    obtain ⟨hL0, hdx0⟩ := w507_leaf1
    obtain ⟨hL1, hdx1, hbp1, hr141'⟩ := w507_leaf2
    refine walk_then hpl w507 hwf2 ⟨rfl, trivial, trivial, trivial, trivial⟩ hpc1 hm2
      ⟨fun st ⟨_, ⟨hc, _⟩, _⟩ ↦ (hon1.page_dead hc hpg (E3.pageS_eval hrax2 hcl)).elim,
        fun st2 ⟨hm3, ⟨hc2, hc3, _⟩, hpc2⟩ ↦ .done _ (.inr ?_),
        fun st2 ⟨hm3, ⟨hc2, hc3, _⟩, hpc2⟩ ↦ .done _ (.inr ?_),
        fun st2 ⟨hm3, ⟨hc3, _⟩, hpc2⟩ ↦ .done _ (.inr ?_), trivial⟩
    · exact got_leaf hon1 hd1m hr1m hwf2 hm3 hL0 v0 v1 v2 hnb
        (branch hfp2 (Env.base_eq hb27) hd1m hc3 (by simp) (fun _ ↦ hc2) (by simp)
          (fun _ _ ↦ hpc2) (fun _ ↦ hm3.regs .rdx _ hdx0) (by simp))
    · exact got_leaf hon1 hd1m hr1m hwf2 hm3 hL0 v0 v1 v2 hnb
        (branch hfp2 (Env.base_eq hb27) hd1m hc3 (by simp) (fun _ ↦ hc2) (fun _ _ ↦ hpc2)
          (by simp) (fun _ ↦ hm3.regs .rdx _ hdx0) (by simp))
    · refine got_leaf hon1 hd1m hr1m hwf2 hm3 hL1 v0 v1 v2 hnb
        (branch (b2 := false) hfp2 (Env.base_eq hb27) hd1m hc3 (fun _ ↦ hpc2) (by simp)
          (by simp) (by simp) (by simp) fun _ ↦ ⟨hm3.regs .rdx _ hdx1, ?_, ?_⟩)
      · rw [show reg st2.data .rbp = _ from hm3.regs .rbp _ hbp1]
        exact (eval_ptr (c.env_base_fixed st1.data _ [5, 6, 7, 8] _ (j := 2) rfl) 0).trans
          (BitVec.add_zero _)
      · rw [show reg st2.data .r14 = _ from hm3.regs .r14 _ hr141']
        exact (eval_ptr hb27 0).trans (BitVec.add_zero _)


#guard_axioms get_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
