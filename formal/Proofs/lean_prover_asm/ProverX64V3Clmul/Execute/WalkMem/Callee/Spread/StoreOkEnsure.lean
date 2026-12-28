module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkCell
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Inner
public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith

/-!
# `Mem::spread` (x86-64): a cell of a pass, covered

`ensure_step`: from a cell `p` of a pass (`144`), `wElem` reads `p` (R14) from the moved `Vec`;
`used ≤ p` calls `Mem::grow(self, p)` (`MemGrowSpec`, back at `213`, `wGrown`); then at the page's
bound (`149`, `AtBound`) with the `Mem` `x.ensure p`.

- `Elem.leaf0`: a walk's leaf that writes nothing keeps a cell of a pass's facts.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt errBytes)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **At the page's bound** (`149`): a cell of a pass, `p` the `i`th of the moved `Vec` with `ps0`
after it, R14 `p`; the `Mem` `x`. -/
def AtBound [Host] (c : SCtx) (k : Nat) (x : Mem GPow) (todo : List Nat) (p : Nat) (ps0 : List Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 149) ∧ ∃ s th mh ps i, s.x = x ∧ ps.drop i = p :: ps0 ∧
    Elem c s th todo mh ps i st.data ∧ reg st.data .r14 = BitVec.ofNat 64 p

end

public section

section
variable [Kraken.Labels] {c : SCtx} {s : St} {th mh : VecHdr} {todo ps : List Nat} {i : Nat}
  {m : MachineData}

/-- **A leaf that writes nothing** and keeps RBX, RBP and R13 keeps a cell of a pass's facts. -/
theorem Elem.leaf0 (E : Elem c s th todo mh ps i m) (hP : c.Pre)
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hwf : (senv c.F c.ma c.vp m rs ro vars ret).WFRo) {S : SState} {st : MachineData}
    (hm : Match (senv c.F c.ma c.vp m rs ro vars ret) S st) (hb : bodyOk S = true)
    (hmem : S.mem = []) (hk : keepsAll S [.rbx, .rbp, .r13] = true) :
    Elem c s th todo mh ps i st := by
  have hd : st.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
  exact E.carry (E.inv.of_same hP hd hm.df) (body_leaf hm hb) (FrameAgree.of_eq hd)
    (fun q _ ↦ by rw [hd]) (leaf_keep hm hk (by simp)) (leaf_keep hm hk (by simp))
    (leaf_keep hm hk (by simp))

omit [Kraken.Labels] in
/-- The `i`th of a list, from its drop. -/
theorem drop_cons {l ps0 : List Nat} {i p : Nat} (h : l.drop i = p :: ps0) :
    ∃ hi : i < l.length, l[i] = p ∧ l.drop (i + 1) = ps0 := by
  have hi : i < l.length := by
    by_contra hn
    rw [List.drop_eq_nil_of_le (by omega)] at h
    cases h
  refine ⟨hi, ?_⟩
  rw [List.drop_eq_getElem_cons hi] at h
  exact ⟨(List.cons.inj h).1, (List.cons.inj h).2⟩

/-- **The cell's word in the moved `Vec`**, region `3` of `elemS`: a further region. -/
theorem Elem.cell_off (E : Elem c s th todo mh ps i m) (hP : c.Pre) (hi : i < ps.length) :
    mh.cap ≠ 0 ∧ Off c.F c.ma m.dmem (mh.ptr + BitVec.ofNat 64 (4 * i)) 4 := by
  have hc : mh.cap ≠ 0 := fun h0 ↦ by
    have h1 := E.len.1
    have h2 : mh.cap.toNat = 0 := by rw [h0]; rfl
    omega
  refine ⟨hc, ?_⟩
  have hb : (mh.ptr, 4 * mh.cap.toNat) ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4) :=
    List.mem_append_right _ (List.mem_append_right _ (by
      rw [VecHdr.block_of_ne hc]; exact List.mem_singleton_self _))
  exact (E.inv.off_held hP hb).sub (by have := E.len.1; omega) (by decide)

end

variable [Host] {c : SCtx} {k : Nat}

/-- **A cell of a pass, covered**: from the cell `p`, at the page's bound with the `Mem`
`x.ensure p`, or a stop. -/
theorem ensure_step (hP : c.Pre) (hp : Placed code k) (hg : MemGrowSpec c.rt c.S)
    (x : Mem GPow) (todo : List Nat) (p : Nat) (ps0 : List Nat) (st : MachineState)
    (h : ElemAt c k x todo (p :: ps0) st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtBound c k (x.ensure p) todo p ps0 st' ∨ AllocAbort st')
      st := by
  obtain ⟨hpc, s, th, mh, ps, i, rfl, hrest, E⟩ := h
  simp only [reduceCtorEq, ↓reduceIte] at hpc
  obtain ⟨hi, hpi, -⟩ := drop_cons hrest.symm
  obtain ⟨hcap, hoff⟩ := E.cell_off hP hi
  have hw := E.words i hi
  rw [hpi] at hw
  have hp32 : p < 2 ^ 32 := by have := ProverX64V3Clmul.Execute.WalkMem.E1.wordAt_lt hw; simpa using this
  let env := senv c.F c.ma c.vp st.data [(mh.ptr + BitVec.ofNat 64 (4 * i), 4)] [3]
    (fun _ ↦ 0) (Host.addrOf (k + 213)).toBitVec
  have hwf : env.WFRo := senv_wf (E.inv.base hP) (fun e he ↦ by
      rw [List.mem_singleton.mp he]; exact hoff) fun j hj hro ↦ by
    rcases j with _ | j
    · exact absurd (List.mem_singleton_self 3) hro
    · simp at hj
  have hb3 : env.base 3 = mh.ptr + BitVec.ofNat 64 (4 * i) := senv_base (r := 0) rfl
  have hm : Match env elemS st.data := match_body (sizes := [4]) ⟨rfl, trivial⟩ trivial
    E.regs.1 E.regs.2.1 E.regs.2.2 trivial ⟨by
      show BinOp.apply .add .W64 (env.load 0 24 8) (env.regs .r13) = env.base 3 + BitVec.ofInt 64 0
      rw [show env.load 0 24 8 = mh.ptr from eval_load8 E.ptr, show env.regs .r13 = reg st.data .r13 from rfl, E.r13 hi, hb3,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq], trivial⟩
  have hcellP : cellP.eval env = BitVec.ofNat 64 p :=
    load_of_wordAt' (by rw [hb3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw)
  have hused := E.inv.held.full.mem.used
  have hu64 : s.x.used < 2 ^ 64 := by
    have := ProverX64V3Clmul.Execute.WalkMem.E1.wordAt_lt hused; simpa using this
  have hc : usedLe.eval env = decide (s.x.used ≤ p) :=
    eval_usedLe (load_of_wordAt' (r := 1) (off := 736) (by rw [senv_base1]; exact hused)) hcellP
      hu64 (by omega)
  have hr14 : ∀ {S : SState} {st' : MachineData}, Match env S st' → S.reg .r14 = some cellP →
      reg st' .r14 = BitVec.ofNat 64 p := fun hm' h14 ↦ (hm'.regs .r14 _ h14).trans hcellP
  obtain ⟨hcall0, hrdi0, hrsi0, h140, hk0⟩ := wElem_S0
  obtain ⟨hb1, h141, hk1, hmem1⟩ := wElem_S1
  refine walk_then hp wElem_eq hwf ⟨rfl, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · -- `used ≤ p`: `Mem::grow`.
    have hle : s.x.used ≤ p := by
      have := hc1.1; dsimp only at this; rw [hc] at this; simpa using this
    obtain ⟨I1, hrsp1, hr121, hr151, hA1, hT1⟩ := E.callLeaf hP hwf hm1 hcall0
    have hrdi : reg st1.data .rdi = c.ma := (hm1.regs .rdi _ hrdi0).trans (by
      show env.base 1 + BitVec.ofInt 64 0 = _
      rw [senv_base1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    have hrsi : (reg st1.data .rsi).toNat = p := by
      rw [show reg st1.data .rsi = _ from (hm1.regs .rsi _ hrsi0).trans hcellP,
        toNat_ofNat_of_lt (by omega)]
    refine call_leafS (env := env) (Stp := AllocAbort) hpc1 (hg s.σ s.hm s.x s.tb)
      ⟨by rw [hrdi]; exact I1.memCallPre hP hrsp1, by rw [hrsi]; exact hp32, by rw [hrsi]; exact hle⟩
      (fun st2 hpc2 hrsp2 hQ ↦ ?_) fun st' h ↦ .done _ (.inr h)
    rw [hrdi, hrsi] at hQ
    obtain ⟨σ', hm', tb', I2, -, hsv, hA2, hkeep⟩ := I1.memPost hP hrsp1 hQ rfl
    have hT : ∀ q, InRegions (th.block 4 ++ mh.block 4) q →
        st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      (hkeep q (.inl hq)).trans (hT1 q hq)
    have hreg : ∀ r, calleeSaved r = true → wElem.S0.reg r = some (.reg r) →
        reg st2.data r = reg st.data r := fun r hr h ↦ (hsv.1 r hr).trans (hm1.regs r _ h)
    have hkr : ∀ r ∈ [Reg64.rbx, .rbp, .r13], wElem.S0.reg r = some (.reg r) := fun r hr ↦ by
      have := List.all_eq_true.mp hk0 r hr
      simpa using this
    have E2 : Elem c ⟨σ', hm', s.x.grow p, tb'⟩ th todo mh ps i st2.data :=
      E.carry I2 ⟨by rw [hrsp2, hrsp1], (hsv.1 .r12 rfl).trans hr121, (hsv.1 .r15 rfl).trans hr151⟩
        (hA1.trans (hA2.mono (by decide))) hT (hreg .rbx rfl (hkr _ (by simp)))
        (hreg .rbp rfl (hkr _ (by simp))) (hreg .r13 rfl (hkr _ (by simp)))
    have h14 : reg st2.data .r14 = BitVec.ofNat 64 p := (hsv.1 .r14 rfl).trans (hr14 hm1 h140)
    -- Back at `213`: `wGrown` to `149`.
    let env2 := senv c.F c.ma c.vp st2.data [] []
    have hwf2 : env2.WFRo := E2.inv.wf0 hP
    have hm2 : Match env2 plainS st2.data :=
      match_body trivial trivial E2.regs.1 E2.regs.2.1 E2.regs.2.2 trivial trivial
    obtain ⟨hb3', hk3, hk3', hmem3⟩ := wGrown_S0
    refine walk_then hp wGrown_eq hwf2 (by simp [AllOf, Stop.RetOk]) hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _ (.inl ⟨hpc3, _, th, mh, ps, i, ?_, hrest.symm,
        E2.leaf0 hP hwf2 hm3 hb3' hmem3 hk3,
        (leaf_keep hm3 hk3' (by simp)).trans h14⟩), trivial⟩
    show s.x.grow p = s.x.ensure p
    simp [Mem.ensure, hle]
  · -- `p < used`: at `149`.
    have hlt : p < s.x.used := by
      have := hc1.1; dsimp only at this; rw [hc] at this; simpa using this
    refine .done _ (.inl ⟨hpc1, s, th, mh, ps, i, (Mem.ensure_of_lt hlt).symm, hrest.symm,
      E.leaf0 hP hwf hm1 hb1 hmem1 hk1, hr14 hm1 h141⟩)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
