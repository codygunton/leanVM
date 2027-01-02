module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.FirstJob
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextRound
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Reduce
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextSums
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextRound
import ProverAsm.Heavy

/-!
# From the first rows to the first round (x86-64)

- `first_turns`: the loop that adds the sums of the workers' slots, `c2` of both sums in vector registers;
- `FirstEnd.sums`: the loop, and the slots freed (directives `1099` to `1161`);
- `FirstEnd.reduce`: the sums reduced to the first message's values, which is the state `RoundCut` before round `0` (`1224`);
- `SumsCut.steps`: **from the steps' sums to the end of the rounds over the step** (`737` to `1883`).
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (ranOk_get decNat nat64 align_eval)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.FieldE
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The registers of the sums, each with its word. -/
abbrev rgX : List (Reg64 × Nat) := [(.rbp, 0), (.rsi, 1), (.rdi, 2), (.rdx, 3), (.r13, 6), (.r14, 7), (.r15, 8), (.r12, 9)]
/-- The words of the sums in the lanes of XMM8 and XMM9. -/
def lanesX (s : Sums) (j : Nat) : BitVec 64 := [sumWd s 10, sumWd s 4, sumWd s 11, sumWd s 5].getD j 0

/-- The registers hold the words of the sums `s`. -/
structure AccX (m : MachineData) (s : Sums) : Prop where
  regs : ∀ p ∈ rgX, reg m p.1 = sumWd s p.2
  lo : Lanes (m.zmms.get512 .mm8) [sumWd s 10, sumWd s 4]
  hi : Lanes (m.zmms.get512 .mm9) [sumWd s 11, sumWd s 5]

/-! ## The walks' ends -/

abbrev tzC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0)
def vZ : List Sym := [.lit 0, .lit 0]
def toXs : To where
  stop := .at 1122
  regs := [(.rax, .lit 0), (.rcx, .bin .add .W64 (.bin .shl .W64 (.reg .r13) (.lit 7)) (.bin .shl .W64 (.load 0 96 8) (.lit 7))), (.rbx, .reg .rbx)] ++ rgX.map fun p ↦ (p.1, .lit 0)
  more := fun S ↦ decide (S.vreg .mm8 = some vZ) && decide (S.vreg .mm9 = some vZ)

abbrev neC : SBool := .cmp .eq .W64 (.reg .rcx) nxS
/-- The lanes after a slot. -/
def vX (t : Bool) (a b i j : Nat) : List Sym := if t then [xoS (.var a) (.load 1 (8 + 8 * i) 8), xoS (.var b) (.load 1 (8 + 8 * j) 8)] else [.var a, .var b]
def toX (i : Nat) (e t : Bool) : To where
  stop := .at i
  conds := [(neC, e), (tgC, !t)]
  regs := [(.rax, nxS), (.rcx, .reg .rcx), (.rbx, .reg .rbx)] ++ rgX.map fun p ↦ (p.1, if t then xoS (.reg p.1) (.load 1 (8 + 8 * p.2) 8) else .reg p.1)
  more := fun S ↦ decide (S.vreg .mm8 = some (vX t 0 1 10 4)) && decide (S.vreg .mm9 = some (vX t 2 3 11 5))

abbrev fzC : SBool := .cmp .eq .W64 (.load 0 136 8) (.lit 0)
def toXf : To where
  stop := .at 1160
  regs := [(.rdi, .reg .rbx), (.rbx, .reg .rdx)] ++ same [.rbp, .r12, .r13, .r14, .r15]
  words := [(0, 392, .var 3), (0, 384, .var 2), (0, 96, .reg .rsi), (0, 88, .var 1), (0, 80, .var 0), (0, 136, .reg .rdi)]
  fr := [(80, 104), (136, 144), (384, 400)]

def toXg : To where
  stop := .call "free" 1161
  rsp := 8
  regs := same [.rdi, .rbx, .rbp, .r12, .r13, .r14, .r15]

/-- What the stretch writes of the frame. -/
abbrev fsR : List (Nat × Nat) := [(0, 16), (80, 104), (136, 144), (384, 400)]

/-- **The words of the sums** across the call of `free`: in registers that it keeps, and in the frame. -/
structure AccF (c : OCall) (m : MachineData) (s : Sums) : Prop where
  regs : ∀ p ∈ ([(.rbp, 0), (.rbx, 3), (.r13, 6), (.r14, 7), (.r15, 8), (.r12, 9)] : List (Reg64 × Nat)), reg m p.1 = sumWd s p.2
  words : ∀ p ∈ [(120, 2), (80, 1), (64, 10), (72, 4), (368, 11), (376, 5)], FW c m p.1 (sumWd s p.2).toNat

/-- `zRed` and `fB` as the code has them for the third coefficient. -/
def zT (h : Sym) : Sym := xoS h (.bin .add .W64 h h)
def fC (lo hi : Sym) (lm : List Sym) (j : Nat) : Sym := xoS (xoS (xoS lo (.bin .shl .W64 (zT hi) (.lit 3))) (zT hi)) (shufLaneSym spTab lm j)
abbrev l10 : Sym := .load 0 80 8
abbrev l4 : Sym := .load 0 88 8
abbrev l11 : Sym := .load 0 384 8
abbrev l5 : Sym := .load 0 392 8
abbrev l1 : Sym := .load 0 96 8
abbrev l2 : Sym := .load 0 136 8
def q0L : List Sym := [fA (.reg .r13) (.reg .r14) [s60 (.reg .r14), s60 (.reg .r12)] 0, fA (.reg .r15) (.reg .r12) [s60 (.reg .r14), s60 (.reg .r12)] 1]
def q1L : List Sym := [fB (.reg .rbp) l1 [s60 l1, s60 (.reg .rbx)] 0, fB l2 (.reg .rbx) [s60 l1, s60 (.reg .rbx)] 1]
def q2L : List Sym := [fC l10 l11 [t60 l11, .lit 0] 0, fC l4 l5 [t60 l5, .lit 0] 0]
abbrev zvC : SBool := .cmp .eq .W64 (.load 0 24 8) (.lit 0)
def toXe : To where
  stop := .at 1224
  regs := [(.rbx, .load 0 376 8), (.rcx, .ptr 0 296), (.rbp, .ptr 0 640), (.r13, .load 0 560 8), (.r14, .ptr 0 320)]
  words := [(0, 136, .lit 144115188075855871), (0, 792, .bin .add .W64 (.load 0 376 8) (.lit 8))]
  fr := [(136, 144), (792, 800)]
  more := fun S ↦ decide (S.vreg .mm0 = some q0L) && decide (S.vreg .mm1 = some q1L) && decide (S.vreg .mm2 = some q2L) && decide (S.vreg .mm3 = some vZ)

end

public section

theorem xsRun : ∃ lv, run code jumpTargets [1122, 1140] 1099 (withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))) = some lv ∧ lv.all (fun lf ↦ deadLf [(tzC, true)] lf || [toXs].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xtRun : ∃ lv, run code jumpTargets [1122, 1151] 1122 (withB [] (withV [(.mm8, [.var 0, .var 1]), (.mm9, [.var 2, .var 3])] (vS [128] [1] [(.rsp, .ptr 0 16)] [] [] [(.bin .add .W64 (.reg .rbx) (.reg .rax), 1, 0)]))) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toX 1151 true false, toX 1122 false false, toX 1151 true true, toX 1122 false true].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xfRun : ∃ lv, run code jumpTargets [1160, 1166] 1151 (withB [frAl] (withV [(.mm8, [.var 0, .var 1]), (.mm9, [.var 2, .var 3])] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))) = some lv ∧
    lv.all (fun lf ↦ deadLf [(fzC, true)] lf || [toXf].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xgRun : ∃ lv, run code jumpTargets [] 1160 (freeS' "free" [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toXg].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xeRun : ∃ lv, run code jumpTargets [1224, 1838] 1161 (withB [frAl, alignFactAt 1 0 16] (withV [] (vS [16] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .lit gSpillLo⟩, ⟨1, 8, 8, .lit gSpillHi⟩] [] [(.label spLbl, 1, 0)]))) = some lv ∧
    lv.all (fun lf ↦ deadLf [(zvC, true)] lf || [toXe].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

theorem fC_eval [Kraken.Labels] {env : Env} {lo hi : Sym} {lm : List Sym} {j : Nat} (hj : j < 2) (hl : (vlaneAt lm j).eval env = hi.eval env >>> 60) : (fC lo hi lm j).eval env = ProverAsm.Field.reduceHalves (lo.eval env) (hi.eval env) := by
  rw [← fB_eval (lm := lm) (j := j) hj hl]
  have e : (zT hi).eval env = (zRed hi).eval env := by simp only [zT, zRed, xoS, Sym.eval, xor_ap]; exact BitVec.xor_comm _ _
  simp only [fC, fB, xoS, ev_bin, e]

theorem rgX_mem {p : Reg64 × Nat} (h : p ∈ rgX) : p.2 < 12 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- No round is done yet. -/
theorem first_drive {c : OCall} {gamma : E} {sp : Sponge} {pf : List UInt8} (h : drive Script.sampleE c.sp c.pf = some (gamma, sp, pf)) : drive (c.input.openSteps 0) c.sp c.pf = some (firstStep c gamma, sp, pf) := by
  unfold OpenInput.openSteps
  rw [ProverX64V3Clmul.KeccakGkr.Prove.drive_bind, h]
  rfl

section
variable [Host] {k S Sc T : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s s0 st : MachineState} {A : MachineState → Prop} {P : StepPtrs} {gamma : E} {sl inP suP : BitVec 64} {pe ef : Nat} {E : RsEnv}

/-- **The loop over the slots**, `j` of them added. -/
theorem first_turns (hp : Placed openCode k) (he : OEntry c) (hT : 128 * T < 2 ^ 63) (hsl : (E.slots, 128 * T) ∈ bl) (hm : ∀ i < 128 * T, (s0.data.dmem.get? (E.slots + BitVec.ofNat 64 i)).isSome)
    (tag : ∀ w < T, (WordAt s0.data.dmem (slotAddr E w) 8 1 ∧ slotAcc s0.data.dmem (slotAddr E w) = (unredAt s0.data.dmem (slotAddr E w + 8#64), unredAt s0.data.dmem (slotAddr E w + 56#64))) ∨
      (WordAt s0.data.dmem (slotAddr E w) 8 0 ∧ slotAcc s0.data.dmem (slotAddr E w) = (unredZero, unredZero))) (f : Nat) :
    ∀ {j : Nat} {st : MachineState}, T = j + f + 1 → AtL k c lines bl sp pf pv σ 1122 st → Stay c bl [(0, 16)] s0.data.dmem st.data.dmem → reg st.data .rax = BitVec.ofNat 64 (128 * j) → reg st.data .rcx = BitVec.ofNat 64 (128 * T) → reg st.data .rbx = E.slots →
      AccX st.data (accN s0.data.dmem E j) → Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp pf pv σ 1151 st' ∧ Stay c bl [(0, 16)] s0.data.dmem st'.data.dmem ∧ reg st'.data .rbx = E.slots ∧ AccX st'.data (accN s0.data.dmem E T)) st := by
  classical
  induction f with
  | zero | succ f ih =>
    intro j st ht H Y ax cx bx ac
    have hjT : j < T := by omega
    set a := slotAddr E j with ha
    have ha' : a = E.slots + BitVec.ofNat 64 (128 * j) := rfl
    have hle : 128 * j + 128 ≤ 128 * T := by omega
    set vs := lanesX (accN s0.data.dmem E j) with hvs
    set env := VEnv st.data c.dc [(a, 128)] [1] vs with henv
    have hb1 : env.base 1 = a := Env.base_eq (n := 128) rfl
    have same1 : ∀ i < 128, st.data.dmem.get? (a + BitVec.ofNat 64 i) = s0.data.dmem.get? (a + BitVec.ofNat 64 i) := fun i hi ↦ by rw [ha', Prove.add_add_ofNat]; exact Y.bl _ hsl _ (inRange_of_lt _ (by omega))
    have ld : ∀ {o v : Nat}, o + 8 ≤ 128 → WordAt s0.data.dmem (a + BitVec.ofNat 64 o) 8 v → (Sym.load 1 o 8).eval env = BitVec.ofNat 64 v := fun {o v} ho h ↦
      ProverX64V3Clmul.Trace.eval_load (r := 1) (off := o) (by rw [hb1]; exact h.of_agree fun i hi ↦ by rw [Prove.add_add_ofNat]; exact same1 _ (by omega))
    have tagE : tgC.eval env = !decide (WordAt s0.data.dmem a 8 1) := by
      have a0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
      show (!decide ((Sym.load 1 0 8).eval env = BitVec.ofNat 64 1)) = _
      rcases tag j hjT with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [ld (v := 1) (by decide) (by rw [a0]; exact h1), decide_eq_true h1, decide_eq_true rfl]
      · have n1 : ¬WordAt s0.data.dmem a 8 1 := fun h2 ↦ absurd (h1.2.symm.trans h2.2) (by decide)
        rw [ld (v := 0) (by decide) (by rw [a0]; exact h1), decide_eq_false n1]
        rfl
    have nx : nxS.eval env = BitVec.ofNat 64 (128 * (j + 1)) := by
      show reg st.data .rax - BitVec.ofNat 64 18446744073709551488 = _
      rw [ax, show (18446744073709551488 : Nat) = 2 ^ 64 - 128 by decide]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have ndE : neC.eval env = decide (T = j + 1) := by
      show decide (reg st.data .rcx = nxS.eval env) = _
      rw [nx, cx, decNat (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    -- The sums after the turn.
    have main : ∀ {i : Nat} {e t : Bool} {s1 : MachineState}, Went k c lines bl sp pf pv σ env (toX i e t) st s1 → decide (T = j + 1) = e ∧ Stay c bl [(0, 16)] s0.data.dmem s1.data.dmem ∧ reg s1.data .rax = BitVec.ofNat 64 (128 * (j + 1)) ∧
        reg s1.data .rcx = BitVec.ofNat 64 (128 * T) ∧ reg s1.data .rbx = E.slots ∧ AccX s1.data (accN s0.data.dmem E (j + 1)) := fun {i e t s1} W ↦ by
      have hc1 := ndE.symm.trans (W.conds (neC, e) (by simp [toX]))
      have hc2 := tagE.symm.trans (W.conds (tgC, !t) (by simp [toX]))
      have up : ∀ {u : Nat} (r : Sym), u < 12 → r.eval env = sumWd (accN s0.data.dmem E j) u → (if t then xoS r (.load 1 (8 + 8 * u) 8) else r).eval env = sumWd (accN s0.data.dmem E (j + 1)) u := fun {u} r hu hr ↦ by
        show _ = sumWd (xorP _ _) u
        rw [sumW_xor]
        cases t with
        | false =>
          have h1 : ¬WordAt s0.data.dmem a 8 1 := by simpa using hc2
          rw [((tag j hjT).resolve_left fun h ↦ h1 h.1).2, sumW_zero, show (0 : BitVec 64) = 0#64 from rfl, BitVec.xor_zero]
          exact hr
        | true =>
          have h1 : WordAt s0.data.dmem a 8 1 := by simpa using hc2
          have hv := ((tag j hjT).resolve_right fun h ↦ absurd (h.1.2.symm.trans h1.2) (by decide)).2
          have hw := slot_word (d := s0.data.dmem) (a := a) (fun i hi ↦ by rw [ha', Prove.add_add_ofNat]; exact hm _ (by omega)) hu
          show BinOp.apply .xor .W64 (r.eval env) ((Sym.load 1 (8 + 8 * u) 8).eval env) = _
          rw [ld (by omega) hw, hr, xor_ap, hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      obtain ⟨Sx, hM, hmore⟩ := W.raw
      simp only [toX, Bool.and_eq_true, decide_eq_true_eq] at hmore
      obtain ⟨v8, v9⟩ := hmore
      have L8 := lanes_of_ok (hM.vregs _ _ v8)
      have L9 := lanes_of_ok (hM.vregs _ _ v9)
      have two : ∀ {a b i j : Nat}, (vX t a b i j).map (·.eval env) = [(if t then xoS (.var a) (.load 1 (8 + 8 * i) 8) else .var a).eval env, (if t then xoS (.var b) (.load 1 (8 + 8 * j) 8) else .var b).eval env] := by
        intro a b i j; cases t <;> rfl
      rw [two, up (.var 0) (by decide) rfl, up (.var 1) (by decide) rfl] at L8
      rw [two, up (.var 2) (by decide) rfl, up (.var 3) (by decide) rfl] at L9
      exact ⟨hc1, Y.trans (stay_of he H.run W.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩), (W.regs (.rax, nxS) (by simp [toX])).trans nx, (W.regs (.rcx, .reg .rcx) (by simp [toX])).trans cx, (W.regs (.rbx, .reg .rbx) (by simp [toX])).trans bx,
        fun p hp ↦ (W.regs (p.1, _) (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))).trans (up (.reg p.1) (rgX_mem hp) (ac.regs p hp)), L8, L9⟩
    refine H.goW hp he [(a, 128)] vs (ro := [1]) (dead := []) xtRun ⟨rfl, trivial⟩ rfl ⟨(H.run.block_reg he hsl).sub (by decide) hle, trivial⟩ (ap_one _ _) trivial trivial ⟨?_, trivial⟩ ⟨ac.lo, ac.hi, trivial⟩ trivial trivial
      ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s1 A1 W ↦ ?_, fun s1 A1 W ↦ ?_, fun s1 A1 W ↦ ?_, fun s1 A1 W ↦ ?_, trivial⟩
    · show reg st.data .rbx + reg st.data .rax = env.base 1 + BitVec.ofInt 64 0
      rw [hb1, ax, bx]
      exact (BitVec.add_zero _).symm
    all_goals
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := main W
      first
        | have e : T = j + 1 := of_decide_eq_true m1
          exact .done _ ⟨A1, m2, m5, by rw [e]; exact e ▸ m6⟩
        | have e : ¬T = j + 1 := of_decide_eq_false m1
          first
            | exact absurd ht e
            | exact ih (by omega) A1 m2 m3 m4 m5 m6

/-- **From the end of the dispatch to the reduction**: the sums of the slots, and the slots freed. -/
theorem FirstEnd.sums {R : MachineState → Prop} (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * c.X.T < 2 ^ 63) (H : FirstEnd c lines P gamma sp pf pv σ sl pe ef st.data) (hpc : st.pc = Host.addrOf (k + 1099)) (h0 : Reaches s st)
    (cont : ∀ st' σ', AtL k c lines (P.blocks c c.n) sp pf pv σ' 1161 st' → AccF c st'.data (accN st.data.dmem (firstE c P sl) c.X.T) → Stay c (P.blocks c c.n) fsR st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hT1 : 1 ≤ c.X.T := by obtain ⟨_, _, _, _, _, _, hT1⟩ := H.body.run.disp.pub.topo; exact hT1
  have A0 := H.body.atL hpc
  have R0 := A0.run
  have m1 : (sl, 128 * c.X.T) ∈ (sl, 128 * c.X.T) :: P.blocks c c.n := List.mem_cons_self ..
  have raw : ∀ {m : MachineData} {o v : Nat}, FW c m o v → WordAt m.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 v := fun h ↦ by rwa [FW, of_eq] at h
  have pe' := raw (H.words.nth 46 rfl)
  refine A0.goW hp he [] (fun _ ↦ 0) (ro := []) (dead := [(tzC, true)]) xsRun trivial rfl trivial ap_nil trivial trivial trivial trivial trivial ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 A1 W ↦ ?_, trivial⟩
  · show decide (reg st.data .r12 &&& reg st.data .r12 = BitVec.ofNat 64 0) ≠ true
    rw [H.r12, BitVec.and_self, decNat (by omega) (by decide)]
    exact fun h ↦ absurd (of_decide_eq_true h) (by omega)
  have Y1 : Stay c ((sl, 128 * c.X.T) :: P.blocks c c.n) [(0, 16)] st.data.dmem s1.data.dmem := stay_of he R0 W.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have cx : reg s1.data .rcx = BitVec.ofNat 64 (128 * c.X.T) := by
    refine (W.regs (.rcx, .bin .add .W64 (.bin .shl .W64 (.reg .r13) (.lit 7)) (.bin .shl .W64 (.load 0 96 8) (.lit 7))) (by simp [toXs])).trans ?_
    show BinOp.apply .shl .W64 (reg st.data .r13) (BitVec.ofNat 64 7) + BinOp.apply .shl .W64 ((Sym.load 0 96 8).eval _) (BitVec.ofNat 64 7) = _
    rw [ev_loadV pe', H.r13, ProverX64V3Clmul.Trace.shl_apply _ 7 (by decide), ProverX64V3Clmul.Trace.shl_apply _ 7 (by decide), ← BitVec.ofNat_add, ← H.sum]
    exact congrArg _ (by omega)
  have ac0 : AccX s1.data (accN st.data.dmem (firstE c P sl) 0) := by
    obtain ⟨Sx, hM, hmore⟩ := W.raw
    simp only [toXs, Bool.and_eq_true, decide_eq_true_eq] at hmore
    have L8 := lanes_of_ok (hM.vregs _ _ hmore.1)
    have L9 := lanes_of_ok (hM.vregs _ _ hmore.2)
    refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
    · show _ = sumWd (unredZero, unredZero) _
      rw [sumW_zero]
      exact W.regs (p.1, .lit 0) (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    · show Lanes _ [sumWd (unredZero, unredZero) 10, sumWd (unredZero, unredZero) 4]
      rw [sumW_zero, sumW_zero]; exact L8
    · show Lanes _ [sumWd (unredZero, unredZero) 11, sumWd (unredZero, unredZero) 5]
      rw [sumW_zero, sumW_zero]; exact L9
  refine withReach (P := fun st' ↦ AtL k c lines ((sl, 128 * c.X.T) :: P.blocks c c.n) sp pf pv σ 1151 st' ∧ Stay c ((sl, 128 * c.X.T) :: P.blocks c c.n) [(0, 16)] st.data.dmem st'.data.dmem ∧ reg st'.data .rbx = sl ∧
      AccX st'.data (accN st.data.dmem (firstE c P sl) c.X.T))
    (fun R hR ↦ (first_turns (s0 := st) (E := firstE c P sl) hp he hT m1 (R0.block_reg he m1).2.1 H.done.tag (c.X.T - 1) (j := 0) (by omega) A1 Y1 (W.regs (.rax, .lit 0) (by simp [toXs])) cx ((W.regs (.rbx, .reg .rbx) (by simp [toXs])).trans H.rbx) ac0).bind hR)
    fun s2 ⟨A2, Y2, bx2, ac2⟩ r2 ↦ ?_
  set a := accN st.data.dmem (firstE c P sl) c.X.T with hacc
  have f120 := raw (Y2.fw (o := 120) rfl (H.words.nth 47 rfl))
  -- The slots are freed.
  refine A2.goW hp he [] (lanesX a) (ro := []) (dead := [(fzC, true)]) xfRun trivial rfl trivial ap_nil trivial trivial trivial ⟨ac2.lo, ac2.hi, trivial⟩ ⟨frAl_ok he, trivial⟩ ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s3 A3 W3 ↦ ?_, trivial⟩
  · show decide ((Sym.load 0 136 8).eval _ = BitVec.ofNat 64 0) ≠ true
    rw [ev_loadV f120, decNat (by omega) (by decide)]
    exact fun h ↦ absurd (of_decide_eq_true h) (by omega)
  have Y3 : Stay c ((sl, 128 * c.X.T) :: P.blocks c c.n) fsR s2.data.dmem s3.data.dmem := stay_of he A2.run W3.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  obtain ⟨g1, g2⟩ := A3.got he (f := "free") (by decide)
  refine A3.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1161)).toBitVec (dead := []) xgRun ⟨rfl, trivial⟩ ⟨g1, trivial⟩ (ap_ro (by simp)) trivial ⟨by exact g2, trivial⟩ trivial
    ⟨got_al (r := 1) (n := 8) "free" rfl rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s5 W5 _ ↦ ?_, trivial⟩
  have A5 := W5.call he A3 (ours0 rfl) rfl rfl
  have Y5 : Stay c ((sl, 128 * c.X.T) :: P.blocks c c.n) [(0, 16)] s3.data.dmem s5.data.dmem := stay_of he A3.run W5.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have k5 : ∀ r ∈ [Reg64.rdi, .rbx, .rbp, .r12, .r13, .r14, .r15], reg s5.data r = reg s3.data r := fun r hr ↦ W5.regs (r, .reg r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  refine AtCall.freeAt (l1 := []) (b := (sl, 128 * c.X.T)) L he ((h0.trans W.reach).trans (r2.trans (W3.reach.trans W5.reach))) A5 ((k5 _ (by simp)).trans ((W3.regs (.rdi, .reg .rbx) (by simp [toXf])).trans bx2)) fun s4 σ4 A4 K4 Y4' r4 ↦ ?_
  have Y4 : Stay c (P.blocks c c.n) [(0, 16)] s3.data.dmem s4.data.dmem := (Y5.mono (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h).trans Y4'
  have Y34 : Stay c (P.blocks c c.n) fsR s2.data.dmem s4.data.dmem := (Y3.mono (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h).trans (Stay.mono Y4 (fun _ h ↦ h) (by decide))
  have ws : ∀ {o i : Nat} {v : Sym}, (0, o + 16, v) ∈ toXf.words → v.eval _ = sumWd a i → okF [(0, 16)] o 8 = true → FW c s4.data o (sumWd a i).toNat := fun {o i v} hm hv ho ↦ Stay.fw Y4 ho (by rw [FW, of_eq]; exact W3.fw hm hv)
  have rs : ∀ {r q : Reg64} {i : Nat}, calleeSaved r = true ∧ r ∈ [Reg64.rdi, .rbx, .rbp, .r12, .r13, .r14, .r15] → (r, Sym.reg q) ∈ toXf.regs → (q, i) ∈ rgX → reg s4.data r = sumWd a i := fun h1 h2 h3 ↦ (K4 _ h1.1).trans ((k5 _ h1.2).trans ((W3.regs _ h2).trans (ac2.regs _ h3)))
  refine cont s4 σ4 A4 ⟨?_, ?_⟩ ((Y2.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)).trans Y34) r4
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rs (r := .rbp) (q := .rbp) ⟨rfl, by simp⟩ (by simp [toXf, same]) (by simp)
    · exact rs (r := .rbx) (q := .rdx) ⟨rfl, by simp⟩ (by simp [toXf, same]) (by simp)
    · exact rs (r := .r13) (q := .r13) ⟨rfl, by simp⟩ (by simp [toXf, same]) (by simp)
    · exact rs (r := .r14) (q := .r14) ⟨rfl, by simp⟩ (by simp [toXf, same]) (by simp)
    · exact rs (r := .r15) (q := .r15) ⟨rfl, by simp⟩ (by simp [toXf, same]) (by simp)
    · exact rs (r := .r12) (q := .r12) ⟨rfl, by simp⟩ (by simp [toXf, same]) (by simp)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ws (o := 120) (v := .reg .rdi) (by simp [toXf]) (ac2.regs (.rdi, 2) (by simp)) rfl
    · exact ws (o := 80) (v := .reg .rsi) (by simp [toXf]) (ac2.regs (.rsi, 1) (by simp)) rfl
    · exact ws (o := 64) (v := .var 0) (by simp [toXf]) rfl rfl
    · exact ws (o := 72) (v := .var 1) (by simp [toXf]) rfl rfl
    · exact ws (o := 368) (v := .var 2) (by simp [toXf]) rfl rfl
    · exact ws (o := 376) (v := .var 3) (by simp [toXf]) rfl rfl

/-- **The sums are reduced**, and the first round begins. -/
theorem FirstEnd.reduce (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * c.X.T < 2 ^ 63) (H : FirstEnd c lines P gamma sp pf pv σ sl pe ef st.data) (hpc : st.pc = Host.addrOf (k + 1099)) (h0 : Reaches s st) :
    Eventually (step1 Host.exe) (fun st' ↦ Reaches s st' ∧ st'.pc = Host.addrOf (k + 1224) ∧ ∃ σ', RoundCut c 0 lines P (firstStep c gamma) sp pf pv σ' st'.data) st := by
  have hP5 := he.facts.steps
  have hnv := nv_small he
  have hP : c.P + 4 = c.nv := rfl
  have hn56 : c.n < 2 ^ 56 := Nat.pow_lt_pow_right (by decide) hnv
  have hinst := he.facts.inst
  refine H.sums L hp he hT hpc h0 fun s1 σ1 A1 ac Y1 r1 ↦ ?_
  have R1 := A1.run
  have raw : ∀ {m : MachineData} {o v : Nat}, FW c m o v → WordAt m.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 v := fun h ↦ by rwa [FW, of_eq] at h
  have mR : (P.rwP, 96 * c.n) ∈ P.blocks c c.n := by simp [StepPtrs.blocks]
  have hnw : NoWrap P.rwP (96 * c.n) := (R1.block_reg he mR).2.2.1
  have M0 : FWL c st.data (midW c P ++ [(392, 4096), (648, 4096), (352, 9223372036854775680)]) := fun p hp ↦ H.words p (by
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left [(64, c.X.T), (80, pe), (120, c.X.T), (176, sl.toNat), (184, 1), (192, c.X.T), (440, (c.of 176).toNat), (448, (c.of 496).toNat)] h))
  have M1 := M0.keep Y1 rfl
  have f8 := raw (M1.nth 11 rfl)
  have f360 := raw (M1.nth 0 rfl)
  have f544 := raw (M1.nth 8 rfl)
  obtain ⟨tb, tn⟩ := R1.table he sp_mem.1
  have tw : WordAt s1.data.dmem (addrOf spLbl + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 gSpillLo).toNat ∧ WordAt s1.data.dmem (addrOf spLbl + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 gSpillHi).toNat := by
    constructor
    · refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
      rw [Prove.add_add_ofNat]
      exact (tb (0 + i) (show 0 + i < 16 by omega)).trans (by interval_cases i <;> rfl)
    · refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
      rw [Prove.add_add_ofNat]
      exact (tb (8 + i) (show 8 + i < 16 by omega)).trans (by interval_cases i <;> rfl)
  have hb1 : (VEnv s1.data c.dc [(addrOf spLbl, 16)] [1] fun _ ↦ 0).base 1 = addrOf spLbl := Env.base_eq (n := 16) rfl
  set env := VEnv s1.data c.dc [(addrOf spLbl, 16)] [1] (fun _ ↦ 0) with henv
  refine A1.goW hp he [(addrOf spLbl, 16)] (fun _ ↦ 0) (ro := [1]) (dead := [(zvC, true)]) xeRun ⟨rfl, trivial⟩ rfl ⟨R1.table_reg he sp_mem.1 (by decide), trivial⟩ (ap_one _ _) trivial ⟨by show WordAt _ (env.base 1 + BitVec.ofNat 64 0) 8 _; rw [hb1]; exact tw.1, by show WordAt _ (env.base 1 + BitVec.ofNat 64 8) 8 _; rw [hb1]; exact tw.2, trivial⟩
    ⟨by show addrOf spLbl = env.base 1 + BitVec.ofInt 64 0; rw [hb1]; exact (BitVec.add_zero _).symm, trivial⟩ trivial ⟨frAl_ok he, align_eval (b := addrOf spLbl) (sz := 16) (k := 4) rfl rfl (by decide) (by rw [show addrOf spLbl + BitVec.ofNat 64 0 = addrOf spLbl from BitVec.add_zero _]; exact he.link.align _ sp_mem.2), trivial⟩
    ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s2 A2 W ↦ .done _ ⟨r1.trans W.reach, A2.pc, σ1, ?_⟩, trivial⟩
  · show decide ((Sym.load 0 24 8).eval env = BitVec.ofNat 64 0) ≠ true
    rw [ev_loadV f8, decNat (by omega) (by decide)]
    exact fun h ↦ absurd (of_decide_eq_true h) (by omega)
  have Y2 : Stay c (P.blocks c c.n) [(0, 16), (136, 144), (792, 800)] s1.data.dmem s2.data.dmem := stay_of he R1 W.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have Y : Stay c (P.blocks c c.n) [(0, 16), (80, 104), (136, 144), (384, 400), (792, 800)] st.data.dmem s2.data.dmem := (Y1.mono (fun _ h ↦ h) (by decide)).trans (Y2.mono (fun _ h ↦ h) (by decide))
  have M2 := M1.keep Y2 rfl
  have hsum : sumsE (accN st.data.dmem (firstE c P sl) c.X.T) = (zeroOf (firstStep c gamma).st, infOf (firstStep c gamma).st) := by
    rw [accN_sums, H.done.sums]
    exact first_sums hP5 hinst he.facts.eq
  set a := accN st.data.dmem (firstE c P sl) c.X.T with ha
  obtain ⟨z0, z1, z2⟩ := uE_limbs a.1
  obtain ⟨i0, i1, i2⟩ := uE_limbs a.2
  rw [show uE a.1 = zeroOf (firstStep c gamma).st from congrArg Prod.fst hsum] at z0 z1 z2
  rw [show uE a.2 = infOf (firstStep c gamma).st from congrArg Prod.snd hsum] at i0 i1 i2
  obtain ⟨Sx, hM, hmore⟩ := W.raw
  simp only [toXe, Bool.and_eq_true, decide_eq_true_eq] at hmore
  obtain ⟨⟨⟨v0, v1⟩, v2⟩, v3⟩ := hmore
  have L0 := lanes_of_ok (hM.vregs _ _ v0)
  have L1 := lanes_of_ok (hM.vregs _ _ v1)
  have L2 := lanes_of_ok (hM.vregs _ _ v2)
  have L3 := lanes_of_ok (hM.vregs _ _ v3)
  have rg : ∀ {q : Reg64} (i : Nat), (q, i) ∈ ([(.rbp, 0), (.rbx, 3), (.r13, 6), (.r14, 7), (.r15, 8), (.r12, 9)] : List (Reg64 × Nat)) → (Sym.reg q).eval env = sumWd a i := fun i h ↦ ac.regs _ h
  have rw' : ∀ {o : Nat} (i : Nat), (o, i) ∈ [(120, 2), (80, 1), (64, 10), (72, 4), (368, 11), (376, 5)] → (Sym.load 0 (o + 16) 8).eval env = sumWd a i := fun i h ↦ (ev_loadV (raw (ac.words _ h))).trans (by simp)
  have red : ∀ {x y : BitVec 64} {i : Nat}, x = sumWd a i → y = sumWd a (i + 1) → ProverAsm.Field.reduceHalves x y = ProverAsm.Field.reduceHalves (sumWd a i) (sumWd a (i + 1)) := fun h1 h2 ↦ by rw [h1, h2]
  have f9 : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toXe.words → v.eval env = y → FW c s2.data o y.toNat := fun {o v y} hm hy ↦ by rw [FW, of_eq]; exact W.fw hm hy
  have ps1 : (Sym.load 0 376 8).eval env = c.ps := (ev_loadV f360).trans (by simp)
  have hrl : ((firstStep c gamma).rows c.n).length = 4 * c.n := by simp [StepState.rows, List.length_flatMap, Nat.mul_comm]
  have rows1 : EsAt st.data.dmem P.rwP ((firstStep c gamma).rows c.n) := H.done.es hrl hnw fun t ht j ↦ first_elem hP5 hinst ht j
  exact
    { lt := by omega
      body := A2.body
      rbx := (W.regs (.rbx, .load 0 376 8) (by simp [toXe])).trans ps1
      rcx := (W.regs (.rcx, .ptr 0 296) (by simp [toXe])).trans ((ev_ptrV 296).trans (of_eq c 280).symm)
      rbp := (W.regs (.rbp, .ptr 0 640) (by simp [toXe])).trans ((ev_ptrV 640).trans (of_eq c 624).symm)
      r13 := (W.regs (.r13, .load 0 560 8) (by simp [toXe])).trans (ev_loadV f544)
      r14 := (W.regs (.r14, .ptr 0 320) (by simp [toXe])).trans ((ev_ptrV 320).trans (of_eq c 304).symm)
      wordsA := ⟨M2.nth 0 rfl, M2.nth 1 rfl, M2.nth 2 rfl, M2.nth 3 rfl, M2.nth 4 rfl⟩
      wordsB := ⟨M2.nth 5 rfl, M2.nth 6 rfl, M2.nth 7 rfl, M2.nth 8 rfl, M2.nth 9 rfl, Y.es rfl H.gammaAt, M2.nth 10 rfl⟩
      wordsC := ⟨M2.nth 15 rfl, M2.nth 16 rfl, M2.nth 17 rfl, M2.nth 18 rfl⟩
      wordsD := ⟨M2.nth 42 rfl, M2.nth 43 rfl, M2.nth 44 rfl⟩
      rows := M2.nth 34 rfl
      lim := f9 (o := 120) (v := .lit 144115188075855871) (y := 144115188075855871#64) (by simp [toXe]) rfl
      pos := f9 (o := 776) (v := .bin .add .W64 (.load 0 376 8) (.lit 8)) (by simp [toXe]) (by show (Sym.load 0 376 8).eval env + BitVec.ofNat 64 8 = _; rw [ps1])
      point := ⟨M2.nth 25 rfl, M2.nth 26 rfl, M2.nth 27 rfl⟩
      sumsV := ⟨M2.nth 19 rfl, M2.nth 20 rfl⟩
      packV := ⟨M2.nth 22 rfl, M2.nth 23 rfl⟩
      inSumsV := ⟨M2.nth 12 rfl, M2.nth 13 rfl⟩
      x0 := ⟨(L0 0 (by decide)).trans ((fA_eval (by decide) (s60_eval _)).trans ((red (i := 6) (rg 6 (by simp)) (rg 7 (by simp))).trans i0.symm)),
        (L0 1 (by decide)).trans ((fA_eval (by decide) (s60_eval _)).trans ((red (i := 8) (rg 8 (by simp)) (rg 9 (by simp))).trans i1.symm))⟩
      x1 := ⟨(L1 0 (by decide)).trans ((fB_eval (by decide) (s60_eval _)).trans ((red (i := 0) (rg 0 (by simp)) (rw' (o := 80) 1 (by simp))).trans z0.symm)),
        (L1 1 (by decide)).trans ((fB_eval (by decide) (s60_eval _)).trans ((red (i := 2) (rw' (o := 120) 2 (by simp)) (rg 3 (by simp))).trans z1.symm))⟩
      x2 := ⟨(L2 0 (by decide)).trans ((fC_eval (by decide) (t60_eval _)).trans ((red (i := 10) (rw' (o := 64) 10 (by simp)) (rw' (o := 368) 11 (by simp))).trans i2.symm)),
        (L2 1 (by decide)).trans ((fC_eval (by decide) (t60_eval _)).trans ((red (i := 4) (rw' (o := 72) 4 (by simp)) (rw' (o := 376) 5 (by simp))).trans z2.symm))⟩
      x3 := ⟨L3 0 (by decide), L3 1 (by decide)⟩
      inputs := Y.blk (b := (P.inP, 98304)) (by simp [StepPtrs.blocks]) (by rw [inputsT_cnt]) H.inputs
      pointAt := es_of (f := fun _ ↦ ⟨0, 0, 0⟩) (by show P.ptP.toNat + 24 * 0 ≤ 2 ^ 64; omega) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) fun _ h ↦ absurd h (Nat.not_lt_zero _)
      rowsAt := Y.blk (b := (P.rwP, 96 * c.n)) mR (by show 24 * ((firstStep c gamma).rows c.n).length ≤ 96 * c.n; rw [hrl]; omega) rows1
      held := Y.held tabs_blocks fun b hb ↦ H.held b (by
        rcases List.mem_cons.mp hb with rfl | hb
        · simp [Prove.OpenMoved.taken]
        · rw [List.mem_singleton.mp hb]; simp [Prove.OpenMoved.taken])
      drive := first_drive H.drive }

end

section
variable [Host] {k k1 k2 S Sj Sa Sc : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {gamma : E} {inP suP : BitVec 64}

/-- **From the steps' sums to the start of the first round** (directives `737` to `1224`), or a refused allocation. -/
theorem SumsCut.toRound (C : StepsCtx k k1 k2 S Sj Sa c) (he : OEntry c) (heq : EqTableAbort c.rt Sc c.X) (hSc : 160 ≤ Sc) (hS : Fits c (frameSize + stackFor c.P Sc)) (H : SumsCut c lines inP suP gamma sp pf pv σ st.data)
    (hpc : st.pc = Host.addrOf (k + 737)) (h0 : Reaches s st) :
    Eventually (step1 Host.exe) (OutL k s fun st' ↦ Reaches s st' ∧ st'.pc = Host.addrOf (k + 1224) ∧ ∃ lines' P σ', P.inP = inP ∧ P.ptP.toNat % 8 = 0 ∧ RoundCut c 0 lines' P (firstStep c gamma) sp pf pv σ' st'.data) st := by
  refine H.toMid C.lib C.code he heq hSc hS hpc h0 fun s1 σ1 lines1 P hP hal M p1 r1 ↦ ?_
  refine M.toHead C.lib C.code he C.threads p1 r1 fun s2 σ2 sl pe ef M2 p2 r2 ↦ ?_
  refine withReach (fun R hR ↦ (M2.dispatch C.code C.first he C.file C.site C.firstRoom p2).bind hR) fun s3 ⟨p3, lines3, σ3, M3⟩ r3 ↦ ?_
  exact (M3.reduce C.lib C.code he C.threads p3 (r2.trans r3)).mono fun s4 ⟨r4, p4, σ4, M4⟩ ↦ .inl ⟨r4, p4, _, P, σ4, hP, hal, M4⟩

/-- **From the steps' sums to the end of the rounds over the step** (directives `737` to `1883`), or a refused allocation. -/
theorem SumsCut.steps (C : StepsCtx k k1 k2 S Sj Sa c) (he : OEntry c) (heq : EqTableAbort c.rt Sc c.X) (hSc : 160 ≤ Sc) (hS : Fits c (frameSize + stackFor c.P Sc)) (H : SumsCut c lines inP suP gamma sp pf pv σ st.data)
    (hpc : st.pc = Host.addrOf (k + 737)) (h0 : Reaches s st) :
    Eventually (step1 Host.exe) (OutL k s fun st' ↦ Reaches s st' ∧ st'.pc = Host.addrOf (k + 1883) ∧ ∃ lines' ptP x' sp' pf' pv' σ', StepsCut c lines' inP ptP x' sp' pf' pv' σ' st'.data) st := by
  refine (H.toRound C he heq hSc hS hpc h0).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨r1, p1, l1, P, σ1, hP, -, M⟩ | h1
  · exact (RoundCut.rounds C he c.nv (r := 0) (by omega) M p1 r1).mono fun s5 h5 ↦ h5.imp (fun ⟨r5, p5, l, x, a, b, d, e, h⟩ ↦ ⟨r5, p5, l, P.ptP, x, a, b, d, e, hP ▸ h⟩) id
  · exact .done _ (.inr h1)

end

end

#guard_axioms SumsCut.steps

end ProverX64V3Clmul.KeccakGkr.OpenFn
