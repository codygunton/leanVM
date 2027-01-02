module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextJob
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Reduce
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Reduce
import ProverAsm.Heavy

/-!
# A round's two sums are added up, and the slots and the old rows are freed (x86-64)

- `AccR`: twelve registers hold the words of two unreduced sums;
- `next_turns`: the loop over the slots (directives `1565` to `1633`); a slot whose first word is not `1` adds nothing;
- `NextEnd.sums`: from the end of the dispatch to the reduction (directive `1664`).
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (ranOk_get decNat nat64)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The registers `rg` hold the words of the sums `s`. -/
def AccR (rg : List Reg64) (m : MachineData) (s : Sums) : Prop := ∀ i < 12, reg m (rg.getD i .rax) = sumWd s i

/-- The registers of the sums in the dispatch that folds the rows. -/
abbrev rg9 : List Reg64 := [.r12, .r14, .r13, .rbx, .rsi, .r8, .r10, .r15, .r9, .r11, .rdi, .rbp]

/-! ## The walks' ends -/

abbrev tgC : SBool := .not (.cmp .eq .W64 (.load 1 0 8) (.lit 1))
abbrev nxS : Sym := .bin .sub .W64 (.reg .rax) (.lit 18446744073709551488)
abbrev ndC : SBool := .cmp .eq .W64 (.reg .rdx) nxS
/-- A full slot's words are added. -/
def accX : List (Reg64 × Sym) := (List.range 12).map fun i ↦ (rg9.getD i .rax, xoS (.load 1 (8 + 8 * i) 8) (.reg (rg9.getD i .rax)))
def toS (i : Nat) (e t : Bool) : To where
  stop := .at i
  conds := [(ndC, e), (tgC, !t)]
  regs := [(.rax, nxS), (.rdx, .reg .rdx)] ++ if t then [] else same rg9
  more := if t then nrm accX [] else fun _ ↦ true

abbrev ntC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)
def toSdR : To where
  stop := .at 1621
  conds := [(ntC, true)]
def toSs : To where
  stop := .at 1565
  regs := [(.rax, .lit 0), (.rdx, .bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 7)) (.bin .shl .W64 (.load 0 96 8) (.lit 7)))] ++ rg9.map fun r ↦ (r, .lit 0)

abbrev f1C : SBool := .cmp .eq .W64 (.load 0 616 8) (.lit 0)
abbrev f2C : SBool := .cmp .eq .W64 (.load 0 104 8) (.lit 0)
def toFd (i : Nat) (b : SBool) : To where
  stop := .at i
  conds := [(b, true)]
  fr := [(0, 840)]
def toF1 : To where
  stop := .call "free" 1646
  rsp := 8
  regs := (.rdi, .load 0 80 8) :: same [.rbx, .rbp, .r12, .r13, .r14, .r15]
  words := [(0, 656, .reg .r11), (0, 584, .reg .r10), (0, 184, .reg .r9), (0, 256, .reg .r8), (0, 384, .reg .rdi), (0, 96, .reg .rsi)]
  fr := [(96, 104), (184, 192), (256, 264), (384, 392), (584, 592), (656, 664)]
def toF2 : To where
  stop := .call "free" 1658
  rsp := 8
  regs := (.rdi, .load 0 112 8) :: same [.rbx, .rbp, .r12, .r13, .r14, .r15]
def toF3 : To where
  stop := .at 1664
  regs := [(.r11, .load 0 656 8), (.r10, .load 0 584 8), (.r9, .load 0 184 8), (.r8, .load 0 256 8), (.rdi, .load 0 384 8), (.rsi, .load 0 96 8)] ++ same [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- What the stretch writes of the frame. -/
abbrev sumRgR : List (Nat × Nat) := [(0, 16), (96, 104), (184, 192), (256, 264), (384, 392), (584, 592), (656, 664)]

/-- The round's pointers with the new rows at `p`. -/
def StepPtrs.next (P : StepPtrs) (p : BitVec 64) : StepPtrs := { P with rwP := p }

end

public section

theorem ssRun : ∃ lv, run code jumpTargets [1565, 1621] 1539 (withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSdR, toSs].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem stRun : ∃ lv, run code jumpTargets [1565, 1634] 1565 (withB [] (withV [] (vS [128] [1] [(.rsp, .ptr 0 16)] [] [] [(.bin .add .W64 (.load 0 80 8) (.reg .rax), 1, 0)]))) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toS 1634 true false, toS 1565 false false, toS 1634 true true, toS 1565 false true].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem f1Run : ∃ lv, run code jumpTargets [1652, 1664] 1634 (vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "free"⟩] [] [(.label "free@GOTPCREL", 1, 0)]) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toFd 1652 f1C, toF1].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem f2Run : ∃ lv, run code jumpTargets [1664] 1646 (vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "free"⟩] [] [(.label "free@GOTPCREL", 1, 0)]) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toFd 1664 f2C, toF2].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem f3Run : ∃ lv, run code jumpTargets [1664] 1658 (withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toF3].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

/-- **The run's blocks in another order.** -/
theorem ORun.permB [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} (h : ORun c lines bl sp pf pv σ m) (hp : bl.Perm bl') : ORun c lines bl' sp pf pv σ m :=
  { h with
    blocks := fun b hb ↦ h.blocks b (hp.mem_iff.mpr hb)
    blApart := (hp.pairwise_iff fun h ↦ Or.symm h).mp h.blApart
    blOff := fun b hb ↦ h.blOff b (hp.mem_iff.mpr hb) }

theorem AtL.permB [Host] {k i : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState} (h : AtL k c lines bl sp pf pv σ i st) (hp : bl.Perm bl') : AtL k c lines bl' sp pf pv σ i st :=
  ⟨⟨h.rsp, h.df, h.saved, h.run.permB hp⟩, h.pc⟩

section
variable [Host] {k S r T : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s s0 st : MachineState} {P : StepPtrs} {x : StepState} {ch : E} {rwN sl : BitVec 64} {pe ef : Nat} {E : RsEnv}

/-- **The loop over the slots**, `j` of them added. -/
theorem next_turns (hp : Placed openCode k) (he : OEntry c) (hT : 128 * T < 2 ^ 63) (hsl : (E.slots, 128 * T) ∈ bl) (f64 : FW c s0.data 64 E.slots.toNat) (hm : ∀ i < 128 * T, (s0.data.dmem.get? (E.slots + BitVec.ofNat 64 i)).isSome)
    (tag : ∀ w < T, (WordAt s0.data.dmem (slotAddr E w) 8 1 ∧ slotAcc s0.data.dmem (slotAddr E w) = (unredAt s0.data.dmem (slotAddr E w + 8#64), unredAt s0.data.dmem (slotAddr E w + 56#64))) ∨
      (WordAt s0.data.dmem (slotAddr E w) 8 0 ∧ slotAcc s0.data.dmem (slotAddr E w) = (unredZero, unredZero))) (f : Nat) :
    ∀ {j : Nat} {st : MachineState}, T = j + f + 1 → AtL k c lines bl sp pf pv σ 1565 st → Stay c bl [(0, 16)] s0.data.dmem st.data.dmem → reg st.data .rax = BitVec.ofNat 64 (128 * j) → reg st.data .rdx = BitVec.ofNat 64 (128 * T) →
      AccR rg9 st.data (accN s0.data.dmem E j) → Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp pf pv σ 1634 st' ∧ Stay c bl [(0, 16)] s0.data.dmem st'.data.dmem ∧ AccR rg9 st'.data (accN s0.data.dmem E T)) st := by
  classical
  induction f with
  | zero | succ f ih =>
    intro j st ht H Y ax dx ac
    have hjT : j < T := by omega
    set a := slotAddr E j with ha
    have ha' : a = E.slots + BitVec.ofNat 64 (128 * j) := rfl
    have hle : 128 * j + 128 ≤ 128 * T := by omega
    have f64' : WordAt st.data.dmem (c.l + BitVec.ofNat 64 80) 8 E.slots.toNat := by have := Y.fw (o := 64) rfl f64; rwa [FW, of_eq] at this
    set env := VEnv st.data c.dc [(a, 128)] [1] (fun _ ↦ 0) with henv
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
    have ndE : ndC.eval env = decide (T = j + 1) := by
      show decide (reg st.data .rdx = nxS.eval env) = _
      rw [nx, dx, decNat (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    -- The sums after the turn.
    have main : ∀ {i : Nat} {e t : Bool} {s1 : MachineState}, Went k c lines bl sp pf pv σ env (toS i e t) st s1 → decide (T = j + 1) = e ∧ Stay c bl [(0, 16)] s0.data.dmem s1.data.dmem ∧ reg s1.data .rax = BitVec.ofNat 64 (128 * (j + 1)) ∧
        reg s1.data .rdx = BitVec.ofNat 64 (128 * T) ∧ AccR rg9 s1.data (accN s0.data.dmem E (j + 1)) := fun {i e t s1} W ↦ by
      have hc1 := ndE.symm.trans (W.conds (ndC, e) (by simp [toS]))
      have hc2 := tagE.symm.trans (W.conds (tgC, !t) (by simp [toS]))
      refine ⟨hc1, Y.trans (stay_of he H.run W.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩), (W.regs (.rax, nxS) (by simp [toS])).trans nx, (W.regs (.rdx, .reg .rdx) (by simp [toS])).trans dx, fun u hu ↦ ?_⟩
      show _ = sumWd (xorP _ _) u
      rw [sumW_xor]
      cases t with
      | false =>
        have h1 : ¬WordAt s0.data.dmem a 8 1 := by simpa using hc2
        rw [((tag j hjT).resolve_left fun h ↦ h1 h.1).2, sumW_zero, show (0 : BitVec 64) = 0#64 from rfl, BitVec.xor_zero, ← ac u hu]
        have hm : rg9.getD u .rax ∈ rg9 := by rw [List.getD_eq_getElem _ _ (show u < rg9.length from hu)]; exact List.getElem_mem _
        exact W.regs (_, .reg _) (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩))
      | true =>
        have h1 : WordAt s0.data.dmem a 8 1 := by simpa using hc2
        have hv := ((tag j hjT).resolve_right fun h ↦ absurd (h.1.2.symm.trans h1.2) (by decide)).2
        have hw := slot_word (d := s0.data.dmem) (a := a) (fun i hi ↦ by rw [ha', Prove.add_add_ofNat]; exact hm _ (by omega)) hu
        refine (W.nreg (rg := accX) (vr := []) rfl (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)).trans ?_
        show BinOp.apply .xor .W64 ((Sym.load 1 (8 + 8 * u) 8).eval env) (reg st.data (rg9.getD u .rax)) = _
        rw [ld (by omega) hw, ac u hu, xor_ap, hv, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.xor_comm]
    refine H.goW hp he [(a, 128)] (fun _ ↦ 0) (ro := [1]) (dead := []) stRun ⟨rfl, trivial⟩ rfl ⟨(H.run.block_reg he hsl).sub (by decide) hle, trivial⟩ (ap_one _ _) trivial trivial ⟨?_, trivial⟩ trivial trivial trivial
      ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s1 A1 W ↦ ?_, fun s1 A1 W ↦ ?_, fun s1 A1 W ↦ ?_, fun s1 A1 W ↦ ?_, trivial⟩
    · show (Sym.load 0 80 8).eval env + reg st.data .rax = env.base 1 + BitVec.ofInt 64 0
      rw [ev_loadV f64', hb1, ax, ha', BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (BitVec.add_zero _).symm
    all_goals
      obtain ⟨m1, m2, m3, m4, m5⟩ := main W
      first
        | have e : T = j + 1 := of_decide_eq_true m1
          exact .done _ ⟨A1, m2, by rw [e]; exact e ▸ m5⟩
        | have e : ¬T = j + 1 := of_decide_eq_false m1
          first
            | exact absurd ht e
            | exact ih (by omega) A1 m2 m3 m4 m5

/-- **From the end of the dispatch to the reduction**: the sums of the slots in registers, the slots and the old rows freed. -/
theorem NextEnd.sums {R : MachineState → Prop} (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * c.X.T < 2 ^ 63) (H : NextEnd c r lines P x ch sp pf pv σ rwN sl pe ef st.data) (hpc : st.pc = Host.addrOf (k + 1539)) (h0 : Reaches s st)
    (cont : ∀ st' σ', AtL k c lines ((P.next rwN).blocks c (2 ^ (c.nv - (r + 1)))) sp pf pv σ' 1664 st' → AccR rg9 st'.data (accN st.data.dmem (nextE c rwN sl) c.X.T) → Stay c ((P.next rwN).blocks c (2 ^ (c.nv - (r + 1)))) sumRgR st.data.dmem st'.data.dmem →
      Reaches s st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hT1 : 1 ≤ c.X.T := by obtain ⟨_, _, _, _, _, _, hT1⟩ := H.body.run.disp.pub.topo; exact hT1
  have hN : 2 ≤ 2 ^ (c.nv - r) := by rw [half_rows H.lt]; have := Nat.two_pow_pos (c.nv - (r + 1)); omega
  have A0 := H.body.atL hpc
  have R0 := A0.run
  have m1 : (sl, 128 * c.X.T) ∈ headBl c P r rwN sl := List.mem_cons_self ..
  have m3 : (P.rwP, 96 * 2 ^ (c.nv - r)) ∈ headBl c P r rwN sl := by simp [headBl, StepPtrs.blocks]
  have hnN : 96 * 2 ^ (c.nv - r) ≤ 2 ^ 64 := by
    have : NoWrap P.rwP (96 * 2 ^ (c.nv - r)) := (R0.block_reg he m3).2.2.1
    unfold NoWrap at this
    omega
  have pe' := H.slots.2.1
  rw [FW, of_eq] at pe'
  -- The registers are zero.
  refine A0.goW hp he [] (fun _ ↦ 0) (ro := []) (dead := []) ssRun trivial rfl trivial ap_nil trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s1 _ W ↦ ?_, fun s1 A1 W ↦ ?_, trivial⟩
  · have hc : decide (reg st.data .rbx &&& reg st.data .rbx = BitVec.ofNat 64 0) = true := W.conds (ntC, true) (by simp [toSdR])
    rw [H.rbx, BitVec.and_self, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  have Y1 : Stay c (headBl c P r rwN sl) [(0, 16)] st.data.dmem s1.data.dmem := stay_of he R0 W.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have dx : reg s1.data .rdx = BitVec.ofNat 64 (128 * c.X.T) := by
    refine (W.regs (.rdx, .bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 7)) (.bin .shl .W64 (.load 0 96 8) (.lit 7))) (by simp [toSs])).trans ?_
    show BinOp.apply .shl .W64 (reg st.data .rbp) (BitVec.ofNat 64 7) + BinOp.apply .shl .W64 ((Sym.load 0 96 8).eval _) (BitVec.ofNat 64 7) = _
    rw [ev_loadV pe', H.rbp, ProverX64V3Clmul.Trace.shl_apply _ 7 (by decide), ProverX64V3Clmul.Trace.shl_apply _ 7 (by decide), ← BitVec.ofNat_add, ← H.sum]
    exact congrArg _ (by omega)
  have ac0 : AccR rg9 s1.data (accN st.data.dmem (nextE c rwN sl) 0) := fun i hi ↦ by
    show _ = sumWd (unredZero, unredZero) i
    rw [sumW_zero]
    have hm : rg9.getD i .rax ∈ rg9 := by rw [List.getD_eq_getElem _ _ (show i < rg9.length from hi)]; exact List.getElem_mem _
    exact W.regs (_, .lit 0) (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩))
  refine withReach (P := fun st' ↦ AtL k c lines (headBl c P r rwN sl) sp pf pv σ 1634 st' ∧ Stay c (headBl c P r rwN sl) [(0, 16)] st.data.dmem st'.data.dmem ∧ AccR rg9 st'.data (accN st.data.dmem (nextE c rwN sl) c.X.T))
    (fun R hR ↦ (next_turns (s0 := st) (E := nextE c rwN sl) hp he hT m1 H.slots.1 (R0.block_reg he m1).2.1 H.done.tag (c.X.T - 1) (j := 0) (by omega) A1 Y1 (W.regs (.rax, .lit 0) (by simp [toSs])) dx ac0).bind hR) fun s2 ⟨A2, Y2, ac2⟩ r2 ↦ ?_
  have f64 := Y2.fw (o := 64) rfl H.slots.1
  have f600 := Y2.fw (o := 600) rfl H.slots.2.2
  rw [FW, of_eq] at f64 f600
  -- The slots are freed.
  obtain ⟨g1, g2⟩ := A2.got he (f := "free") (by decide)
  refine A2.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1646)).toBitVec (dead := []) f1Run ⟨rfl, trivial⟩ ⟨g1, trivial⟩ (ap_ro (by simp)) trivial ⟨by exact g2, trivial⟩ trivial
    ⟨got_al (r := 1) (n := 8) "free" rfl rfl, trivial⟩ trivial ⟨trivial, rfl, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s3 W3 _ ↦ ?_, fun s3 W3 _ ↦ ?_, trivial⟩
  · have hc : decide ((Sym.load 0 616 8).eval _ = BitVec.ofNat 64 0) = true := W3.conds (f1C, true) (by simp [toFd])
    rw [ev_loadV f600, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  have A3 := W3.call he A2 (ours0 rfl) rfl rfl
  have Y3 : Stay c (headBl c P r rwN sl) sumRgR s2.data.dmem s3.data.dmem := stay_of he A2.run W3.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have hbl := R0.blApart
  simp only [headBl, List.pairwise_cons] at hbl
  have sl3 : reg s3.data .rdi = sl := (W3.regs (.rdi, .load 0 80 8) (by simp [toF1])).trans ((ev_loadV f64).trans (by simp))
  refine A3.free L he ((h0.trans W.reach).trans (r2.trans W3.reach)) (b := (sl, 128 * c.X.T)) sl3 m1 (bl' := (rwN, 96 * 2 ^ (c.nv - (r + 1))) :: P.blocks c (2 ^ (c.nv - r))) (List.sublist_cons_self ..) (fun h ↦ R0.blk_ne he (hbl.1 _ h) m1 rfl) fun s4 σ4 A4 K4 B4 r4 ↦ ?_
  have Y4 : Stay c ((rwN, 96 * 2 ^ (c.nv - (r + 1))) :: P.blocks c (2 ^ (c.nv - r))) sumRgR s3.data.dmem s4.data.dmem := Stay.mono ⟨K4.lst.frame, B4⟩ (fun _ h ↦ h) (by decide)
  have Y04 : Stay c ((rwN, 96 * 2 ^ (c.nv - (r + 1))) :: P.blocks c (2 ^ (c.nv - r))) sumRgR st.data.dmem s4.data.dmem := (((Y2.mono (fun _ h ↦ h) (by decide)).trans Y3).mono (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h).trans Y4
  have f88 := Y04.fw (o := 88) rfl H.old.1
  have f96 := Y04.fw (o := 96) rfl H.old.2
  rw [FW, of_eq] at f88 f96
  -- The old rows are freed.
  obtain ⟨g1, g2⟩ := A4.got he (f := "free") (by decide)
  refine A4.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1658)).toBitVec (dead := []) f2Run ⟨rfl, trivial⟩ ⟨g1, trivial⟩ (ap_ro (by simp)) trivial ⟨by exact g2, trivial⟩ trivial
    ⟨got_al (r := 1) (n := 8) "free" rfl rfl, trivial⟩ trivial ⟨trivial, rfl, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s5 W5 _ ↦ ?_, fun s5 W5 _ ↦ ?_, trivial⟩
  · have hc : decide ((Sym.load 0 104 8).eval _ = BitVec.ofNat 64 0) = true := W5.conds (f2C, true) (by simp [toFd])
    rw [ev_loadV f88, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  have A5 := W5.call he A4 (ours0 rfl) rfl rfl
  have Y5 : Stay c ((rwN, 96 * 2 ^ (c.nv - (r + 1))) :: P.blocks c (2 ^ (c.nv - r))) [(0, 16)] s4.data.dmem s5.data.dmem := stay_of he A4.run W5.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have rw5 : reg s5.data .rdi = P.rwP := (W5.regs (.rdi, .load 0 112 8) (by simp [toF2])).trans ((ev_loadV f96).trans (by simp))
  have m4 : (P.rwP, 96 * 2 ^ (c.nv - r)) ∈ (rwN, 96 * 2 ^ (c.nv - (r + 1))) :: P.blocks c (2 ^ (c.nv - r)) := by simp [StepPtrs.blocks]
  have hb2 := A4.run.blApart
  simp only [StepPtrs.blocks, List.pairwise_cons] at hb2
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := hb2
  have hm : ∀ b ∈ (rwN, 96 * 2 ^ (c.nv - (r + 1))) :: (P.inP, 98304) :: (P.suP, 24 * c.n) :: (P.pkP, 24 * 2 ^ c.P) :: (P.ptP, 24 * c.nv) :: c.mv.taken, Apart P.rwP (96 * 2 ^ (c.nv - r)) b.1 b.2 := by
    have hq : ∀ {l : List Region}, (P.rwP, 96 * 2 ^ (c.nv - r)) ∈ l ++ (P.rwP, 96 * 2 ^ (c.nv - r)) :: c.mv.taken := List.mem_append_right _ (List.mem_cons_self ..)
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | hb
    · exact Or.symm (d1 _ (hq (l := [_, _, _, _])))
    · exact Or.symm (d2 _ (hq (l := [_, _, _])))
    · exact Or.symm (d3 _ (hq (l := [_, _])))
    · exact Or.symm (d4 _ (hq (l := [_])))
    · exact Or.symm (d5 _ (hq (l := [])))
    · exact d6 b hb
  have hsub : ((rwN, 96 * 2 ^ (c.nv - (r + 1))) :: (P.inP, 98304) :: (P.suP, 24 * c.n) :: (P.pkP, 24 * 2 ^ c.P) :: (P.ptP, 24 * c.nv) :: c.mv.taken : List Region).Sublist ((rwN, 96 * 2 ^ (c.nv - (r + 1))) :: P.blocks c (2 ^ (c.nv - r))) := by
    unfold StepPtrs.blocks
    exact ((((((List.sublist_cons_self _ _).cons_cons _).cons_cons _).cons_cons _).cons_cons _).cons_cons _)
  refine A5.free L he (r4.trans W5.reach) (b := (P.rwP, 96 * 2 ^ (c.nv - r))) rw5 m4 hsub (fun h ↦ A4.run.blk_ne he (hm _ h) m4 rfl) fun s6 σ6 A6 K6 B6 r6 ↦ ?_
  have hperm : ((rwN, 96 * 2 ^ (c.nv - (r + 1))) :: (P.inP, 98304) :: (P.suP, 24 * c.n) :: (P.pkP, 24 * 2 ^ c.P) :: (P.ptP, 24 * c.nv) :: c.mv.taken : List Region).Perm ((P.next rwN).blocks c (2 ^ (c.nv - (r + 1)))) :=
    (List.perm_middle (l₁ := [(P.inP, 98304), (P.suP, 24 * c.n), (P.pkP, 24 * 2 ^ c.P), (P.ptP, 24 * c.nv)]) (l₂ := c.mv.taken)).symm
  have B6' := A6.permB hperm
  have inb : ∀ b ∈ (P.next rwN).blocks c (2 ^ (c.nv - (r + 1))), b ∈ (rwN, 96 * 2 ^ (c.nv - (r + 1))) :: P.blocks c (2 ^ (c.nv - r)) := fun b hb ↦ hsub.subset (hperm.mem_iff.mpr hb)
  have Y6 : Stay c ((P.next rwN).blocks c (2 ^ (c.nv - (r + 1)))) sumRgR s5.data.dmem s6.data.dmem := Stay.mono ⟨K6.lst.frame, B6⟩ (fun _ h ↦ hperm.mem_iff.mpr h) (by decide)
  have Y56 := (Y5.mono inb (dr' := [(0, 16)]) fun _ h ↦ h).trans (Stay.mono ⟨K6.lst.frame, B6⟩ (fun _ h ↦ hperm.mem_iff.mpr h) fun _ h ↦ h)
  have Y36 : ∀ {o v : Nat}, okF [(0, 16)] o 8 = true → FW c s3.data o v → FW c s6.data o v := fun h hw ↦ Y56.fw h (Stay.fw (bl := (rwN, 96 * 2 ^ (c.nv - (r + 1))) :: P.blocks c (2 ^ (c.nv - r))) ⟨K4.lst.frame, B4⟩ h hw)
  refine B6'.goW hp he [] (fun _ ↦ 0) (ro := []) (dead := []) f3Run trivial rfl trivial ap_nil trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun s7 A7 W7 ↦ ?_, trivial⟩
  have Y7 : Stay c ((P.next rwN).blocks c (2 ^ (c.nv - (r + 1)))) [(0, 16)] s6.data.dmem s7.data.dmem := stay_of he B6'.run W7.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  refine cont s7 σ6 A7 (fun i hi ↦ ?_) ((((Y04.mono inb fun _ h ↦ h).trans (Y5.mono inb (by decide))).trans Y6).trans (Y7.mono (fun _ h ↦ h) (by decide))) (r6.trans W7.reach)
  -- The registers: kept by the callees, or read back.
  have kk : ∀ r, calleeSaved r = true → (r, Sym.reg r) ∈ toF1.regs → (r, Sym.reg r) ∈ toF2.regs → (r, Sym.reg r) ∈ toF3.regs → reg s7.data r = reg s2.data r := fun r h h1 h2 h3 ↦
    (W7.regs _ h3).trans ((K6.regs r h).trans ((W5.regs _ h2).trans ((K4.regs r h).trans (W3.regs _ h1))))
  have sp : ∀ {r : Reg64} {o : Nat}, (0, o + 16, Sym.reg r) ∈ toF1.words → (r, Sym.load 0 (o + 16) 8) ∈ toF3.regs → okF [(0, 16)] o 8 = true → reg s7.data r = reg s2.data r := fun {r o} h1 h2 h3 ↦ by
    have hw : FW c s3.data o (reg s2.data r).toNat := by rw [FW, of_eq]; exact W3.fw h1 rfl
    have hw := Y36 h3 hw
    rw [FW, of_eq] at hw
    exact (W7.regs _ h2).trans ((ev_loadV hw).trans (by simp))
  refine Eq.trans ?_ (ac2 i hi)
  interval_cases i
  · exact kk .r12 rfl (by simp [toF1, same]) (by simp [toF2, same]) (by simp [toF3, same])
  · exact kk .r14 rfl (by simp [toF1, same]) (by simp [toF2, same]) (by simp [toF3, same])
  · exact kk .r13 rfl (by simp [toF1, same]) (by simp [toF2, same]) (by simp [toF3, same])
  · exact kk .rbx rfl (by simp [toF1, same]) (by simp [toF2, same]) (by simp [toF3, same])
  · exact sp (r := .rsi) (o := 80) (by simp [toF1]) (by simp [toF3]) rfl
  · exact sp (r := .r8) (o := 240) (by simp [toF1]) (by simp [toF3]) rfl
  · exact sp (r := .r10) (o := 568) (by simp [toF1]) (by simp [toF3]) rfl
  · exact kk .r15 rfl (by simp [toF1, same]) (by simp [toF2, same]) (by simp [toF3, same])
  · exact sp (r := .r9) (o := 168) (by simp [toF1]) (by simp [toF3]) rfl
  · exact sp (r := .r11) (o := 640) (by simp [toF1]) (by simp [toF3]) rfl
  · exact sp (r := .rdi) (o := 368) (by simp [toF1]) (by simp [toF3]) rfl
  · exact kk .rbp rfl (by simp [toF1, same]) (by simp [toF2, same]) (by simp [toF3, same])

end

end

#guard_axioms next_turns
#guard_axioms NextEnd.sums

end ProverX64V3Clmul.KeccakGkr.OpenFn
