module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.DlogStep
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.ExitAt

/-!
# `walk::<Mem>`'s hint handlers (x86-64): `in_k` and `bounded_dlog` of a word

`DigitDecomposeExp` reads two words this way (the value's, the start's cell's): past `Mem::get`'s
`cmove` (RAX the word), `in_k`'s test (`NotInK` at `iE`, `ExecError::new` back at `iR`, then the
error exit), else `bounded_dlog(752(%rsp), c0, nb)` (`nb` the symbol `nbS`), back at `iB`.
`DlogWalk` states the walks' shape; `dlog_call`: from such a word, the handler's end with `NotInK`,
or the word in `K` (`x`) and `AtDlogG`: the loop at the callee's state, `bounded_dlog(x, nb)` at
slot `752`, the rest of the frame as at the walk's start.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec WordE execErrorNewLabel)
open ProverX64V3Clmul.Hints (DlogSpec dlogFrame boundedDlogLabel)
open ProverAsm.Model.Execute (Mem Fault inK)
open LeanVM.Parameters (E K)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sNone EndAt)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (sWord sAlign notKC notKC_eval FaultCall
  FaultRet local_off752 k_ofBitVec)

@[expose] public section

/-- **An `in_k` and `bounded_dlog` of a word's walks**: from `i0` (`sWord`, the word RAX, the hint
R14), `NotInK` at `iE` (nothing written) or `bounded_dlog`'s call (RDI slot `752`, RSI the word's
lane `0`, EDX `nbS`; back at `iB`); `NotInK`'s `ExecError::new` (tag `2`, back at `iR`) and its
copy to the result. -/
structure DlogWalk (i0 iE iR iB : Nat) (nbS : Sym) : Prop where
  w : ∃ S0 S1 : SState, run ExecuteMem.code jt [iE] i0 sWord =
      some [⟨[(notKC, true)], S0, .at iE⟩, ⟨[(notKC, false)], S1, .call boundedDlogLabel iB⟩] ∧
    S0.mem = [] ∧ S0.reg .rsp = some (.ptr 0 8) ∧
    S1.reg .rdi = some (.ptr 0 760) ∧ S1.reg .rsi = some (.load 5 0 8) ∧
    S1.reg .rdx = some nbS ∧ S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .r14 = some (.ptr 6 0) ∧
    S1.reg .rbp = some (.ptr 2 0) ∧
    writesWithin S1 [(0, 0, 8)] = true ∧ frameFree true [5, 6] [(0, 0, 8)] = true
  e : ∃ S : SState, run ExecuteMem.code jt [] iE sNone = some [⟨[], S, .call execErrorNewLabel iR⟩] ∧
    FaultCall S (.lit 2)
  r : ∃ S : SState, run ExecuteMem.code jt [7658] iR sAlign = some [⟨[], S, .at 7658⟩] ∧ FaultRet S []

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **Back from `bounded_dlog`** at `iB`, the walk started at `d0` with the loop at `s1`: the loop
at `s1` with the callee's runtime and `TABLE`, a `Step` from the entry `m`, the locals kept;
`bounded_dlog(x, nb)` at slot `752`, R14 the hint `h`, RBP the `Mem`, the frame but slot `752` as at `d0`. -/
def AtDlogG (c : Ctx) (k iB : Nat) (s : LS) (L : Nat) (m : MachineData) (s1 : LS) (h : BitVec 64)
    (x : K) (nb : Nat) (d0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + iB) ∧ ∃ (σ' : RtState) (tb' : Option Hints.GPowHdr),
    On c { s1 with σ := σ', tb := tb' } L st.data ∧
    Step c s { s1 with σ := σ', tb := tb' } [] m st.data ∧ KeepsLocals c true m st.data ∧
    DlogOut st.data.dmem (c.slot 752) (ProverAsm.Model.Hints.boundedDlog x nb) ∧
    reg st.data .r14 = h ∧ reg st.data .rbp = c.ma ∧
    ∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 752) 32 p →
      st.data.dmem.get? p = d0.dmem.get? p

/-- The walk's frame above `R` is in the loop's frame. -/
theorem walk_inFrame (hon : On c s L m) {p : BitVec 64} (hp : InRange c.R walkFrame p) :
    InRange (c.R - 8#64) frameBytes p := by
  have hnw := hon.frame_noWrap
  obtain ⟨hS8, hR⟩ := hon.stackN
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  rw [Runtime.inRange_iff (by omega)] at hp
  rw [Runtime.inRange_iff hnw']; omega

/-- **`in_k` and `bounded_dlog` of a word**: from `i0` with the loop at `s1` (a `Step` from the
entry `m`, the locals kept, the run and the rest of `s`), RAX the address of the word `v`, R14 the
hint, RBP the `Mem`, `nbS` the number `nb`: a stop, the handler's end with `NotInK`, or `v` in `K`
and `AtDlogG`. -/
theorem dlog_call (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {Sd : Nat} (hSd : Sd + dlogFrame = c.S) (hD : DlogSpec c.rt Sd)
    {i0 iE iR iB : Nat} {nbS : Sym} (hw : DlogWalk i0 iE iR iB nbS) (hon0 : On c s L m)
    {s1 : LS} {st : MachineState} (hpc : st.pc = Host.addrOf (k + i0)) (hon : On c s1 L st.data)
    (hstep : Step c s s1 [] m st.data) (kl : KeepsLocals c true m st.data)
    (hsame : s1.ks = s.ks ∧ s1.es = s.es) {h : BitVec 64} (hr14 : reg st.data .r14 = h)
    (hrbp : reg st.data .rbp = c.ma)
    (hhint : (Mapped st.data.dmem h 40 ∧ NoWrap h 40) ∧ ∀ r ∈ c.fixedRegs, Apart h 40 r.1 r.2)
    {v : E} (hwE : WordE st.data.dmem (reg st.data .rax) v)
    (hok : (Mapped st.data.dmem (reg st.data .rax) 24 ∧ NoWrap (reg st.data .rax) 24) ∧
      ∀ r ∈ c.fixedRegs, Apart (reg st.data .rax) 24 r.1 r.2)
    {nb : Nat} (hnb : ∀ ret, nbS.eval (c.env st.data [(reg st.data .rax, 24), (h, 40)] [5, 6] ret) =
      BitVec.ofNat 64 nb) (hnbLt : nb < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      (inK v = .error (.notInK v) ∧ EndAt c k s L m (.error (.notInK v)) st') ∨
      ∃ x, inK v = .ok x ∧ AtDlogG c k iB s L m s1 h x nb st.data st') st := by
  obtain ⟨⟨S0, S1, hw0, hmem0, hrsp0', hrdi1, hrsi1, hrdx1, hrsp1, hr141, hrbp1, hww1, hff1⟩,
    ⟨SE, hwE', hfE⟩, ⟨SR, hwR, hfR⟩⟩ := hw
  have hnw := hon.frame_noWrap
  have hprog : ∀ {s' : LS} {d : MachineData}, On c s' L d →
      WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat :=
    fun h ↦ h.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set a := reg st.data .rax with ha
  set env := c.env st.data [(a, 24), (h, 40)] [5, 6] (Host.addrOf (k + iB)).toBitVec with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5 : env.regions[5]? = some (a, 24) := rfl
  have hb6 : env.regions[6]? = some (h, 40) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hok
      · exact hhint)
    (fun j hj ↦ by simp at hj; interval_cases j <;> simp)
  have hm : Match env sWord st.data := by
    refine hon.handler_match (regs := [(.rax, .ptr 5 0), (.r14, .ptr 6 0), (.rbp, .ptr 2 0)])
      (ws := []) (al := []) (labs := []) (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
    · exact hr14.trans ((eval_ptr hb6 0).trans (BitVec.add_zero _)).symm
    · exact hrbp.trans ((eval_ptr (c.env_base_fixed st.data _ [5, 6] _ (j := 2) rfl)
        0).trans (BitVec.add_zero _)).symm
  have hl : ∀ {o w : Nat}, WordAt st.data.dmem (a + BitVec.ofNat 64 o) 8 w →
      env.load 5 o 8 = BitVec.ofNat 64 w := fun hw ↦ load_of_wordAt (Env.base_eq hb5) hw
  have h0 : env.load 5 0 8 = BitVec.ofNat 64 v.c0.lane.toNat :=
    hl (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hwE.1)
  have hkc := notKC_eval (hl hwE.2.1) (hl hwE.2.2)
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (slot_eq c o)
  refine walk_then hpl hw0 hwf ⟨trivial, rfl, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `NotInK`.
    have h' : (SBool.cmp .eq .W64 (.bin .or .W64 (.load 5 16 8) (.load 5 8 8)) (.lit 0)).not.eval
      env = true := hc1
    rw [hkc] at h'
    have hnk : ¬ (v.c1 = 0 ∧ v.c2 = 0) := fun hh ↦ by
      rw [decide_eq_true hh] at h'; exact absurd h' (by decide)
    obtain ⟨hd1, hr1, -, hon1⟩ := hon.leaf_quiet hwf hm1 hmem0 hrsp0'
    refine (BitsBase.fault_exit_at (tv := .lit 2) (ft := 2) hpl hE hbaby hwE'
      (by unfold FaultCall at hfE; exact hfE) hon1 hpc1 (fun _ ↦ rfl)
      (by decide) (by decide) (hprog hon1) (.inr rfl) hwR
      (by unfold FaultRet at hfR; exact hfR)).mono fun st' hf ↦
        .inr (.inl ⟨by simp only [inK, hnk, ↓reduceIte]; rfl,
          EndAt.of_fault hon0 hon hstep kl hsame hf hd1.symm hr1.symm⟩)
  · -- `bounded_dlog(752(%rsp), c0, nb)`.
    have h' : (SBool.cmp .eq .W64 (.bin .or .W64 (.load 5 16 8) (.load 5 8 8)) (.lit 0)).not.eval
      env = false := hc1
    rw [hkc] at h'
    have hk : v.c1 = 0 ∧ v.c2 = 0 := by
      by_contra hh; rw [decide_eq_false hh] at h'; exact absurd h' (by decide)
    have hinK : inK v = .ok v.c0 := by simp only [inK, hk, and_self, ↓reduceIte]; rfl
    obtain ⟨hk1, hs1, hW1, kl1⟩ := hon.leafW hwf hm1 hww1 hff1
    have hrsp : rspOf st1.data = c.R - 8#64 := by
      show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp1]
      exact (eval_ptr hb0 0).trans (by simp)
    have hdf1 : st1.data.df = false := hm1.df.trans hon.df
    have hrdi : reg st1.data .rdi = c.slot 752 := (hm1.regs .rdi _ hrdi1).trans (hslot 752)
    have P := hon.dlogPre hrsp hdf1 hk1 hs1 (fun p hp ↦ ⟨(hW1 p hp).1, (hW1 p hp).2.1⟩) hrdi
      (by decide) hSd
    refine call_leafS (env := env) hpc1 (hD s1.σ s1.tb) P (fun st2 hpc2 hrsp2 hpost ↦ ?_)
      fun st' h ↦ .done _ (.inl h)
    have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
    have hout : ∀ p, InRange (c.slot 752) 32 p → ¬ HeldReads c s1 p ∧ ¬ slotBytes c p :=
      fun p hp ↦ (hon.range_free (lo := 760) (hi := 792) (by decide) (by
        have b := slot_range hnw (o := 752) (n := 32) (by decide) (by decide) hp
        omega)).2
    obtain ⟨-, -, -, ⟨hsv, -⟩, -⟩ := id hpost
    obtain ⟨σ', tb', hon2, hstep2, hdo, hkeep⟩ :=
      hon.of_dlog hrsp hdf1 hk1 hs1 hW1 hrdi (by decide) hout hSd hpost hrsp2' hbaby
    have hrsi : reg st1.data .rsi = BitVec.ofNat 64 v.c0.lane.toNat :=
      (hm1.regs .rsi _ hrsi1).trans h0
    have hrdx : reg st1.data .rdx = BitVec.ofNat 64 nb := (hm1.regs .rdx _ hrdx1).trans (hnb _)
    have hw32 : ((BitVec.ofNat 64 nb).setWidth 32).toNat = nb := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hrsi, hrdx, hw32, k_ofBitVec] at hdo
    refine .done _ (.inr (.inr ⟨v.c0, hinK, hpc2, σ', tb', hon2, Step.trans hon0 hon hstep hstep2,
      fun p hp ↦ ?_, hdo, ?_, ?_, fun p hp hn ↦ ?_⟩))
    · exact (hkeep p (local_inFrame hnw hp) (local_off752 hnw hp)).trans ((kl1 p hp).trans (kl p hp))
    · exact (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ hr141).trans
        ((eval_ptr hb6 0).trans (BitVec.add_zero _)))
    · exact (hsv.1 .rbp rfl).trans ((hm1.regs .rbp _ hrbp1).trans
        ((eval_ptr (c.env_base_fixed st.data _ [5, 6] _ (j := 2) rfl) 0).trans (BitVec.add_zero _)))
    · exact (hkeep p (walk_inFrame hon hp) hn).trans (hs1 p (E3.not_leafW_ret hnw hp))

#guard_axioms walk_inFrame
#guard_axioms dlog_call

end

end ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp
