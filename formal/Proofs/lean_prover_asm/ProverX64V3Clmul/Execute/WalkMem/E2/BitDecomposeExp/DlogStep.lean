module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.ErrPath
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import ProverX64V3Clmul.Execute.WalkMem.E2.Dlog
public import ProverX64V3Clmul.Execute.WalkMem.E2.Post
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.ExitAt

/-!
# `walk::<Mem>`'s `BitDecomposeExp` handler (x86-64): `in_k` and `bounded_dlog`

From `GotWord` at 1645 (RAX the value's word), `w1645` tests the word's high lanes: not both `0`,
`NotInK` (7138, `fault_exit_at`); else it calls `bounded_dlog(752(%rsp), c0, nbits)`
(`Hints.DlogSpec`, `On.dlogPre`, `On.of_dlog`), back at 1656 (`AtDlog`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec WordE)
open ProverX64V3Clmul.Hints (DlogSpec dlogFrame)
open ProverAsm.Model.Execute (RHint maxCells runHint inK)
open LeanVM.Parameters (E K)

@[expose] public section

/-! ## Words in `K` -/

/-- A `K` word is `0` when its lane is. -/
theorem k_eq_zero {x : K} : x = 0 ↔ x.lane.toNat = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h
    cases x with
    | ofLane l =>
      have : l = 0 := UInt64.toNat_inj.mp h
      subst this; rfl

/-- The `K` word of a lane read as a `u64`. -/
theorem k_ofBitVec (x : K) : (⟨UInt64.ofBitVec (BitVec.ofNat 64 x.lane.toNat)⟩ : K) = x := by
  cases x with
  | ofLane l =>
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l.toNat_lt]

section
variable [Kraken.Labels] {env : Env}

/-- **`in_k`'s test**: the word's high lanes not both `0`. -/
theorem notKC_eval {v : E} (h8 : env.load 5 8 8 = BitVec.ofNat 64 v.c1.lane.toNat)
    (h16 : env.load 5 16 8 = BitVec.ofNat 64 v.c2.lane.toNat) :
    (SBool.cmp .eq .W64 (.bin .or .W64 (.load 5 16 8) (.load 5 8 8)) (.lit 0)).not.eval env =
      !decide (v.c1 = 0 ∧ v.c2 = 0) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (env.load 5 16 8) (env.load 5 8 8))
    (BitVec.ofNat 64 0)) = _
  have l1 := v.c1.lane.toNat_lt
  have l2 := v.c2.lane.toNat_lt
  have key : (BitVec.ofNat 64 v.c2.lane.toNat ||| BitVec.ofNat 64 v.c1.lane.toNat ==
      BitVec.ofNat 64 0) = decide (v.c1 = 0 ∧ v.c2 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, k_eq_zero, k_eq_zero]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1,
        Nat.mod_eq_of_lt l2, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_eq_zero_iff] at this
      exact ⟨this.2, this.1⟩
    · rintro ⟨e1, e2⟩
      rw [e1, e2]
      decide
  rw [h8, h16]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, key]

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

omit [Host] in
/-- A local's byte misses slot `752`'s `32` bytes (`bounded_dlog`'s result). -/
theorem local_off752 (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64}
    (hp : slotBytes c p ∨ iterBytes c p ∨ (true ∧ hintLoopBytes c p)) :
    ¬ InRange (c.slot 752) 32 p := fun h' ↦ by
  obtain ⟨r, hr, h1, h2⟩ := local_range hnw hp
  have b := slot_range hnw (o := 752) (n := 32) (by decide) (by decide) h'
  have hoff : ∀ r ∈ localRanges true, r.1 + r.2 ≤ 760 ∨ 792 ≤ r.1 := by decide
  have := hoff r hr
  omega

/-- **Back from `bounded_dlog`** (1656), from the entry `m` at `s`: the loop at `s1` (the call's
runtime and `TABLE`), a `Step` from `m`, the locals kept, the model's `Mem` and run, the result of
`bounded_dlog(x, nbits)` at slot `752`, R14 the hint `h`. -/
def AtDlog (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (h : BitVec 64) (x : K)
    (nbits : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1656) ∧ ∃ s1 : LS, On c s1 L st.data ∧ Step c s s1 [] m st.data ∧
    KeepsLocals c true m st.data ∧ s1.mem = s.mem ∧ s1.r = s.r ∧ Same s s1 ∧
    DlogOut st.data.dmem (c.slot 752) (ProverAsm.Model.Hints.boundedDlog x nbits) ∧
    reg st.data .r14 = h

/-- **`in_k` and `bounded_dlog`**: from `GotWord` at 1645 of the value's word `v`, `HintPost` with
`NotInK`, or `v` in `K` (`x`) and `AtDlog`. -/
theorem dlog_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos)
    {Sd : Nat} (hSd : Sd + dlogFrame = c.S) (hD : DlogSpec c.rt Sd) {value : Nat}
    {bits : LeanVM.Prover.Exec.BitsDest} {nbits : Nat}
    (H : HintPre c s L i n hp sp (.bitDecomposeExp value bits nbits) sid m)
    (hlt : s.r.fp + value < maxCells) {st : MachineState}
    (hG : GotWord c k 1645 m (s.mem.word (s.r.fp + value)) st) :
    Eventually (step1 Host.exe) (fun st' ↦
      HintPost c k s L (.bitDecomposeExp value bits nbits) sid m st' ∨
        ∃ x, inK (s.mem.word (s.r.fp + value)) = .ok x ∧
          AtDlog c k s L m (hintAt hp i) x nbits st') st := by
  set v := s.mem.word (s.r.fp + value) with hv
  obtain ⟨hpc, hd, hrsp0, hdf0, hrbp0, hr140, hwE, hok⟩ := hG
  have hon : On c s L st.data := H.on.congr hd hrsp0 hdf0
  have hnw := hon.frame_noWrap
  have hF : bitDecomposeFields m.dmem (hintAt hp i) value bits nbits := H.hint.1
  have hnLt : nbits < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have hprog : ∀ {s' : LS} {d : MachineData}, On c s' L d →
      WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat :=
    fun h ↦ h.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set a := reg st.data .rax with ha
  set env := c.env st.data [(a, 24), (hintAt hp i, 40)] [5, 6] (Host.addrOf (k + 1656)).toBitVec
    with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5 : env.regions[5]? = some (a, 24) := rfl
  have hb6 : env.regions[6]? = some (hintAt hp i, 40) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [hd]; exact hok
      · rw [hd]; exact H.hint_ok)
    (fun j hj ↦ by simp at hj; interval_cases j <;> simp)
  have hm : Match env sWord st.data := by
    refine hon.handler_match (regs := [(.rax, .ptr 5 0), (.r14, .ptr 6 0), (.rbp, .ptr 2 0)])
      (ws := []) (al := []) (labs := []) (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
    · exact hr140.trans (H.r14.trans ((eval_ptr hb6 0).trans (BitVec.add_zero _)).symm)
    · exact hrbp0.trans (H.rbp.trans ((eval_ptr (c.env_base_fixed st.data _ [5, 6] _ (j := 2) rfl)
        0).trans (BitVec.add_zero _)).symm)
  -- The word's lanes and the hint's `nbits`.
  have hl : ∀ {o w : Nat}, WordAt m.dmem (a + BitVec.ofNat 64 o) 8 w →
      env.load 5 o 8 = BitVec.ofNat 64 w := fun hw ↦
    load_of_wordAt (Env.base_eq hb5) (by show WordAt st.data.dmem _ _ _; rw [hd]; exact hw)
  have h0 : env.load 5 0 8 = BitVec.ofNat 64 v.c0.lane.toNat :=
    hl (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hwE.1)
  have h8 : env.load 5 8 8 = BitVec.ofNat 64 v.c1.lane.toNat := hl hwE.2.1
  have h16 : env.load 5 16 8 = BitVec.ofNat 64 v.c2.lane.toNat := hl hwE.2.2
  have hnb : env.load 6 8 4 = BitVec.ofNat 64 nbits :=
    load_of_wordAt (Env.base_eq hb6) (by show WordAt st.data.dmem _ _ _; rw [hd]; exact hF.2.1)
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (slot_eq c o)
  have hkc := notKC_eval h8 h16
  obtain ⟨hmem0, hrsp0', hrdi1, hrsi1, hrdx1, hrsp1, hr141, hww1, hff1⟩ := w1645_leaf
  refine walk_then hpl w1645 hwf ⟨trivial, rfl, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `NotInK`.
    have h' : (SBool.cmp .eq .W64 (.bin .or .W64 (.load 5 16 8) (.load 5 8 8)) (.lit 0)).not.eval
      env = true := hc1
    rw [hkc] at h'
    have hnk : ¬ (v.c1 = 0 ∧ v.c2 = 0) := fun hh ↦ by
      rw [decide_eq_true hh] at h'; exact absurd h' (by decide)
    obtain ⟨hd1, hr1, -, hon1⟩ := hon.leaf_quiet hwf hm1 hmem0 hrsp0'
    have hd1m : st1.data.dmem = m.dmem := hd1.trans hd
    have hrun : runHint s.mem s.r (.bitDecomposeExp value bits nbits) sid = .error (.notInK v) := by
      have hi : inK v = .error (.notInK v) := by simp only [inK, hnk, ↓reduceIte]; rfl
      rw [E2.runHint_bitDecomposeExp]
      simp only [hlt, ↓reduceIte, ← hv, hi]
    refine (BitsBase.fault_exit_at (tv := .lit 2) (ft := 2) hpl hE hbaby w7138
      (by have h := notInK_leaf; unfold FaultCall at h; exact h) hon1 hpc1 (fun _ ↦ rfl)
      (by decide) (by decide) (hprog hon1) (.inr rfl) w7151
      (by have h := notInKRet_leaf; unfold FaultRet at h; exact h)).mono fun st' hf ↦
        .inl (hintPost_of_fault H.on hon1 ?_ (fun p _ ↦ by rw [hd1m]) rfl rfl hrun hf)
    exact Step.of_fixed H.on (fun p hp ↦ by rw [hd1m]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd1m]) (fun _ hp ↦ hp.elim)
  · -- `bounded_dlog(752(%rsp), c0, nbits)`.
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
    refine call_leafS (env := env) hpc1 (hD s.σ s.tb) P (fun st2 hpc2 hrsp2 hpost ↦ ?_)
      fun st' h ↦ .done _ (.inl (.inr h))
    have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
    have hout : ∀ p, InRange (c.slot 752) 32 p → ¬ HeldReads c s p ∧ ¬ slotBytes c p :=
      fun p hp ↦ (hon.range_free (lo := 760) (hi := 792) (by decide) (by
        have b := slot_range hnw (o := 752) (n := 32) (by decide) (by decide) hp
        omega)).2
    obtain ⟨-, -, -, ⟨hsv, -⟩, -⟩ := id hpost
    obtain ⟨σ', tb', hon2, hstep2, hdo, hkeep⟩ :=
      hon.of_dlog hrsp hdf1 hk1 hs1 hW1 hrdi (by decide) hout hSd hpost hrsp2' hbaby
    have hrsi : reg st1.data .rsi = BitVec.ofNat 64 v.c0.lane.toNat :=
      (hm1.regs .rsi _ hrsi1).trans h0
    have hrdx : reg st1.data .rdx = BitVec.ofNat 64 nbits := (hm1.regs .rdx _ hrdx1).trans hnb
    have hw32 : ((BitVec.ofNat 64 nbits).setWidth 32).toNat = nbits := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hrsi, hrdx, hw32, k_ofBitVec] at hdo
    refine .done _ (.inr ⟨v.c0, hinK, hpc2, { s with σ := σ', tb := tb' }, hon2,
      hstep2.congr hd.symm hrsp0.symm, fun p hp ↦ ?_, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hdo, ?_⟩)
    · exact (hkeep p (local_inFrame hnw hp) (local_off752 hnw hp)).trans
        ((kl1 p hp).trans (by rw [hd]))
    · exact (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ hr141).trans
        ((eval_ptr hb6 0).trans (BitVec.add_zero _)))

#guard_axioms dlog_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp
