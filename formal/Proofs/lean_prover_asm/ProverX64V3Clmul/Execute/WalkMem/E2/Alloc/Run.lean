module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Tail
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Alloc*` hints (x86-64): the allocation, from its checks

From the pointer cell's check (`.LBB484_405`, 2450, `AllocAt`) to the hint loop:

- `run_step` (2469): `e = next_free + size` past `MAX_CELLS`, `OutOfMemory`; else `g_grow(e)`
  (`GPow::extend`, 3023, where `e`'s stride is not covered); `next_free`'s stride is then covered
  (3034 is not reached);
- `prod_step` (2487): `g^next_free`, then `GPow::note`'s probe (`E1.note_step`, `noteA`) and
  `ens_step`;
- `alloc_step`: `entry_step`, then `run_step`; the model's `allocate`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Alloc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint Fault runHint maxCells Mem allocate)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- `jb`'s condition on two small values. -/
theorem ult_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .ult .W64 a b).eval env = decide (x < y) := by
  show CmpOp.apply .ult .W64 (a.eval env) (b.eval env) = _
  rw [ha, hb]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
    E1.toNat_ofNat_lt hx, E1.toNat_ofNat_lt hy]

end

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L i n : Nat} {hp sp : BitVec 64} {h : RHint}
  {sid : Nat} {m0 : MachineData}

/-! ## `g^next_free` and its note -/

/-- **`g^next_free` and `GPow::note`** (2487), `next_free`'s stride covered: RBX `next_free`, R12
`next_free / 64`, RBP the `Mem`; then `ens_step` with the `Mem` noted. -/
theorem prod_step (hpl : Placed ExecuteMem.code k) (hN : MemNoteSpec c.rt c.S)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (H : HintPre c s0 L i n hp sp h sid m0) {s : LS} {m1 : MachineData} {st : MachineState}
    (P : PutSt c true s0 L m0 [] m1 s st.data) (hpc : st.pc = Host.addrOf (k + 2487))
    {e cell : Nat} (hcov : s.mem.g.covers s0.r.nextFree = true) (hle : s0.r.nextFree ≤ e)
    (he : e ≤ maxCells) (hcell : cell < maxCells)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 s0.r.nextFree)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (s0.r.nextFree / 64))
    (hbp : reg st.data .rbp = c.ma)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 e) (h14 : reg st.data .r14 = BitVec.ofNat 64 cell)
    (hrun : runHint s0.mem s0.r h sid =
      tailRes (ensMem (s.mem.gNote s0.r.nextFree) s0.r.nextFree e) s0.r cell s0.r.nextFree e) :
    Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st := by
  set nf := s0.r.nextFree with hnf
  have hmc : maxCells = 2 ^ 28 := rfl
  have hc' : nf / 64 < s.mem.g.strides.size := of_decide_eq_true hcov
  have hon := P.on
  have hco := hon.held.co
  have hit := P.iter H
  set ret := (Host.addrOf (k + 8290)).toBitVec with hret
  set env := c.env st.data (E1.powEx s.hm.gh nf ++ []) (E1.powRo ([] : List Region).length) ret
    with henv
  have hiS : nfLo.eval env = BitVec.ofNat 64 (nf % 64) :=
    E4.Deref.Modes.kLo_eval (show (Sym.reg .rbx).eval env = _ from hbx)
  obtain ⟨hwf, hm⟩ := hon.powG_env hit hc' hbp h12 (ex := []) (rsX := []) (bdX := []) ret hiS
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  have hy := hon.powG_at hc' hiS
  have hn : env.load 2 88 8 = BitVec.ofNat 64 (2 ^ (E4.Deref.idxOf s.hm.gh s.mem.g).e) := by
    rw [hon.l88, ← hco.pow]; rfl
  have he' := hco.e_lt
  have hnle := hco.n_le
  have hhl := hco.home_lt (s.mem.g.pow nf).lane.toBitVec
  obtain ⟨hq, hbp1, hrax, hrdi, hr15, hrcx, hrsi, hrdx, hrbx⟩ := prodA_leaf
  refine walk_then hpl wProdA hwf ⟨rfl, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ (E4.Deref.Modes.home_dead hc he' hn (by rw [hon.l112, ← hco.pow]; rfl)).elim, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨H1, hreg1⟩ := P.quiet hwf hm1 hq (fun _ hx ↦ absurd hx List.not_mem_nil)
  have hT : E1.TagAt noteA c s.hm.gh s.mem.g nf st1.data := by
    refine ⟨(hm1.regs _ _ hrax).trans hy, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show reg st1.data .rcx = _ from hm1.regs _ _ hrcx, E4.Deref.Modes.maskS_eval hn, ← hco.pow]
    · show reg st1.data .rdx = _
      exact (hm1.regs _ _ hrdx).trans hon.l88
    · show reg st1.data .r15 = _
      rw [show reg st1.data .r15 = _ from hm1.regs _ _ hr15]
      apply BitVec.eq_of_toNat_eq
      rw [E4.Deref.Modes.homeS_eval he' hn, hy, ← hco.home_eq, E1.toNat_ofNat_lt (by omega)]
    · show reg st1.data .rdi = _
      rw [show reg st1.data .rdi = _ from hm1.regs _ _ hrdi, E4.Deref.Modes.tagShS_eval he' hn, hy]
    · show reg st1.data .rsi = _
      exact (hm1.regs _ _ hrsi).trans hon.l104
    · show reg st1.data .rbp = _
      exact (hm1.regs _ _ hbp1).trans (E4.Deref.Modes.ptr2_eval _ _ _ _)
  refine E1.note_step hpl noteA_walks H1 (fun _ hx ↦ absurd hx List.not_mem_nil) hpc1 hT hcov
    (by show nf < 2 ^ 30; omega) (fun {m'} {_ _ _} Hm _ ↦ ?_) hN (fun st hs ↦ .done _ (.inr hs))
    fun st' hpc' s' H' hx hks ↦ ?_
  · show ((c.env m' _ _ _).load 0 964 4).setWidth 32 = _
    have hw : WordAt m'.dmem (c.slot 956) 4 nf := by
      have := Hm.on.held.nextFree; rwa [Hm.same.1] at this
    have h32 : nf < 2 ^ 32 := by omega
    rw [E3.slot_load (o := 956) hw]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · have hk : ∀ r ∈ [Reg64.r12, .r13, .r14], reg st'.data r = reg st.data r := fun r hr ↦
      (hks r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        simp only [noteA, kpA, List.mem_cons, List.not_mem_nil, or_false]
        rcases hr with rfl | rfl | rfl <;> simp)).trans (hreg1 r hr)
    refine ens_step hpl hG hC hSp H H' hpc' (by rw [hx]; exact covers_gNote _ _) hle
      (by omega) hcell ?_ ((hk .r12 (by simp)).trans h12) ((hk .r13 (by simp)).trans h13)
      ((hk .r14 (by simp)).trans h14) (by rw [hrun, hx])
    exact (hks .rbx (by simp [noteA, kpA])).trans ((hm1.regs _ _ hrbx).trans hiS)

#guard_axioms prod_step

/-! ## The run's checks -/

/-- **The run's checks** (2469), the pointer cell `cell` below `MAX_CELLS`: `e = next_free +
size` past `MAX_CELLS`, `OutOfMemory` (7050); else `g_grow(e)` and on at 2484 (the stride's bounds
check), then `prod_step`. `hrun` gives the model past the checks, `hoom` past `MAX_CELLS`. -/
theorem run_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hX : MemExtendSpec c.rt c.S) (hN : MemNoteSpec c.rt c.S) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (H : HintPre c s0 L i n hp sp h sid m0) {s : LS} {m1 : MachineData} {st : MachineState}
    (P : PutSt c true s0 L m0 [] m1 s st.data) (hpc : st.pc = Host.addrOf (k + 2469))
    {size cell : Nat} (hsz : size < 2 ^ 32) (hcell : cell < maxCells)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 size) (hbp : reg st.data .rbp = c.ma)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 cell)
    (hrun : s0.r.nextFree + size ≤ maxCells → runHint s0.mem s0.r h sid =
      tailRes (ensMem ((s.mem.gGrow (s0.r.nextFree + size)).gNote s0.r.nextFree) s0.r.nextFree
        (s0.r.nextFree + size)) s0.r cell s0.r.nextFree (s0.r.nextFree + size))
    (hoom : ¬ s0.r.nextFree + size ≤ maxCells →
      runHint s0.mem s0.r h sid = .error .outOfMemory) :
    Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st := by
  set nf := s0.r.nextFree with hnf
  have hmc : maxCells = 2 ^ 28 := rfl
  have hon := P.on
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env FieldLimbs.sLimb st.data := FieldLimbs.limb_match hon hbp
  have hnfW : WordAt st.data.dmem (c.slot 956) 4 nf := by
    have := hon.held.nextFree; rwa [P.same.1] at this
  have hnf32 : nf < 2 ^ 32 := by have := E1.wordAt_lt hnfW; simpa using this
  have hnfL : nfS.eval env = BitVec.ofNat 64 nf := E3.slot_load (o := 956) hnfW
  have hend : endS.eval env = BitVec.ofNat 64 (nf + size) :=
    add_eval hnfL (trunc_eval (show (Sym.reg .r13).eval env = _ from h13) hsz)
  have hcnt : env.load 2 64 8 = BitVec.ofNat 64 s.mem.g.strides.size := hon.l64
  have hn64 : s.mem.g.strides.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hon.held.gp.1.2.2.2 s.hm.gh.cap.isLt
  have cOom := geC_eval (env := env) hend (show (Sym.lit 268435457).eval env = _ from rfl)
    (by omega) (by decide)
  have cEnd : nf + size ≤ maxCells →
      (geC .W64 (.bin .shr .W64 endS (.lit 6)) (.load 2 64 8)).eval env =
        !decide ((nf + size) / 64 < s.mem.g.strides.size) := fun hlt ↦
    geC_eval (shr6_eval (Or.inr rfl) hend (by omega)) hcnt (by omega) hn64
  have cNf : (geC .W64 nfHiS (.load 2 64 8)).eval env =
      !decide (nf / 64 < s.mem.g.strides.size) :=
    geC_eval (shr6_eval (Or.inl rfl) hnfL hnf32) hcnt (by omega) hn64
  have hlt_of : (geC .W64 endS (.lit 268435457)).eval env = false → nf + size ≤ maxCells :=
    fun h' ↦ by rw [cOom] at h'; simp at h'; omega
  -- **At 2484**, `next_free`'s stride covered, the `Mem` `g_grow(e)`'s.
  have at2484 : ∀ (st3 : MachineState) (s3 : LS) {m' : MachineData},
      st3.pc = Host.addrOf (k + 2484) → PutSt c true s0 L m0 [] m' s3 st3.data →
      s3.mem = s.mem.gGrow (nf + size) → nf + size ≤ maxCells →
      reg st3.data .rbx = BitVec.ofNat 64 nf → reg st3.data .r12 = BitVec.ofNat 64 (nf / 64) →
      reg st3.data .rbp = c.ma → reg st3.data .r13 = BitVec.ofNat 64 (nf + size) →
      reg st3.data .r14 = BitVec.ofNat 64 cell → reg st3.data .rsi = BitVec.ofNat 64 s3.mem.g.strides.size →
      Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st3 := by
    intro st3 s3 _ hpc3 P3 hx hlt hbx3 h123 hbp3 h133 h143 h63
    obtain ⟨hwf3, hm3⟩ := P3.on.none_match (Host.addrOf (k + 8290)).toBitVec
    refine walk_then hpl t2484 hwf3 ⟨rfl, trivial, trivial⟩ hpc3 hm3
      ⟨fun st4 ⟨_, ⟨hc, _⟩, _⟩ ↦ (E1.not_ult_dead hc (i := .reg .r12) (b := .reg .rsi) h123 h63
        (by rw [hx]; exact of_decide_eq_true (covers_of_le (covers_gGrow _ _) (by omega)))
        (Nat.lt_of_le_of_lt P3.on.held.gp.1.2.2.2 s3.hm.gh.cap.isLt)).elim, fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
    obtain ⟨P4, hk4⟩ := P3.quiet hwf3 hm4 t2484_leaf (fun _ hx ↦ absurd hx List.not_mem_nil)
    refine prod_step hpl hN hG hC hSp H P4 hpc4 (e := nf + size) ?_ (by omega) hlt hcell
      ((hk4 .rbx (by simp [kpA])).trans hbx3) ((hk4 .r12 (by simp [kpA])).trans h123)
      ((hk4 .rbp (by simp)).trans hbp3) ((hk4 .r13 (by simp [kpA])).trans h133)
      ((hk4 .r14 (by simp [kpA])).trans h143) (by rw [hrun hlt, hx])
    rw [hx]
    exact covers_of_le (covers_gGrow _ _) (by omega)
  obtain ⟨h0mem, h0rsp, h1mem, h1rsp, h1r13, h1rbx, h1r14, h2mem, h2rsp, h2r13, h2rbx, h2r12,
    h2rsi, h2r14⟩ := t2469_leaves
  obtain ⟨h1rbp, h2rbp⟩ := t2469_rbp
  refine walk_then hpl t2469_eq hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcE, hcO, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hcN, hcE, hcO, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcN, hcE, hcO, _⟩, hpc1⟩ ↦ ?_,
      trivial⟩
  · -- `e` past `MAX_CELLS`: `OutOfMemory`.
    have hge : ¬ nf + size ≤ maxCells := by
      have h' : (geC .W64 endS (.lit 268435457)).eval env = true := hc1
      rw [cOom] at h'; simp at h'; omega
    obtain ⟨P1, -⟩ := P.quiet hwf hm1 (rs' := [])
      (by simp [E2.quietLeaf, E2.keepsRegs, h0mem, h0rsp]) (fun _ h ↦ absurd h List.not_mem_nil)
    have hprog : WordAt st1.data.dmem (c.slot 40) 8 c.ph.program.toNat :=
      P1.on.slots.1 (40, 8, c.ph.program.toNat)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact (fault_exitG hpl hE babyBlocksPos (oo := 144) (of := 464) (by decide) (by decide)
      (by decide) (by decide) tRun_eq
      ⟨tRun_leaf.1, tRun_leaf.2.1, tRun_leaf.2.2.1, tRun_leaf.2.2.2.1, tRun_leaf.2.2.2.2.1,
        tRun_leaf.2.2.2.2.2.1, tRun_leaf.2.2.2.2.2.2.1⟩ P1.on hpc1 (prog_load (op := 40) hprog)
      (fun _ ↦ rfl) (by decide) (by decide) (bd := []) (fun _ _ h ↦ absurd h List.not_mem_nil) tRunR
      (exitLeafOk_exit ⟨tRunR_leaf.1, tRunR_leaf.2.1, rfl, tRunR_leaf.2.2⟩)
      fun _ hm ↦ P1.on.pcIs_dx hm tRun_leaf.2.2.2.2.2.2.2).mono
      fun st2 h2 ↦ P1.faultPost (hoom hge) h2
  · -- `e`'s stride not covered: `GPow::extend(e)`.
    have hlt := hlt_of hcO
    have hnc : s.mem.g.strides.size ≤ (nf + size) / 64 := by
      have h' : (geC .W64 (.bin .shr .W64 endS (.lit 6)) (.load 2 64 8)).eval env = true := hcE
      rw [cEnd hlt] at h'; simpa using h'
    obtain ⟨P1, hk1⟩ := P.quiet hwf hm1 (rs' := [.r14])
      (by simp [E2.quietLeaf, E2.keepsRegs, h1mem, h1rsp, h1r14])
      (fun _ h ↦ absurd h List.not_mem_nil)
    have h131 : reg st1.data .r13 = BitVec.ofNat 64 (nf + size) := (hm1.regs _ _ h1r13).trans hend
    have hbx1 : reg st1.data .rbx = BitVec.ofNat 64 nf := (hm1.regs _ _ h1rbx).trans hnfL
    have h141 : reg st1.data .r14 = BitVec.ofNat 64 cell := (hk1 .r14 (by simp)).trans h14
    obtain ⟨hcw, hrdi, hrsi⟩ := extA_leaf
    refine P1.extend hpl (kr := [.rbx, .r13, .r14]) (by decide)
      (fun _ h ↦ absurd h List.not_mem_nil) hcw hpc1 hX hrdi hrsi (K := nf + size)
      (Nat.lt_of_le_of_lt hlt (Nat.pow_lt_pow_right (by decide) (by decide)))
      h131 hnc (fun st hs ↦ .done _ (.inr hs)) fun st2 hpc2 s2 P2 hx hk2 _ ↦ ?_
    obtain ⟨hwf2, hm2⟩ := P2.on.none_match 0
    obtain ⟨hq3, h3r12, h3rbp, h3rsi⟩ := t3028_leaf
    have hbx2 : reg st2.data .rbx = BitVec.ofNat 64 nf := (hk2 .rbx (by simp)).trans hbx1
    have hcvn : s2.mem.g.covers nf = true := by
      rw [hx]; exact covers_of_le (covers_gGrow _ _) (by omega)
    have h12v : (Sym.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 6)).eval
        (c.env st2.data [] [] 0) = BitVec.ofNat 64 (nf / 64) :=
      shr6_eval (Or.inl rfl) (trunc_eval (show (Sym.reg .rbx).eval _ = _ from hbx2) hnf32) hnf32
    have hn2 : s2.mem.g.strides.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt P2.on.held.gp.1.2.2.2 s2.hm.gh.cap.isLt
    refine walk_then hpl t3028 hwf2 ⟨trivial, trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, trivial⟩
    · obtain ⟨P3, hk3⟩ := P2.quiet hwf2 hm3 hq3 (fun _ h ↦ absurd h List.not_mem_nil)
      exact at2484 st3 s2 hpc3 P3 hx hlt ((hk3 .rbx (by simp)).trans hbx2)
        ((hm3.regs _ _ h3r12).trans h12v)
        ((hm3.regs _ _ h3rbp).trans FieldLimbs.ptr2_eval)
        ((hk3 .r13 (by simp)).trans ((hk2 .r13 (by simp)).trans h131))
        ((hk3 .r14 (by simp)).trans ((hk2 .r14 (by simp)).trans h141)) ((hm3.regs _ _ h3rsi).trans P2.on.l64)
    · exfalso
      have h' : (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 6))
          (.load 2 64 8)).eval (c.env st2.data [] [] 0) = false := hc3
      rw [ult_eval h12v (show (Sym.load 2 64 8).eval (c.env st2.data [] [] 0) = _ from P2.on.l64)
        (by omega) hn2] at h'
      have : nf / 64 < s2.mem.g.strides.size := of_decide_eq_true hcvn
      simp at h'
      omega
  · -- `next_free`'s stride not covered, `e`'s covered: not reached.
    exfalso
    have hlt := hlt_of hcO
    have h1 : (geC .W64 nfHiS (.load 2 64 8)).eval env = true := hcN
    have h2 : (geC .W64 (.bin .shr .W64 endS (.lit 6)) (.load 2 64 8)).eval env = false := hcE
    rw [cNf] at h1
    rw [cEnd hlt] at h2
    simp at h1 h2
    have := Nat.div_le_div_right (c := 64) (show nf ≤ nf + size by omega)
    omega
  · -- Both covered: on at 2484.
    have hlt := hlt_of hcO
    have hcov : s.mem.g.covers (nf + size) = true := by
      have h2 : (geC .W64 (.bin .shr .W64 endS (.lit 6)) (.load 2 64 8)).eval env = false := hcE
      rw [cEnd hlt] at h2
      simp at h2
      exact decide_eq_true h2
    obtain ⟨P1, hk1⟩ := P.quiet hwf hm1 (rs' := [.r14])
      (by simp [E2.quietLeaf, E2.keepsRegs, h2mem, h2rsp, h2r14])
      (fun _ h ↦ absurd h List.not_mem_nil)
    exact at2484 st1 s hpc1 P1 (gGrow_of_covers hcov).symm hlt
      ((hm1.regs _ _ h2rbx).trans hnfL)
      ((hm1.regs _ _ h2r12).trans (shr6_eval (Or.inl rfl) hnfL hnf32))
      ((hm1.regs _ _ h2rbp).trans FieldLimbs.ptr2_eval) ((hm1.regs _ _ h2r13).trans hend)
      ((hk1 .r14 (by simp)).trans h14) ((hm1.regs _ _ h2rsi).trans hcnt)

#guard_axioms run_step

/-! ## The allocation -/

/-- **The allocation** (2450), from `AllocAt` with the model's `allocate s.mem s.r ptr size`. -/
theorem alloc_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hX : MemExtendSpec c.rt c.S) (hN : MemNoteSpec c.rt c.S) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (H : HintPre c s0 L i n hp sp h sid m0) {ptr size : Nat} {s : LS} {st : MachineState}
    (A : AllocAt c s0 L m0 ptr size s st.data)
    (hrun : runHint s0.mem s0.r h sid = allocate s.mem s.r ptr size)
    (hpc : st.pc = Host.addrOf (k + 2450)) :
    Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st := by
  have hr : s.r = s0.r := A.put.same.1
  refine entry_step hpl hE H A hrun hpc fun st' hpc' P' h13 hbp h14 hlt ↦ ?_
  refine run_step hpl hE hX hN hG hC hSp H P' hpc' A.sizeLt hlt h13 hbp h14 (fun hs ↦ ?_)
    fun hs ↦ ?_
  · rw [hrun, allocate_tail _ _ _ _ hlt (by rw [hr]; exact hs), hr]
  · rw [hrun, allocate_oom _ _ _ _ hlt (by rw [hr]; exact hs)]

#guard_axioms alloc_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Alloc
