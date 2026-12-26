module

public import ProverX64V3Clmul.Runtime.StepsKit.KitM
public import ProverX64V3Clmul.Runtime.HandEnv
public import ProverX64V3Clmul.Ntt.HandOver.OwnH
public import ProverAsm.Contract.Commit.Layout

/-!
# The hand-over closure's claims on the pool's machine, for any sink that realizes its claims' steps

`tramp`: from the sink's `SinkCodeStepsAt` at the dispatch's start and the facts at `drain`'s entry (`HoFacts`), the kit's
hypotheses `TrampM` for the hand-over closure (`TwiddlesAdditiveNttF64Closure0`), with its own code (`OwnH`) and the envelope
(`HandEnv.HEnv`). `codeSteps` is the pool's `CodeSteps` then, and `HoPost` the end of the machine's run, on its placed memory.
-/

namespace ProverX64V3Clmul.Ntt.HandOver.TrampH

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Contract.Commit.SinkRealized ProverX64V3Clmul.Runtime.HandEnv ProverAsm.Runtime.EnvV2
open ProverX64V3Clmul.Runtime.StepsKit (Pt Valid)
open ProverX64V3Clmul.Runtime.StepsKitM ProverX64V3Clmul.Ntt.HandOver.OwnH

@[expose] public section

/-! ## The model's steps of a segment -/

section
variable {Loc : Type} {J Place : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- **A run of a claim's steps** writes only `J` and its result's heap, keeps the heap's bytes, and puts new ones only
in `Place` and only while the heap is empty, as each step does. -/
theorem placed_run {c : Claim} : ∀ (fs : List (DataMem × Loc → DataMem × Loc)),
    (∀ f ∈ fs, ∀ s : DataMem × Loc, SameOutside s.1 (f s).1 (fun p ↦ J p ∨ HeapAt H (f s).1 p) ∧
      (∀ p, HeapAt H s.1 p → HeapAt H (f s).1 p) ∧
        ∀ p, HeapAt H (f s).1 p → HeapAt H s.1 p ∨ (Place p ∧ ∀ p', ¬ HeapAt H s.1 p')) →
    ∀ s : DataMem × (Claim → Loc),
      SameOutside s.1 (runSteps (fs.map (liftStep c)) s).1
          (fun p ↦ J p ∨ HeapAt H (runSteps (fs.map (liftStep c)) s).1 p) ∧
        (∀ p, HeapAt H s.1 p → HeapAt H (runSteps (fs.map (liftStep c)) s).1 p) ∧
        ∀ p, HeapAt H (runSteps (fs.map (liftStep c)) s).1 p → HeapAt H s.1 p ∨ (Place p ∧ ∀ p', ¬ HeapAt H s.1 p')
  | [], _, _ => ⟨fun _ _ ↦ rfl, fun _ h ↦ h, fun _ h ↦ .inl h⟩
  | f :: fs, hf, s => by
    obtain ⟨h1, h2, h3⟩ := hf f List.mem_cons_self (s.1, s.2 c)
    obtain ⟨k1, k2, k3⟩ := placed_run (c := c) fs (fun g hg ↦ hf g (List.mem_cons_of_mem _ hg)) (liftStep c f s)
    simp only [List.map_cons, runSteps]
    refine ⟨fun p hp ↦ (k1 p hp).trans (h1 p fun h ↦ hp (h.imp_right (k2 p))), fun p hp ↦ k2 p (h2 p hp),
      fun p hp ↦ (k3 p hp).elim (h3 p) fun ⟨h, hn⟩ ↦ .inr ⟨h, fun p' hp' ↦ hn p' (h2 p' hp')⟩⟩

end

/-- **Block `i`'s rows in memory `d`**, the window mapped in `d`. -/
theorem ksAt_rows {y : HoArgs} (hdv : 2 ^ y.lr ∣ y.held)
    (hnw : y.w.toNat + 8 * (y.held * y.numNtts) ≤ 2 ^ 64) {d : DataMem}
    (hmap : Mapped d y.w (8 * (y.held * y.numNtts))) {i : Nat} (hi : i < y.held / 2 ^ y.lr) :
    KsAt d (y.w + BitVec.ofNat 64 (8 * (i * (y.numNtts * 2 ^ y.lr)))) (y.rows d i) := by
  have hlt := HoArgs.rowIdx_lt hdv hi (y := 2 ^ y.lr * y.numNtts - 1)
  have hlen : (y.rows d i).length = 2 ^ y.lr * y.numNtts := by simp [HoArgs.rows, handRows]
  by_cases hz : 2 ^ y.lr * y.numNtts = 0
  · refine ⟨by unfold NoWrap; rw [hlen, hz]; simp; omega, fun b hb ↦ ?_⟩
    have : y.rows d i = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hz])
    rw [this] at hb
    simp at hb
  have hlt := hlt (by omega)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · unfold NoWrap
    rw [hlen, BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mul_comm (2 ^ y.lr) y.numNtts] at hlt ⊢
    omega
  · have hb' : b < 8 * (2 ^ y.lr * y.numNtts) := by
      rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hlen] at hb; exact hb
    obtain ⟨v, u, hu, rfl⟩ : ∃ v u, u < 8 ∧ b = 8 * v + u :=
      ⟨b / 8, b % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod b 8).symm⟩
    have hv : v < 2 ^ y.lr * y.numNtts := by omega
    rw [← List.getElem?_eq_getElem hb, getElem?_flatMap_toBytes _ v u (by rw [hlen]; exact hv) hu]
    have hidx := HoArgs.rowIdx_lt hdv hi hv
    rw [Sym.addr_add, show 8 * (i * (y.numNtts * 2 ^ y.lr)) + (8 * v + u) =
      8 * (i * (y.numNtts * 2 ^ y.lr) + v) + u by omega, ← Sym.addr_add]
    have hg : (y.rows d i).getD v 0 =
        winBuf d y.w y.numNtts y.firstRow (y.firstRow + i * 2 ^ y.lr + v / y.numNtts) (v % y.numNtts) := by
      simp [HoArgs.rows, handRows, List.getD_eq_getElem?_getD, hv]
    rw [hg, winBuf]
    simp only [winAddr]
    rw [HoArgs.rowIdx]
    refine byte_of_wordOf (fun t ht ↦ ?_) hu
    rw [Sym.addr_add]
    exact hmap _ (by omega)

/-! ## The hypotheses -/

/-- Block `i` ready in the model's memory. -/
abbrev BReady (y : HoArgs) (blk : Nat → List K) (i : Nat) (d : DataMem) : Prop :=
  BlockReady y.j y.lr (y.firstRow + i * 2 ^ y.lr) (blk (y.firstRow + i * 2 ^ y.lr)) d

/-- A claim's blocks ready. -/
def CReady (y : HoArgs) (blk : Nat → List K) (c : Claim) (d : DataMem) : Prop :=
  ∀ i, c.start ≤ i → i < c.stop → BReady y blk i d

/-- **The model's run invariant.** -/
structure HoQ (n : Nat) (y : HoArgs) (blk : Nat → List K) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc))
    (Q : DataMem × (Claim → Loc) → Prop) : Prop where
  inv : ∀ s, Q s → y.j.Inv s.1
  step : ∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s, Q s → Q (liftStep c f s)
  other : ∀ c c', c.stop ≤ n → c'.stop ≤ n → RangesApart c c' → ∀ f ∈ steps c', ∀ s, Q s →
    CReady y blk c s.1 → CReady y blk c (liftStep c' f s).1
  later : ∀ c i i', c.stop ≤ n → c.start ≤ i → i < i' → i' < c.stop → ∀ f ∈ bsteps c i, ∀ s, Q s →
    BReady y blk i' s.1 → BReady y blk i' (liftStep c f s).1

section
variable [Host]

/-- **The facts at `drain`'s entry**: the job's own (`JobOk`), the envelope's (`HEntry`), the words that the job's regions hold,
the blocks' rows in the window (`rows`), the sink's stack below the closure's frame, and where the job's bytes and the GOT
slots are. `Wj` are the bytes of `J` that the sink writes, `L` its atomic words. -/
structure HoFacts (D : Disp) (y : HoArgs) (kH Ss : Nat) (blk : Nat → List K) (Place Wj : BitVec 64 → Prop)
    (L : DataMem → List (BitVec 64 × Nat)) : Prop where
  job : JobOk D y kH
  ent : HEntry D y.J y.H (InRegions y.rs) Place
  comp : y.j.Composes y.J y.H
  ss : Ss + 32 ≤ D.S
  env : y.Env D.mem
  rows : ∀ i < D.job.tasks, y.rows D.mem i = blk (y.firstRow + i * 2 ^ y.lr)
  fresh : ∀ q, LocalJob.S0 D q → y.j.Fresh q
  shared : ∀ q, JobByte y.J y.H D.mem q → ¬ D.Barred q
  /-- Only of the bytes that the sink writes: it may read what the pool's code reads too, as `__errno_location`'s GOT slot. -/
  fixed : ∀ q, Wj q ∨ HeapAt y.H D.mem q → ¬ D.Fixed q
  got : ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → ∀ q, InRange (gotAddr l) 8 q → ¬ D.Barred q
  wj : ∀ q, Wj q → y.J q
  lw : ∀ M q, InWords (L M) q → Wj q ∨ HeapAt y.H M q

variable {Loc : Type}

/-- **The sink's code realizes its claims' steps** for this dispatch. -/
abbrev SinkOk (D : Disp) (y : HoArgs) (Ss : Nat) (blk : Nat → List K) (Place Wj : BitVec 64 → Prop)
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (w : SinkM Loc) : Prop :=
  SinkCodeStepsAt Host.exe D.rt Ss y.s y.j y.J y.H D.T D.job.tasks y.firstRow y.lr blk w.L w.wd Place Wj steps w.bsteps
    l0 y.j.Same D.σ D.mem w.Rep w.Bl w.Rd w.Wr w.segs w.At

/-- The envelope and the run invariant. -/
def RepE (D : Disp) (y : HoArgs) (Q : DataMem × (Claim → Loc) → Prop) (M : DataMem) (θ : Hand)
    (s : DataMem × (Claim → Loc)) : Prop :=
  HEnv D y.J y.H (InRegions y.rs) θ M s ∧ Q s

/-- The claim's blocks from `i` ready. -/
def Mo (y : HoArgs) (blk : Nat → List K) (c : Claim) (i : Nat) (s : DataMem × (Claim → Loc)) : Prop :=
  CReady y blk ⟨i, c.stop, c.worker⟩ s.1

/-- What holds of a claim from its entry on. -/
structure CF (D : Disp) (y : HoArgs) (c : Claim) (m0 : MachineData) : Prop where
  of : ClaimOf D.T D.job.tasks c
  stk : rspOf m0 = D.stk c.worker
  wok : (cc D y c m0).WOk
  al : (rspOf m0).toNat % 16 = 8

theorem CF.loc {D : Disp} {y : HoArgs} {c : Claim} {m0 : MachineData} (h : CF D y c m0) {q : BitVec 64}
    (hq : scratchRet m0 D.S q) : D.Local q := .inl (.inl ⟨_, h.of.2.2, stk_of h.stk hq⟩)

/-- **The closure's own code**, as the kit takes it. -/
def hoO (D : Disp) (y : HoArgs) (kH : Nat) (blk : Nat → List K) (Q : DataMem × (Claim → Loc) → Prop) : OwnM Loc where
  E := RepE D y Q
  Mid c m0 i θ st s := Mid D y kH (RepE D y Q) (Mo y blk) c m0 i θ st s
  Call c m0 i m1 := CF D y c m0 ∧ Call D y kH c m0 i m1
  Kf c m0 i m1 M s := (∀ j, 8 ≤ j → j < 40 → M.get? (rspOf m0 - 32#64 + BitVec.ofNat 64 j) =
    m1.dmem.get? (rspOf m0 - 32#64 + BitVec.ofNat 64 j)) ∧ Mo y blk c (i + 1) s
  Rd _ m0 _ := ORd y m0
  Wr _ m0 _ := OWr m0
  Priv _ _ _ := False

/-- **The end of the machine's run**, from its start memory `D.mem` with the claims' stacks placed. `drainPostAnyOrder_of_end` speaks
of the real memories at the dispatch's entry and end, so between the two there is still the step from the placed memory. -/
def HoPost (D : Disp) (y : HoArgs) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (γ : Ghost)
    (M : DataMem) : Prop :=
  ∃ (K : List (BitVec 64 × Nat)) (s : DataMem × (Claim → Loc)) (cs : List Claim), Tiles D.T D.first D.job.tasks cs ∧
    RanTo D.T steps l0 D.mem cs s ∧ Since D.T (γ0 D) γ K D.mem M ∧ GhostOk D.rt D.T γ M ∧
    (∃ d, y.j.Same d s.1 ∧ SameOutside d M (fun q ↦ D.Stacks q ∨ D.Ctr q ∨ Cells D q ∨
      (RtMem D.σ D.T D.lines D.mem q ∧ ¬ InWords K q))) ∧ (∀ b ∈ K, b ∈ y.H M) ∧
    ∀ b ∈ y.H M, b ∈ γ.rt.live ∧ (∀ w < D.T, b ∉ γ.tok w) ∧
      (b ∈ y.H D.mem ∨ b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w))

variable {D : Disp} {y : HoArgs} {kH Ss : Nat} {blk : Nat → List K} {Place Wj : BitVec 64 → Prop}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {w : SinkM Loc}
  {Q : DataMem × (Claim → Loc) → Prop}

/-! ## The own code's representation -/

section
variable {L : DataMem → List (BitVec 64 × Nat)} (F : HoFacts D y kH Ss blk Place Wj L)
include F

theorem repOk : RepOk D y (RepE D y Q) where
  loc := fun _ _ _ h ↦ h.1.loc
  pool := fun _ _ _ _ h hv ↦ ⟨h.1.view F.ent hv, h.2⟩
  off := fun _ _ _ q h hq ↦ (h.1.plain (hq.elim F.job.entry.loc_src fun hr ↦
    off_src (F.ent.rrt q hr).1 (F.ent.rrt q hr).2)).2
  env := fun _ _ _ h ↦ F.env.of_agree h.1.regs

/-! ## The call -/

omit F in
theorem CF.rsp {c : Claim} {m0 m1 : MachineData} {i : Nat} (hc : Call D y kH c m0 i m1) :
    rspOf m1 = rspOf m0 - 32#64 ∧ i < c.stop ∧
      reg m1 .rdx = y.w + BitVec.ofNat 64 (8 * (i * (y.numNtts * 2 ^ y.lr))) := by
  obtain ⟨mf, d, -, -, hla, hcw⟩ := hc
  exact ⟨hcw.rsp, hla.hi, hcw.rdx⟩

/-- The call's stack is inside the claim's. -/
theorem stack_in {c : Claim} {m0 m1 : MachineData} {i : Nat} (hF : CF D y c m0) (hc : Call D y kH c m0 i m1)
    {q : BitVec 64} (hq : scratchRet m1 Ss q) : scratchRet m0 D.S q ∧ q.toNat < (rspOf m0).toNat - 24 := by
  have hw := hF.wok
  have hF32 : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := hw.F_toNat
  have hS : D.S ≤ (rspOf m0).toNat := hw.S_le
  have hrl : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hw.rsp_lt
  have hss := F.ss
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 32 := by rw [(CF.rsp hc).1, hF32]
  rw [scratchRet_iff' (by rw [hr1]; omega) (by rw [hr1]; omega), hr1] at hq
  exact ⟨hw.scratchRet_iff.mpr (show (rspOf m0).toNat - D.S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 by omega),
    by omega⟩

theorem blk_len {i : Nat} (hi : i < D.job.tasks) :
    (blk (y.firstRow + i * 2 ^ y.lr)).length = 2 ^ y.lr * y.numNtts := by
  rw [← F.rows i hi]
  simp [HoArgs.rows, handRows]

/-- **The call's rows are the window's**, one of the job's regions. -/
theorem rows_in {c : Claim} {m0 m1 : MachineData} {i : Nat} (hF : CF D y c m0) (hc : Call D y kH c m0 i m1)
    {q : BitVec 64} (hq : InRange (reg m1 .rdx) (8 * (blk (y.firstRow + i * 2 ^ y.lr)).length) q) : InRegions y.rs q := by
  obtain ⟨-, hi, hrdx⟩ := CF.rsp hc
  have hcount : i < y.held / 2 ^ y.lr := Nat.lt_of_lt_of_le hi hF.wok.stop_le
  rw [blk_len F (F.job.tasks ▸ hcount), hrdx] at hq
  obtain ⟨e, hj⟩ := inRange_base hq
  have hlt := HoArgs.rowIdx_lt F.job.dvd hcount (y := 2 ^ y.lr * y.numNtts - 1) (by omega)
  refine ⟨winRegion y.w y.numNtts y.held, by simp [HoArgs.rs], ?_⟩
  show InRange y.w (8 * (y.held * y.numNtts)) q
  rw [← e, Sym.addr_add]
  exact inRange_add' (by omega)

omit F in
/-- A byte of one of the runtime's GOT slots is off no byte that is `OffRt`. -/
theorem got_off {q : BitVec 64} (h : GotApart q 1) (hq : ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q) : False := by
  obtain ⟨l, hl, hin⟩ := hq
  obtain ⟨e, hk⟩ := inRange_base hin
  exact GotApart.ne h l hl _ hk e

/-- **The call's precondition at a memory of the run.** -/
theorem callAtM {c : Claim} {m0 m1 : MachineData} {i : Nat} (hF : CF D y c m0) (hc : Call D y kH c m0 i m1) {θ : Hand}
    {M : DataMem} {s : DataMem × (Claim → Loc)} (h : HEnv D y.J y.H (InRegions y.rs) θ M s) :
    CallAtM D.rt Ss y.s y.j y.J (handHeap y.H θ) (y.firstRow + i * 2 ^ y.lr) (blk (y.firstRow + i * 2 ^ y.lr)) m1
      θ.rt M := by
  have hw := hF.wok
  obtain ⟨hrsp, hi, hrdx⟩ := CF.rsp hc
  have hcount : i < y.held / 2 ^ y.lr := Nat.lt_of_lt_of_le hi hw.stop_le
  have hiT : i < D.job.tasks := F.job.tasks ▸ hcount
  have hlen := blk_len F hiT
  have hstk : ∀ q, scratchRet m1 Ss q → D.Local q := fun q hq ↦ hF.loc (stack_in F hF hc hq).1
  have hrin := fun q ↦ rows_in F hF hc (q := q)
  have hwin : winRegion y.w y.numNtts y.held ∈ y.rs := by simp [HoArgs.rs]
  have hrow : ∀ j < 8 * (blk (y.firstRow + i * 2 ^ y.lr)).length, InRegions y.rs (off (reg m1 .rdx) j) := fun j hj ↦
    rows_in F hF hc (inRange_add' hj)
  have hRk : ∀ q, InRegions y.rs q → ¬ LocalJob.S0 D q := fun q hq ↦ off_src (F.ent.rrt q hq).1 (F.ent.rrt q hq).2
  have hwnw : y.w.toNat + 8 * (y.held * y.numNtts) ≤ 2 ^ 64 := hw.nw _ hwin
  have hM : y.rows M i = blk (y.firstRow + i * 2 ^ y.lr) :=
    (HoArgs.rows_congr F.job.dvd (fun j hj ↦ h.regs _ ⟨_, hwin, inRange_add' hj⟩) hcount).trans (F.rows i hiT)
  have hks : KsAt M (reg m1 .rdx) (blk (y.firstRow + i * 2 ^ y.lr)) := by
    rw [← hM, hrdx]
    exact ksAt_rows F.job.dvd hwnw (fun j hj ↦ (h.plain (hRk _ ⟨_, hwin, inRange_add' hj⟩)).1) hcount
  have hF32 : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := hw.F_toNat
  have hS : D.S ≤ (rspOf m0).toNat := hw.S_le
  have hrl : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hw.rsp_lt
  have hss := F.ss
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 32 := by rw [hrsp, hF32]
  obtain ⟨mf, d, -, -, hla, hcw⟩ := hc
  have hc0 : y.numNtts * 2 ^ y.lr ≠ 0 := hcw.c0
  have hpos : 0 < 8 * (blk (y.firstRow + i * 2 ^ y.lr)).length := by
    rw [hlen, Nat.mul_comm (2 ^ y.lr)]
    have := Nat.pos_of_ne_zero hc0
    omega
  have hfirst : y.firstRow + i * 2 ^ y.lr < 2 ^ 64 := by
    have h1 : i * 2 ^ y.lr < y.held := (hw.loop mf).mul_lt_held hcount
    have h2 := F.job.fh
    omega
  have hchunk : y.numNtts * 2 ^ y.lr < 2 ^ 64 := env_chunk_lt (x := (cc D y c m0).loopCtx mf) hw.env
  refine ⟨⟨⟨⟨show Ss ≤ (rspOf m1).toNat by rw [hr1]; omega, show (rspOf m1).toNat + 8 ≤ 2 ^ 64 by rw [hr1]; omega,
      fun j hj ↦ h.loc _ (hstk _ (inRange_add' hj))⟩, h.rt.1, h.rt.2.1,
      fun q hq ↦ (h.plain (F.job.entry.loc_src (hstk q hq))).2, h.rt.2.2,
      fun l hl j hj hq ↦ GotApart.ne (F.job.entry.loc _ (hstk _ hq)).1.2.1 l hl j hj rfl⟩,
    hcw.rdi, ?_, ?_, hks, hcw.df, ?_, fun q hq hj ↦ F.ent.job q (.inl hj) (hstk q hq),
    fun q hj ↦ ⟨(h.plain (off_src (F.ent.jrt q hj).1 (F.ent.jrt q hj).2)).2, (F.ent.jrt q hj).1.2.1⟩,
    fun b hb ↦ (h.heap b hb).1,
    ⟨hks.1, apart_of_ne hks.1 hpos (by omega) fun j hj k hk hjk ↦
      F.ent.rloc _ (hrow j hj) (hstk _ (by rw [show off (reg m1 .rdx) j = _ from hjk]; exact inRange_add' hk))⟩,
    fun j hj ↦ (h.plain (hRk _ (hrow j hj))).2, fun l hl k hk hin ↦ ?_,
    fun j hj hJ ↦ F.ent.rjob _ (hrow j hj) (.inl hJ),
    fun j hj b hb hin ↦ h.regs_job F.ent (hrow j hj) (.inr ⟨b, hb, hin⟩),
    fun b hb q hin hq ↦ h.job_local F.ent (.inr ⟨b, hb, hin⟩) (hstk q hq)⟩, fun q hq ↦ F.fresh q (h.back ?_)⟩
  · show (reg m1 .rsi).toNat = _
    rw [hcw.rsi, BitVec.toNat_ofNat]
    show (y.firstRow + i * 2 ^ y.lr) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt hfirst]
  · show (reg m1 .rcx).toNat = _
    rw [hcw.rcx, BitVec.toNat_ofNat]
    show (y.numNtts * 2 ^ y.lr) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt hchunk, hlen, Nat.mul_comm]
  · show (rspOf m1).toNat % 16 = 8
    have := hF.al
    rw [hr1]
    omega
  · exact got_off (F.ent.rrt _ (hrin _ hin)).1.2.1 ⟨l, hl, inRange_add' hk⟩
  · rcases hq with hq | hq | ⟨v, hv, -⟩
    · exact .inl hq
    · exact .inr hq
    · exact absurd hv (Nat.not_lt_zero v)

/-! ## The model's facts -/

variable (hQ : HoQ D.job.tasks y blk steps w.bsteps Q) (hsk : SinkOk D y Ss blk Place Wj steps l0 w)

omit F in
include hsk in
/-- A step of a call's segment is a step of its claim. -/
theorem mem_of_seg {c : Claim} {i b : Nat} (hi : c.start ≤ i) (hi' : i < c.stop) {f : DataMem × Loc → DataMem × Loc}
    (hf : f ∈ (w.segs c i).getD b []) : f ∈ w.bsteps c i ∧ f ∈ steps c := by
  have h1 : f ∈ w.bsteps c i := by
    rw [← hsk.flat c i]
    rw [List.getD_eq_getElem?_getD] at hf
    cases e : (w.segs c i)[b]? with
    | none => rw [e] at hf; cases hf
    | some g =>
      rw [e] at hf
      exact List.mem_flatten.mpr ⟨g, List.mem_of_getElem? e, hf⟩
  refine ⟨h1, ?_⟩
  rw [hsk.split c]
  exact List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨hi, by omega⟩, h1⟩

omit [Host] F in
include hQ in
/-- **A block's own steps** keep the invariant and the claim's later blocks ready. -/
theorem run_own {c : Claim} {i : Nat} (hc : c.stop ≤ D.job.tasks) (hi : c.start ≤ i) :
    ∀ fs : List (DataMem × Loc → DataMem × Loc), (∀ f ∈ fs, f ∈ w.bsteps c i ∧ f ∈ steps c) → ∀ s, Q s →
      Mo y blk c (i + 1) s → Q (runSteps (fs.map (liftStep c)) s) ∧ Mo y blk c (i + 1) (runSteps (fs.map (liftStep c)) s)
  | [], _, _, hq, hr => ⟨hq, hr⟩
  | f :: fs, hf, s, hq, hr => by
    obtain ⟨h1, h2⟩ := hf f List.mem_cons_self
    exact run_own hc hi fs (fun g hg ↦ hf g (List.mem_cons_of_mem _ hg)) _ (hQ.step c hc f h2 s hq)
      fun i' h3 h4 ↦ hQ.later c i i' hc hi h3 h4 f h1 s hq (hr i' h3 h4)

omit [Host] F in
include hQ in
/-- **Another claim's steps** keep the invariant and this claim's blocks ready. -/
theorem run_other {c c' : Claim} (hc : c.stop ≤ D.job.tasks) (hc' : c'.stop ≤ D.job.tasks) (ha : RangesApart c c') :
    ∀ fs : List (DataMem × Loc → DataMem × Loc), (∀ f ∈ fs, f ∈ steps c') → ∀ s, Q s → CReady y blk c s.1 →
      CReady y blk c (runSteps (fs.map (liftStep c')) s).1
  | [], _, _, _, hr => hr
  | f :: fs, hf, s, hq, hr =>
    run_other hc hc' ha fs (fun g hg ↦ hf g (List.mem_cons_of_mem _ hg)) _ (hQ.step c' hc' f (hf f List.mem_cons_self) s hq)
      (hQ.other c c' hc hc' ha f (hf f List.mem_cons_self) s hq hr)

omit F in
include hQ hsk in
theorem mo_other {c : Claim} {i : Nat} (hc : c.stop ≤ D.job.tasks) (hi : c.start ≤ i) {s s' : DataMem × (Claim → Loc)}
    (ho : OtherSinkSeg D.T D.job.tasks w.segs c s s') (hq : Q s) (hm : Mo y blk c i s) : Mo y blk c i s' := by
  rcases ho with rfl | ⟨c', hc', hcc, k, b, h1, h2, -, rfl⟩
  · exact hm
  · refine run_other hQ (c := ⟨i, c.stop, c.worker⟩) hc hc'.2.1 ?_ _ (fun f hf ↦ (mem_of_seg hsk h1 h2 hf).2) s hq hm
    rcases hcc.2 with h | h
    · exact .inl h
    · exact .inr (Nat.le_trans h hi)

/-! ## The kit's hypotheses -/

variable (hq0 : Q (D.mem, l0))
include hQ hsk

omit F hQ hsk in
/-- A byte of the own code's sets. -/
theorem own_cases {c : Claim} {m0 : MachineData} (hF : CF D y c m0) {q : BitVec 64} (hq : ORd y m0 q ∨ OWr m0 q) :
    D.Local q ∨ InRegions y.rs q := by
  rcases hq with (h | h) | h
  · exact .inl (hF.loc (owr_stack hF.wok h))
  · exact .inr h
  · exact .inl (hF.loc (owr_stack hF.wok h))

omit F hQ hsk in
theorem Base.cf {c : Claim} {m0 : MachineData} {θ : Hand} {st : MachineState} {s : DataMem × (Claim → Loc)}
    (h : Base D y (RepE D y Q) c m0 θ st s) : CF D y c m0 := ⟨h.of, h.stk, h.wok, h.al⟩

omit F hQ hsk in
theorem atP_cf {c : Claim} {m0 : MachineData} {p : Pt} {θ : Hand} {on : Option OnceRun} {st : MachineState}
    {s : DataMem × (Claim → Loc × Nat)} (h : AtP w (hoO D y kH blk Q) c m0 p θ on st s) (hp : p ≠ .ret) :
    CF D y c m0 := by
  cases p with
  | own i => exact Base.cf h.2.1.1
  | call i b => obtain ⟨m1, hc, -⟩ := h; exact hc.1
  | ret => exact absurd rfl hp

omit F hQ in
/-- The bytes that a call may write do not depend on which entry of the call names them. -/
theorem wr_at {c : Claim} {m0 m1 : MachineData} {i b : Nat} (hc : Call D y kH c m0 i m1) {s : DataMem × (Claim → Loc)}
    {hd : List (BitVec 64 × Nat)} {q : BitVec 64} (h : WrP w (hoO D y kH blk Q) c m0 (.call i b) hd s q) :
    w.Wr c i m1 b hd s q := by
  obtain ⟨m1', hc', h⟩ := h
  have e := CF.rsp hc
  have e' := CF.rsp hc'.2
  exact (hsk.setsAt c i m1' m1 (e'.1.trans e.1.symm) (e'.2.2.trans e.2.2.symm) b hd s q).2 h

omit F hQ in
/-- The same for the reads. -/
theorem rd_at {c : Claim} {m0 m1 : MachineData} {i b : Nat} (hc : Call D y kH c m0 i m1) {s : DataMem × (Claim → Loc)}
    {hd : List (BitVec 64 × Nat)} {q : BitVec 64} (h : RdP w (hoO D y kH blk Q) c m0 (.call i b) hd s q) :
    w.Rd c i m1 b hd s q := by
  obtain ⟨m1', hc', h⟩ := h
  have e := CF.rsp hc
  have e' := CF.rsp hc'.2
  exact (hsk.setsAt c i m1' m1 (e'.1.trans e.1.symm) (e'.2.2.trans e.2.2.symm) b hd s q).1 h

omit hQ in
/-- **What a claim may write at one of its points** is in `Local`, or, at a call, a byte of `J` that the sink writes. -/
theorem wr_cases {c : Claim} {m0 : MachineData} {p : Pt} {θ : Hand} {on : Option OnceRun} {st : MachineState}
    {s : DataMem × (Claim → Loc × Nat)} (h : AtP w (hoO D y kH blk Q) c m0 p θ on st s) {q : BitVec 64}
    (hq : WrP w (hoO D y kH blk Q) c m0 p (θ.ext c.worker) (er s) q) : scratchRet m0 D.S q ∨ ((∃ i b, p = .call i b) ∧ Wj q) := by
  cases p with
  | own i => exact .inl (owr_stack h.2.1.1.wok hq)
  | call i b =>
    obtain ⟨m1, hc, hq⟩ := hq
    exact (hsk.wrIn _ _ _ _ _ _ _ hq).elim (fun h1 ↦ .inr ⟨⟨i, b, rfl⟩, h1⟩) fun h1 ↦ .inl (stack_in F hc.1 hc.2 h1).1
  | ret => exact hq.elim

omit hQ in
/-- **What a claim may read at one of its points**: its stack, the job's regions, and, at a call, `J` and GOT slots. -/
theorem rd_cases {c : Claim} {m0 : MachineData} {p : Pt} {θ : Hand} {on : Option OnceRun} {st : MachineState}
    {s : DataMem × (Claim → Loc × Nat)} (h : AtP w (hoO D y kH blk Q) c m0 p θ on st s) {q : BitVec 64}
    (hq : RdP w (hoO D y kH blk Q) c m0 p (θ.ext c.worker) (er s) q) : scratchRet m0 D.S q ∨ InRegions y.rs q ∨
      ((∃ i b, p = .call i b) ∧ y.J q) ∨ ∃ l ∈ runtimeSyms, l ≠ "__tls_get_addr" ∧ InRange (gotAddr l) 8 q := by
  cases p with
  | own i => exact hq.elim (fun h1 ↦ .inl (owr_stack h.2.1.1.wok h1)) fun h1 ↦ .inr (.inl h1)
  | call i b =>
    obtain ⟨m1, hc, hq⟩ := hq
    rcases hsk.rdIn _ _ _ _ _ _ _ hq with h1 | h1 | h1 | h1
    · exact .inr (.inr (.inl ⟨⟨i, b, rfl⟩, h1⟩))
    · exact .inl (stack_in F hc.1 hc.2 h1).1
    · exact .inr (.inl (rows_in F hc.1 hc.2 h1))
    · exact .inr (.inr (.inr h1))
  | ret => exact hq.elim

omit hQ hsk in
/-- A byte of the job, in a memory of the run, is mapped and none of the pool's or the runtime's. -/
theorem job_shared {θ : Hand} {M : DataMem} {s : DataMem × (Claim → Loc)} (h : HEnv D y.J y.H (InRegions y.rs) θ M s)
    {q : BitVec 64} (hq : JobByte y.J (handHeap y.H θ) M q) :
    ¬ D.Local q ∧ (M.get? q).isSome ∧ ¬ θ.rt.own q ∧ ¬ D.Barred q := by
  refine ⟨h.job_local F.ent hq, ?_⟩
  rcases hq with hq | ⟨b, hb, hq⟩
  · have := h.plain (off_src (F.ent.jrt q hq).1 (F.ent.jrt q hq).2)
    exact ⟨this.1, this.2, F.shared q (.inl hq)⟩
  · have hl := (h.heap b hb).1
    obtain ⟨e, hk⟩ := inRange_base hq
    refine ⟨by rw [← e]; exact (h.rt.2.1.2.2 b hl).1 _ hk, by rw [← e]; exact h.rt.2.1.1 b hl _ hk, ?_⟩
    rcases h.heap_src hb hq with h1 | h1
    · exact F.shared q (.inr h1)
    · have hr := src_iff.1 h1
      exact fun h2 ↦ (F.job.entry.bar q h2).2.2.1 hr

omit hQ hsk in
/-- A byte that the sink writes, or of the job's heap or the hand, is none that the pool's code reads. -/
theorem job_fixed {θ : Hand} {M : DataMem} {s : DataMem × (Claim → Loc)} (h : HEnv D y.J y.H (InRegions y.rs) θ M s)
    {q : BitVec 64} (hq : Wj q ∨ ∃ b ∈ handHeap y.H θ M, InRange b.1 b.2 q) : ¬ D.Fixed q := by
  rcases hq with hq | ⟨b, hb, hq⟩
  · exact F.fixed q (.inl hq)
  · rcases h.heap_src hb hq with h1 | h1
    · exact F.fixed q (.inr h1)
    · exact fun h2 ↦ (F.job.entry.fix q h2).2.1 (src_iff.1 h1)

include hq0

/-- **The kit's hypotheses for the hand-over closure.** -/
theorem tramp (hL : L = w.L) :
    TrampM D steps l0 y.j.Inv (CReady y blk) (HoPost D y steps l0) w (hoO D y kH blk Q) := by
  subst hL
  constructor
  case init => exact ⟨hsk.init, HEnv.init F.ent l0, hq0⟩
  case entry => exact hsk.entry
  case ok => exact fun M θ s h ↦ h.2.1.ok F.ent
  case view =>
    intro M M' θ s h hv
    exact ⟨hsk.reads _ _ _ _ _ h.1 fun q hq ↦ (hv q).1 (h.2.1.job_local F.ent hq), h.2.1.view F.ent hv, h.2.2⟩
  case split => exact hsk.split
  case flat => exact hsk.flat
  case bl0 => exact hsk.bl0
  case start =>
    intro c m0 θ s hc hcp hstk hr _ hrdy _
    have hE := hr.2
    exact ⟨⟨hc, hstk, ⟨F.job.lr, F.job.dvd, F.job.fh, F.job.s32, F.job.nw, hc.1, F.job.tasks ▸ hc.2.1,
      hcp.1.trans F.job.data, hcp.2.1, hcp.2.2.1, hcp.2.2.2.1, fun p hp hq ↦ (F.job.rs p hq).1 (.inl (.inl ⟨_, hc.2.2, stk_of hstk hp⟩)),
      (repOk F).env _ _ _ hE, hcp.2.2.2.2.2.2.2.2.2⟩, hE, hcp.2.2.2.2.1⟩, hrdy, .inl ⟨rfl, F.job.job, rfl, fun _ _ ↦ rfl⟩⟩
  case own =>
    intro c m0 i θ st s hi hi' ha
    obtain ⟨⟨-, hext⟩, hmid, hbl, hr⟩ := ha
    refine (walk F.job (repOk F) hmid).monoR fun st₁ h1 ↦ h1.imp_right fun ⟨hs, hk, hcase⟩ ↦ ?_
    have hv := view_of_frame hmid.1 (repOk F) hs hk
    have hr' : RepM w (hoO D y kH blk Q) st₁.data.dmem θ s :=
      ⟨hsk.reads _ _ _ _ _ hr.1 fun q hq ↦ (hv q).1 (hr.2.1.job_local F.ent hq), hr.2.1.view F.ent hv, hr.2.2⟩
    refine ⟨fun q hq ↦ (hv q).1 hq, hr', ?_⟩
    rcases hcase with ⟨hlt, hpc, hcall⟩ | hret
    · have hF := Base.cf hmid.1
      obtain ⟨hnd, hfit, hpre⟩ := hmid.2.1 i (Nat.le_refl _) hlt
      have hat := hsk.start c i θ st₁.data (er s) _ hmid.1.of hi hlt hext (callAtM F hF hcall hr'.2.1)
        hr'.1 hbl (hQ.inv _ hr.2.2) hpre hnd hfit
      rw [← hpc] at hat
      exact .inl ⟨hlt, st₁.data, ⟨hF, hcall⟩, hat, fun _ _ _ ↦ rfl,
        fun i' h1 h2 ↦ hmid.2.1 i' (Nat.le_of_succ_le h1) h2⟩
    · exact .inr hret
  case call =>
    intro c m0 i m1 b θ on st s hi hi' hb hcall hat hkf hr hps s' oR oW held Sh h1 h2 h3 h4
    obtain ⟨hF, hC⟩ := hcall
    have hmem := fun f hf ↦ mem_of_seg hsk hi hi' (b := b) (f := f) hf
    obtain ⟨hp1, hp2, hp3⟩ := placed_run (c := c) ((w.segs c i).getD b []) (fun f hf ↦ hsk.placed c f (hmem f hf).2) (er s)
    obtain ⟨hq', hm'⟩ := run_own hQ hF.of.2.1 hi _ hmem (er s) hr.2.2 hkf.2
    have hsc : ∀ q, scratchRet m1 Ss q → D.Local q := fun q hq ↦ hF.loc (stack_in F hF hC hq).1
    refine (hsk.seg c i m1 b θ on st (er s) (psOf w s) hF.of hi hi' hb hps hat hr.1 (callAtM F hF hC hr.2.1)
      (D.tbs c.worker) oR oW held Sh h1 h2 h3 h4).monoR fun st₁ hst ↦ hst.imp (F.job.stop _) fun hst ↦
        SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun fr on' st' hG ↦ ?_) hst
    obtain ⟨hfr, θ', hat', hrep', hlk, hkd⟩ := hG
    have hE' := hr.2.1.link F.ent hF.of.2.2 hlk hsc hp1 hp2 hp3
    -- a byte of `Local` off the call's stack is kept
    have hloc : ∀ q, D.Local q → ¬ scratchRet m1 Ss q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hn ↦ by
      refine hlk.same q ?_
      rintro (h | h | h | h)
      · exact F.ent.job q (.inl h) hq
      · exact hn h
      · exact hE'.job_local F.ent (.inr h) hq
      · exact F.job.entry.loc_src hq (hr.2.1.back h)
    refine ⟨hfr, θ', hat', ⟨fun j h8 hj ↦ ?_, hm'⟩, hrep', ⟨hE', hq'⟩, hlk.ghostStep D.lines, ?_⟩
    · refine (hloc _ (hF.loc (owr_stack hF.wok (inRange_add' hj))) fun hs ↦ ?_).trans (hkf.1 j h8 hj)
      have h5 := (stack_in F hF hC hs).2
      have hF32 : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := hF.wok.F_toNat
      have hrl : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hF.wok.rsp_lt
      have hs32 : 32 ≤ (rspOf m0).toNat := Nat.le_trans hF.wok.s32 hF.wok.S_le
      rw [toNat_add_ofNat _ _ (by omega), hF32] at h5
      omega
    · rintro c' m0' q hl (hp | ⟨hal, hq | ⟨v, hv, b', hb', hq⟩⟩)
      · exact hp.elim
      · exact hkd hal q (.inl hq)
      · rcases List.mem_append.mp hb' with hb' | hb'
        · -- a byte of a worker's line
          have hlv := hr.2.1.lines v hv b' hb'
          obtain ⟨e, hk⟩ := inRange_base hq
          have hoff : ∀ {q'}, OffRt D.σ D.T D.tbs D.off D.lines q' → q' ≠ q := by
            rintro _ ho rfl
            obtain ⟨rfl, -⟩ := mem_lineTok.1 hb'
            exact ho.2.2 v hv (.inr hq)
          refine hlk.same q ?_
          rintro (h5 | h5 | ⟨a, ha, h5⟩ | h5 | h5)
          · exact hoff (F.ent.jrt q h5).1 rfl
          · exact hoff (F.job.entry.loc q (hsc q h5)).1 rfl
          · obtain rfl := live_eq (hE'.ghostOk F.ent) (hE'.lines v hv b' hb') (hE'.heap a ha).1 hq h5
            rcases (hE'.heap _ ha).2 with h6 | h6
            · exact hoff ((F.ent.heap _ h6).2 q h5) rfl
            · exact h6 (F.ent.lines_live hv hb')
          · exact hr.2.1.rt.2.1.1 b' hlv _ hk (by rw [e]; exact h5)
          · have := (hr.2.1.rt.2.1.2.2 b' hlv).1 _ hk
            rw [e] at this
            rw [← Option.not_isSome, this] at h5
            cases h5
        · have e := Hand.mem_ext.1 hb'
          exact hkd hal q (.inr ⟨b', by rw [e]; exact List.mem_singleton_self _, hq⟩)
  case ret =>
    intro c m0 i m1 θ on st s hi hi' hcall hat hkf hE
    obtain ⟨hon, hext, hpc, hrsp, hsv, hdf, hbl⟩ := hsk.done c i m1 θ on st s hat
    obtain ⟨hF, mf, d, hpush, hret, hl, hcw⟩ := hcall
    have hb : Base D y (RepE D y Q) c m0 θ st s := ⟨hF.of, hF.stk, hF.wok, hE, hF.al⟩
    refine ⟨⟨hon, hext⟩, ⟨hb, hkf.2, .inr ⟨hpc.trans hcw.ret, i, rfl, mf, hpush, hret,
      ⟨hl.lo, hl.hi, (hsv _ rfl).trans hcw.rc, (hsv _ rfl).trans ((hcw.regs _ (by simp)).trans hl.rb),
        (hsv _ rfl).trans hcw.re, hrsp.trans (congrArg (· + 8#64) hcw.rsp), fun r hr ↦ ?_, fun j h8 hj ↦ ?_,
        (repOk F).env _ _ _ hE, fun j hj ↦ hE.1.loc _ (hb.local_ (inRange_add' hj)), hdf⟩⟩⟩, hbl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        exact (hsv _ rfl).trans ((hcw.regs _ (by simp)).trans (hl.saved _ (by simp)))
    · refine (hkf.1 j h8 hj).trans ((hcw.same _ fun hin ↦ ?_).trans (hl.frame j h8 hj))
      have hj40 : j < 40 := hj
      change (rspOf m0 - 32#64 + BitVec.ofNat 64 j - (rspOf m0 - 32#64)).toNat < 8 at hin
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hin
      omega
  case stableOwn =>
    intro c c' m0 i θ θ' st s s' M' hi _ ha _ ho hr' hmv
    obtain ⟨-, ⟨hb, hmo, hcase⟩, -, hr⟩ := ha
    have hfr : ∀ q, OWr m0 q → M'.get? q = st.data.dmem.get? q := fun q hq ↦ hmv.2 q (.inl (hb.local_ hq))
    refine ⟨⟨hb.of, hb.stk, hb.wok, hr'.2, hb.al⟩, mo_other hQ hsk hb.of.2.1 hi ho hr.2.2 hmo, ?_⟩
    obtain ⟨d, pc⟩ := st
    rcases hcase with ⟨hi, hpc, hst, h1⟩ | ⟨hpc, t, hit, mf, hpush, hret, hl⟩
    · refine .inl ⟨hi, hpc, ?_, fun q hq ↦ (hfr q hq).trans (h1 q hq)⟩
      change ({ d with dmem := M' } : MachineData) = { m0 with dmem := M' }
      simp only at hst
      rw [hst]
    · refine .inr ⟨hpc, t, hit, mf, hpush, hret, ⟨hl.lo, hl.hi, hl.rc, hl.rb, hl.re, hl.rsp, hl.saved,
        fun j h8 hj ↦ (hfr _ (inRange_add' hj)).trans (hl.frame j h8 hj), (repOk F).env _ _ _ hr'.2, fun j hj ↦ ?_, hl.df⟩⟩
      have := hfr _ (inRange_add' (a := rspOf m0 - 32#64) hj)
      change (M'.get? (rspOf m0 - 32#64 + BitVec.ofNat 64 j)).isSome
      rw [this]
      exact hl.frMapped j hj
  case stableCall =>
    intro c c' m0 i m1 b θ θ' on st s s' M' hi _ hb hcall hat hkf hr hne hcT ho hps hmo hr' hmv
    obtain ⟨hF, hC⟩ := hcall
    have hmove : HandMove c.worker θ θ' := by
      refine ⟨ext_of_step hne hmv.1, fun b hb ↦ (hmv.1.2.2.1 b hb).elim .inl fun h1 ↦ ?_, fun v b hh ↦ ?_⟩
      · exact (List.mem_append.mp h1).imp (hr'.2.1.lines _ hcT b) fun h1 ↦ ⟨_, Hand.mem_ext.1 h1⟩
      · have hv := hr'.2.1.hold v b hh
        by_cases e : v = c'.worker
        · subst e
          refine (hmv.1.2.2.2.2.2.1 b (List.mem_append_right _ (Hand.mem_ext.2 hh))).imp_left fun h1 ↦ ?_
          rcases List.mem_append.mp h1 with h1 | h1
          · exact absurd (F.ent.lines_live hcT h1) hv.2.2
          · exact Hand.mem_ext.1 h1
        · exact .inl (Hand.mem_ext.1 (ext_of_step e hmv.1 ▸ Hand.mem_ext.2 hh))
    refine ⟨hsk.stable c i m1 b θ θ' on st (er s) (er s') _ _ M' hb hat ho hps hmo hr.1 hr'.1 hmove (fun hal q hq ↦ ?_)
      (fun q hq ↦ ?_) (callAtM F hF hC hr'.2.1),
      fun j h8 hj ↦ (hmv.2 _ (.inl (hF.loc (owr_stack hF.wok (inRange_add' hj))))).trans (hkf.1 j h8 hj),
      mo_other hQ hsk hF.of.2.1 (Nat.le_succ_of_le hi) ho hr.2.2 hkf.2⟩
    · by_cases hk : θ.rt.own q ∨ InWords ((θ.ghost D.lines).tok c'.worker) q
      · rw [hmv.2 q (.inr (.inr ⟨hal, hk.imp_right fun h1 ↦ ⟨_, hcT, h1⟩⟩))]; exact hq
      · exact hmv.1.1 q hk hq
    · rcases hq with hq | hq
      · exact hmv.2 q (.inl (hF.loc (stack_in F hF hC hq).1))
      · have hrs := rows_in F hF hC hq
        exact (hr'.2.1.regs q hrs).trans (hr.2.1.regs q hrs).symm
  case openAt => exact fun c i m1 b θ o' st s ↦ hsk.openAt c i m1 b θ o' st s
  case keep => exact fun c i m1 b hd s s' q h ↦ hsk.keep c i m1 b hd s s' q h
  case foot =>
    intro c m0 p θ on st s q _ ha hq
    have h := ha.rep.2.1
    have hF : CF D y c m0 := atP_cf ha (by rintro rfl; exact hq.elim False.elim False.elim)
    have hwr : ∀ {q}, WrP w (hoO D y kH blk Q) c m0 p (θ.ext c.worker) (er s) q → D.Local q ∨ y.J q := fun hw ↦
      (wr_cases F hsk ha hw).imp (fun h1 ↦ hF.loc h1) fun h1 ↦ F.wj _ h1.2
    have key : scratchRet m0 D.S q ∨ InRegions y.rs q ∨ y.J q ∨
        ∃ l ∈ runtimeSyms, l ≠ "__tls_get_addr" ∧ InRange (gotAddr l) 8 q :=
      hq.elim (fun h1 ↦ (rd_cases F hsk ha h1).imp_right (·.imp_right (·.imp_left And.right)))
        fun h1 ↦ (wr_cases F hsk ha h1).imp_right fun h2 ↦ .inr (.inl (F.wj _ h2.2))
    rcases key with h1 | h1 | h1 | ⟨l, hl, hne, h1⟩
    · have h2 : D.Stacks q := .inl ⟨_, hF.of.2.2, stk_of hF.stk h1⟩
      have h3 := h.plain (F.job.entry.loc_src (.inl h2))
      exact ⟨h3.1, h3.2, (F.job.stk q h2).1, fun _ ↦ .inl (stk_of hF.stk h1), fun _ ↦ (F.job.stk q h2).2⟩
    · have h2 := F.job.rs q h1
      have h3 := h.plain (off_src (F.ent.rrt q h1).1 (F.ent.rrt q h1).2)
      exact ⟨h3.1, h3.2, h2.2, fun h4 ↦ absurd h4 h2.1,
        fun h4 ↦ ((hwr h4).elim h2.1 fun h5 ↦ F.ent.rjob q h1 (.inl h5)).elim⟩
    · obtain ⟨h2, h3, h4, h5⟩ := job_shared F h (.inl h1)
      exact ⟨h3, h4, h5, fun h7 ↦ absurd h7 h2, fun h8 ↦
        (wr_cases F hsk ha h8).elim (fun h9 ↦ absurd (hF.loc h9) h2) fun h9 ↦ F.fixed q (.inl h9.2)⟩
    · obtain ⟨e, hk⟩ := inRange_base h1
      have hg := h.rt.2.2.1 l hl
      refine ⟨by rw [← e]; exact hg.1.1 _ hk, by rw [← e]; exact hg.2.2 _ hk, F.got l hl hne q h1,
        fun h4 ↦ (got_off (F.job.entry.loc q h4).1.2.1 ⟨l, hl, h1⟩).elim, fun h4 ↦ ?_⟩
      exact ((hwr h4).elim (fun h5 ↦ got_off (F.job.entry.loc q h5).1.2.1 ⟨l, hl, h1⟩)
        fun h5 ↦ got_off (F.ent.jrt q h5).1.2.1 ⟨l, hl, h1⟩).elim
  case shar =>
    intro c m0 i b θ on st s q ha hq
    have hw : Wj q ∨ ∃ b ∈ handHeap y.H θ st.data.dmem, InRange b.1 b.2 q := hq.elim
      (fun h1 ↦ (F.lw _ q h1).imp_right fun ⟨b, hb, h2⟩ ↦ ⟨b, mem_handHeap.2 (.inl hb), h2⟩) fun h1 ↦ .inl (hsk.wdIn q h1)
    obtain ⟨h1, h2, h3, h4⟩ := job_shared F ha.rep.2.1 (hw.imp_left (F.wj q))
    exact ⟨h1, h2, h3, h4, job_fixed F ha.rep.2.1 hw⟩
  case excl =>
    intro c c' m0 m0' p p' θ on on' st st' s q hcc _ _ ha ha' hw hl
    have hF : CF D y c m0 := atP_cf ha (by rintro rfl; exact hw)
    rcases wr_cases F hsk ha hw with h1 | ⟨⟨i, b, rfl⟩, h1⟩
    · exact absurd (hF.loc h1) hl
    · have hJ := F.wj q h1
      cases p' with
      | ret => exact ⟨id, id⟩
      | own i' =>
        have hF' := Base.cf ha'.2.1.1
        have : ∀ {P : Prop}, (P → ORd y m0' q ∨ OWr m0' q) → ¬ P := fun hP hp ↦
          (own_cases hF' (hP hp)).elim hl fun h2 ↦ F.ent.rjob q h2 (.inl hJ)
        exact ⟨this .inl, this .inr⟩
      | call i' b' =>
        obtain ⟨m1, hc, hat, -⟩ := ha
        obtain ⟨m1', hc', hat', -⟩ := ha'
        have h2 := hsk.excl c c' i i' m1 m1' b b' θ on on' st st' (er s) q hcc hat hat' (wr_at hsk hc.2 hw) hJ
        exact ⟨fun h3 ↦ h2.1 (rd_at hsk hc'.2 h3), fun h3 ↦ h2.2 (wr_at hsk hc'.2 h3)⟩
  case words =>
    intro c c' m0 m0' i b p' θ on on' st st' s q _ _ _ ha ha' hq
    have hr := ha.rep
    have hjb := (F.lw _ q hq).imp (F.wj q) fun ⟨b, hb, h2⟩ ↦ (⟨b, mem_handHeap.2 (.inl hb), h2⟩ :
      ∃ b ∈ handHeap y.H θ st.data.dmem, InRange b.1 b.2 q)
    cases p' with
    | ret => exact ⟨id, id⟩
    | own i' =>
      have hF' := Base.cf ha'.2.1.1
      have : ∀ {P : Prop}, (P → ORd y m0' q ∨ OWr m0' q) → ¬ P := fun hP hp ↦
        (own_cases hF' (hP hp)).elim (hr.2.1.job_local F.ent hjb) fun h2 ↦ hr.2.1.regs_job F.ent h2 hjb
      exact ⟨this .inl, this .inr⟩
    | call i' b' =>
      obtain ⟨m1', hc', hat', -⟩ := ha'
      have h2 := hsk.words c' i' m1' b' θ on' st' (er s) _ _ q hat' hr.1 hq
      exact ⟨fun h3 ↦ h2.1 (rd_at hsk hc'.2 h3), fun h3 ↦ h2.2 (wr_at hsk hc'.2 h3)⟩
  case once =>
    intro c m0 p θ on st s q _ ha hq
    have hJ := F.wj q (hsk.wdIn q hq)
    cases p with
    | ret => exact ⟨id, fun _ ↦ id⟩
    | own i =>
      have hF' := Base.cf ha.2.1.1
      have : ∀ {P : Prop}, (P → ORd y m0 q ∨ OWr m0 q) → ¬ P := fun hP hp ↦
        (own_cases hF' (hP hp)).elim (F.ent.job q (.inl hJ)) fun h2 ↦ F.ent.rjob q h2 (.inl hJ)
      exact ⟨this .inr, fun _ ↦ this .inl⟩
    | call i b =>
      obtain ⟨m1, hc, hat, -⟩ := ha
      have h2 := hsk.once c i m1 b θ on st (er s) q hat hq
      exact ⟨fun h3 ↦ h2.1 (wr_at hsk hc.2 h3), fun hd h3 ↦ h2.2 hd (rd_at hsk hc.2 h3)⟩
  case final =>
    intro M θ s ps cs hrep hE hps hext hid ht hran
    have hn : θ.hold = none := by
      rcases e : θ.hold with _ | ⟨v, b⟩
      · rfl
      · have := Hand.mem_ext.2 e
        rw [hext v (hE.1.hold v b e).1] at this
        cases this
    have hEA := hE.1.toEnvAt F.ent hn
    exact ⟨_, s, cs, ht, hran, hEA.since, hEA.ghost, EnvAt.final F.comp F.ent.reads hEA (hsk.final M θ s ps hrep hps) hid,
      hEA.inHeap, hEA.heap⟩

/-- **The hand-over's claims run on the pool's machine**: `CodeSteps`, from the sink's realization of its steps. -/
theorem codeSteps (hL : L = w.L) :
    CodeSteps D False (fun c ↦ (csegs w c).flatten) (fun c ↦ (l0 c, 0)) y.j.Inv (CReady y blk) (HoPost D y steps l0)
      (fun M γ s ↦ ∃ θ, γ = θ.ghost D.lines ∧ RepM w (hoO D y kH blk Q) M θ s)
      (fun c m0 γ q ↦ (hoO D y kH blk Q).Priv c m0 q ∨ Quiet D w γ q) (RdM D w (hoO D y kH blk Q)) (WrM D w (hoO D y kH blk Q))
      (csegs w) (AtM D w (hoO D y kH blk Q)) (fun _ _ _ ↦ False)
      (fun c _ _ s ↦ (s.2 c).2 = (ProverX64V3Clmul.Runtime.StepsKit.tsegs w.w0 c).length) :=
  (tramp F hQ hsk hq0 hL).codeSteps

end

/-- **The run invariant** from the model's `ReadySteps` and the sink's `later`. -/
theorem hoQ_of {Pre : DataMem → Prop} (hrs : ReadySteps Pre y.j.Inv l0 (CReady y blk) steps D.job.tasks)
    (hpre : Pre D.mem) (hsk : SinkOk D y Ss blk Place Wj steps l0 w) :
    ∃ Q, Q (D.mem, l0) ∧ HoQ D.job.tasks y blk steps w.bsteps Q := by
  obtain ⟨Q, h0, h1, h2, h3⟩ := hrs
  obtain ⟨Q', k0, k1, k2⟩ := hsk.later
  exact ⟨fun s ↦ Q s ∧ Q' s, ⟨h0 _ hpre, k0⟩, fun s h ↦ h1 s h.1, fun c hc f hf s h ↦ ⟨h2 c hc f hf s h.1, k1 c hc f hf s h.2⟩,
    fun c c' hc hc' ha f hf s h ↦ h3 c c' hc hc' ha f hf s h.1, fun c i i' hc hi h3 h4 f hf s h ↦ k2 c i i' hc hi h3 h4 f hf s h.2⟩

end

end

#guard_axioms codeSteps
#guard_axioms hoQ_of

end ProverX64V3Clmul.Ntt.HandOver.TrampH
