module

public import ProverAsm.Bus.X64.Balance.Leaves.Begun
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Runtime.X64.LoneAlloc
public import ProverAsm.Runtime.X64.CauseDispatch
import ProverAsm.Heavy

/-!
# A dispatch inlined in a function's body: a job of allocating claims

- `Work`: a job whose claims run tasks (`loopEff`), read `R` and write `W`. `Work.Ok`: what the pool's proofs ask of it.
- `JobUse`: where its bytes are: in the body's own memory above the callees' stack, or in read-only data; what it writes is in held blocks.
- `Done`: what the job did, from the cut `m` and the dispatch's start `s` to its end, by either path.
- `site_done`: by the pool. `lone_done`: in one claim, when the function calls the trampoline itself.
- `done_clear`: `IN_TASK` cleared, the state is one of the call again (`CallKept`).
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverAsm.Runtime.X64.DispSite

set_option linter.unusedSectionVars false

@[expose] public section

/-- **A job of tasks**: its claims read `R` and the claim `c` writes `W c`, all in `J`; what is written is in `Wr`. -/
structure Work where
  job : Job
  task : Nat → DataMem → DataMem
  Inv : DataMem → Prop
  J : BitVec 64 → Prop
  R : BitVec 64 → Prop
  W : Claim → BitVec 64 → Prop
  Wr : BitVec 64 → Prop

/-- What the pool's proofs ask of the job, in the memory `m` at the cut. -/
structure Work.Ok (w : Work) (cell : BitVec 64) (m : MachineData) : Prop where
  confined : Confined (loopEff w.task) w.W (fun _ ↦ w.R) cell
  apart : ∀ c c', RangesApart c c' → ∀ q, w.W c q → ¬ w.W c' q ∧ ¬ w.R q
  reads : ∀ q, w.R q → w.J q
  writes : ∀ c q, w.W c q → w.J q ∧ w.Wr q
  inv : ∀ d : DataMem, (∀ q, w.R q → d.get? q = m.dmem.get? q) → (∀ q, w.J q → (d.get? q).isSome) → w.Inv d
  small : w.job.tasks < 2 ^ 62

/-- The claim of all tasks. -/
def Work.all (w : Work) : Claim := ⟨0, w.job.tasks, 0⟩

/-- **A byte that the call only reads**: data memory at the entry, off all that the call, the pool and its threads may write. -/
structure RoByte [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (q : BitVec 64) : Prop where
  map : (m0.dmem.get? q).isSome
  stk : ¬ scratchRet m0 S q
  got : GotApart q 1
  own : ¬ σ.own q
  reg : ¬ InRegions (sc.regions T ++ (ps, proverStateBytes) :: blocks) q
  pool : ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q)
  task : q ≠ tb + addrOf inTaskDtpoffLabel

/-- **Where the job's bytes are**: in the body's own memory above the callees' stack, or only read by the call. `fw` are the frame's words that the dispatch's code writes. -/
structure JobUse [Host] (S F : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (own : List (BitVec 64 × Nat)) (m0 : MachineData)
    (fw : List (Nat × Nat)) (w : Work) : Prop where
  byte : ∀ q, w.J q → (Mine S ps own m0 q ∧ ¬ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - F) ∧ ∀ x ∈ fw, ¬ InRange (slot m0 F x.1) x.2 q) ∨
    RoByte S σ T pool wp tb cell sc blocks ps m0 q
  wr : ∀ q, w.Wr q → InRegions own q

/-- **What the job did**, from the cut `m` (`Sr` bytes of stack for the callees) and the dispatch's start `s` to `st`: the runtime's and the pool's step; what may have changed; the tasks' writes, as on a memory `d` with the
job's bytes of the cut. -/
structure Done [Kraken.Labels] (rt : Runtime) (Sr F : Nat) (σ' : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData) (fw : List (Nat × Nat)) (w : Work) (m s : MachineData)
    (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (st : MachineData) : Prop where
  rt : DispatchRt rt σ' σ2 pool wp cell T sc [] l2 s st
  kept : KeptOff (RtMem σ' T sc.lines s.dmem) s.dmem st.dmem
  hole : HoleKept s st
  same : SameOutside s.dmem st.dmem fun q ↦ DispatchMem Sr σ' pool wp T sc m q ∨ w.Wr q ∨ ∃ x ∈ fw, InRange (slot m0 F x.1) x.2 q
  val : ∃ d : DataMem, (∀ q, w.J q → d.get? q = m.dmem.get? q) ∧ ∀ q, w.J q → st.dmem.get? q = (loopEff w.task w.all d).get? q

/-- **The end of the dispatch**, `IN_TASK` clear, from the cut `m`. -/
structure Ran [Kraken.Labels] (rt : Runtime) (S Sr F : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData)
    (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (fw : List (Nat × Nat)) (w : Work) (m : MachineData) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (st : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ2 l2 own st
  hole : HoleKept m st
  same : SameOutside m.dmem st.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ w.Wr q ∨ ∃ x ∈ fw, InRange (slot m0 F x.1) x.2 q
  val : ∃ d : DataMem, (∀ q, w.J q → d.get? q = m.dmem.get? q) ∧ ∀ q, w.J q → st.dmem.get? q = (loopEff w.task w.all d).get? q

end

public section

section
variable [Host] {rt : Runtime} {S Sr Sd F : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m s st st' : MachineData} {lines' l2 : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {q : BitVec 64} {ts : List (BitVec 64 × Nat)} {fw : List (Nat × Nat)} {w : Work}

local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks ps m0
local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc

/-- The claims write their bytes only. -/
theorem runClaims_same (hw : w.Ok cell m) : ∀ (cs : List Claim) (d : DataMem), ¬ w.Wr q → (runClaims (loopEff w.task) cs d).get? q = d.get? q
  | [], _, _ => rfl
  | c :: cs, d, h => (runClaims_same hw cs _ h).trans (hw.confined.1 c d q fun hx ↦ h (hw.writes c q hx).2)

/-- **A byte of the job** at the cut. -/
theorem use_byte (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (hS : 48 ≤ S) (hSr : Sr + F ≤ S) (hfw : ∀ x ∈ fw, x.1 + x.2 ≤ F)
    (U : JobUse S F σ T pool wp tb cell sc blocks ps own m0 fw w) (hq : w.J q) : (m.dmem.get? q).isSome ∧ ¬ PoolByte σ T pool wp cell sc m0 q ∧ OffRt σ' T sc.tbs sc.off lines' q ∧ ¬ Opens Sr F tb m0 q ∧
      (∀ x ∈ fw, ¬ InRange (slot m0 F x.1) x.2 q) ∧ ¬ RtMem σ' T lines' m.dmem q := by
  have fin : (m.dmem.get? q).isSome → ¬ PoolByte σ T pool wp cell sc m0 q → ¬ RtMem σ' T lines' m.dmem q → GotApart q 1 → OffRt σ' T sc.tbs sc.off lines' q := fun _ h2 h3 h4 ↦
    ⟨fun hx ↦ h3 (.inl hx), h4, fun i hi hx ↦ hx.elim (fun hx ↦ h2 (.inr (.inr ⟨i, hi, hx⟩))) fun hx ↦ h3 (.inr (.inr ⟨i, hi, hx⟩))⟩
  rcases U.byte q hq with ⟨hm, hb, hx⟩ | hr
  · obtain ⟨h1, h2, h3, -, h5⟩ := h.mine H hS hm
    have hs : (m.dmem.get? q).isSome := by
      cases e : m.dmem.get? q with
      | none => exact absurd (.inr (.inl (by rw [e]; rfl))) h2
      | some _ => rfl
    exact ⟨hs, h1, fin hs h1 h2 (gotApart_of h3), fun ho ↦ ho.elim h5 fun ho ↦ hb (by omega), hx, h2⟩
  · have h1 := H.rsp
    have hrt : ¬ RtMem σ' T lines' m.dmem q := fun hx ↦ by
      rcases h.back hx with (hx | hx | ⟨i, hi, hl⟩) | ⟨r, hr', hin⟩
      · exact hr.own hx
      · exact not_none_of_some hr.map hx
      · obtain ⟨r, hr', hin⟩ := line_region hi hl
        exact hr.reg ⟨r, List.mem_append_left _ hr', hin⟩
      · exact hr.reg ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr'), hin⟩
    have n2 : (m.dmem.get? q).isSome := by
      cases e : m.dmem.get? q with
      | none => exact absurd (.inr (.inl (by rw [e]; rfl))) hrt
      | some _ => rfl
    have hp : ¬ PoolByte σ T pool wp cell sc m0 q := by
      rintro (hx | hx | ⟨i, hi, hx⟩)
      · exact hr.pool (.inl hx)
      · exact hr.pool (.inr hx)
      · obtain ⟨r, hr', hin⟩ := cell_region hi hx
        exact hr.reg ⟨r, List.mem_append_left _ hr', hin⟩
    refine ⟨n2, hp, fin n2 hp hrt hr.got, fun ho ↦ ho.elim hr.task fun ho ↦ hr.stk (H.stkR.mpr (by omega)), fun x hx hin ↦ hr.stk (H.stkR.mpr ?_), hrt⟩
    have e := H.slot_nat (A := 0) (F := F) (o := x.1) (by omega) (by omega) (by have := hfw x hx; omega)
    have := hfw x hx
    rw [inRange_iff (by rw [e]; omega), e] at hin
    omega

/-- Read-only data is only read. -/
theorem roByte_of (H : Home') (R : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (hq : InRegions ts q) : RoByte S σ T pool wp tb cell sc blocks ps m0 q := by
  obtain ⟨f1, f2, f3, f4⟩ := R.free q hq
  obtain ⟨r, hr, hin⟩ := hq
  refine ⟨mapped_in (R.map r hr) hin, fun hx ↦ ?_, gotApart_of fun l hl i hi e ↦ (R.off r hr).2 l hl i hi (e ▸ hin), f1, f2, f3, f4⟩
  have h1 := H.rsp
  exact not_both_of_apart (R.off r hr).1.2 (R.off r hr).1.1 (by unfold NoWrap; rw [H.sub le_rfl]; omega) hin hx

/-- **The runtime's and the pool's step, without the pool**: from the runtime's step where the pool's bytes and the workers' numbers are as at the start. -/
theorem dispatchRt_alone {sc' : Scratches} {e : MachineData} (hP : PoolReady σ' T pool wp cell sc' s.dmem) (hk : Kept s.dmem e.dmem) (hr : RtStep rt T sc'.tbs sc'.off σ' sc'.lines σ2 l2 e st)
    (hline : ∀ b : BitVec 64 × Nat, ∀ q, InRange b.1 b.2 q → PoolMem pool wp T s.dmem q ∨ 2 ≤ T ∧ LateMem σ' T sc'.tbs q → ∀ i < T, b ≠ lineBlock (sc'.lines i))
    (hpos : ∀ b ∈ σ'.live, 0 < b.2)
    (hsame : ∀ q, PoolMem pool wp T s.dmem q ∨ PoolFixed T wp cell q → st.dmem.get? q = s.dmem.get? q) (hid : ∀ q, IdMem T sc'.tbs q → st.dmem.get? q = s.dmem.get? q) :
    DispatchRt rt σ' σ2 pool wp cell T sc' [] l2 s st := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hr
  have hown : ∀ {q}, (e.dmem.get? q).isNone → (s.dmem.get? q).isNone := fun {q} hq ↦ by
    cases hd : s.dmem.get? q with
    | none => rfl
    | some v => exact absurd hq (not_none_of_some (hk q (by rw [hd]; rfl)))
  have rt : ∀ {q}, RtMem σ' T sc'.lines e.dmem q → RtMem σ' T sc'.lines s.dmem q := fun hq ↦ hq.imp_right fun hq ↦ hq.imp_left hown
  have hready : PoolReady σ2 T pool wp cell { sc' with lines := l2 } st.dmem := by
    refine PoolReady.carry (sc := sc') (lines' := l2) hP g7 g1.2.1 g1.2.2 g2 (fun b hb ⟨q, hq, hm⟩ ↦ g4 b hb (hline b q hq (.inl hm))) (fun i h0 hi ↦ ?_)
      (fun hT ↦ (hP.1.2.1 hT).words.keep fun q hq ↦ hsame q (.inl ⟨hT, .inl hq⟩)) (fun q hq ↦ hsame q (.inr hq)) (fun hT ↦ Woken.of_kept fun q hq ↦ hsame q (.inl ⟨hT, .inr (.inl hq)⟩))
      fun hw ↦ hw.of_same (fun hT q hq ↦ hsame q (.inl ⟨hT, .inr (.inl hq)⟩)) hid
    have hl := ((hP.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1
    have hin : InRange (σ'.thr i) threadBytes (σ'.thr i + BitVec.ofNat 64 0) := inRange_lt' (hpos _ hl)
    exact g4 _ hl (hline (σ'.thr i, threadBytes) _ hin (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hin⟩)⟩))
  refine ⟨g1, fun b hb hn _ ↦ g4 b hb fun i hi e ↦ hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩), hready, fun q hq ↦ .inl ?_, fun i hi q hq ↦ .inl (rt (g3 i hi q hq)),
    fun b hb hn q hq ↦ .inl (rt (g6 b hb hn q hq)), fun q hq ↦ ?_, g7⟩
  · exact (ProverX64V3Clmul.Runtime.poolMem_congr (fun q' hq' ↦ hsame q' (.inl ⟨hq.1, .inr (.inl hq')⟩)) q).mp hq
  · refine (rt (g5 q hq)).imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨_, ?_, hx⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- **The dispatch is over and `IN_TASK` is cleared.** -/
theorem done_clear (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (b : Begun Sr F tb m0 m s) (hF : 48 ≤ F) (hSr : Sr + F ≤ S) (hfw : ∀ x ∈ fw, x.1 + x.2 + 48 ≤ F)
    (hwr : ∀ q, w.Wr q → InRegions own q) (D : Done rt Sr F σ' T pool wp cell { sc with lines := lines' } m0 fw w m s σ2 l2 st) (hJ : ∀ q, w.J q → q ≠ tb + addrOf inTaskDtpoffLabel) (hk : Kept st.dmem st'.dmem)
    (hs : SameOutside st.dmem st'.dmem fun q ↦ q = tb + addrOf inTaskDtpoffLabel) (h0 : WordAt st'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) (hsp : rspOf st' = rspOf m0 - BitVec.ofNat 64 F) (hdf : st'.df = false) :
    Ran rt S Sr F σ T pool wp tb cell sc blocks ps m0 σ' lines' own fw w m σ2 l2 st' := by
  have h1 := H.rsp
  have hS : 48 ≤ S := by omega
  have hit := opens_off H h t hSr (q := tb + addrOf inTaskDtpoffLabel) (F := F) (.inl rfl)
  have rtm : ∀ {q}, RtMem σ' T lines' s.dmem q ↔ RtMem σ' T lines' m.dmem q := begun_rt H h t hSr b
  have pm := fun {q} ↦ begun_poolMem (q := q) H h t hSr b
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := D.rt
  have hRt : DispatchRt rt σ' σ2 pool wp cell T { sc with lines := lines' } [] l2 s st' := by
    refine D.rt.keep hk hs (fun q hq ↦ ?_) (fun l hl i hi e ↦ hit.2.2.2.1 l hl i hi (by rw [e]; exact inRange_byte)) fun q hq e ↦ hit.2.2.1 (h.pool_back (.inr (.inl (e ▸ hq))))
    subst hq
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases d7 _ hx with hx | hx | ⟨r, hr, hin⟩
      · exact hit.2.1 (.inl hx)
      · exact hit.2.1 (rtm.mp (.inr (.inl hx)))
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show r ∈ ({ sc with lines := lines' } : Scratches).blocks T from hr)
        exact hit.2.1 (.inr (.inr ⟨i, List.mem_range.mp hi, hin⟩))
    · refine hit.2.2.1 ?_
      rcases hx with (hx | hx) | hx
      · rcases d4 _ hx with hx | ⟨i, h0, hi, hx⟩
        · exact h.pool_back (.inl (.inl (.inl (pm.mp hx))))
        · exact h.pool_back (.inr (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩))
      · exact h.pool_back (.inl (.inl (.inr hx)))
      · exact h.pool_back (.inl (.inr hx))
  have hnone : ∀ {q}, (s.dmem.get? q).isNone → (m.dmem.get? q).isNone := fun {q} hq ↦ by
    cases hd : m.dmem.get? q with
    | none => rfl
    | some v => exact absurd hq (not_none_of_some (b.kept q (by rw [hd]; rfl)))
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hRt
  have hRm : DispatchRt rt σ' σ2 pool wp cell T { sc with lines := lines' } [] l2 m st' :=
    ⟨e1, e2, e3, fun q hq ↦ (e4 q hq).imp_left pm.mp, fun i hi q hq ↦ (e5 i hi q hq).imp_left rtm.mp, fun b hb hn q hq ↦ (e6 b hb hn q hq).imp_left rtm.mp, fun q hq ↦ (e7 q hq).imp_right fun hx ↦ hx.imp_left hnone, e8⟩
  have hsame : SameOutside m.dmem st'.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ w.Wr q ∨ ∃ x ∈ fw, InRange (slot m0 F x.1) x.2 q := fun q hq ↦ by
    by_cases he : q = tb + addrOf inTaskDtpoffLabel
    · subst he
      have a1 := h0.byte (i := 0) (by omega)
      have a2 := h.inTask.byte (i := 0) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at a1 a2
      rw [a1, a2]
    · exact ((hs q he).trans (D.same q hq)).trans (b.same q fun hx ↦ hx.elim he fun ho ↦ hq (.inl (.inl ((h.callee_stk H hSr).mpr ho))))
  refine ⟨?_, ?_, hsame, ?_⟩
  · refine h.dispatch H hF hSr hRm (fun q hq hm ↦ hk q (D.kept q (fun hx ↦ hq (.inl (rtm.mp hx))) (b.kept q hm))) (fun _ hb ↦ absurd hb List.not_mem_nil) hsame (fun q hq ↦ ?_) hsp hdf
      (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup h.own h.la)
    rcases hq with hq | ⟨x, hx, hq⟩
    · exact .inr (.inr (hwr q hq))
    · have hx := hfw x hx
      have e := H.slot_nat (A := 0) (F := F) (o := x.1) (by omega) (by omega) (by omega)
      rw [inRange_iff (by rw [e]; omega), e] at hq
      exact .inl ⟨H.stk.mpr (by omega), fun hp ↦ by rw [H.pushes hS] at hp; omega⟩
  · intro q hq hn
    have ho : ¬ Opens Sr F tb m0 q := fun ho ↦ not_none_of_some (opens_off H h t hSr ho).1 hn
    rw [hs q fun e ↦ ho (.inl e)]
    exact D.hole q hq (by rw [b.same q ho]; exact hn)
  · obtain ⟨d, v1, v2⟩ := D.val
    exact ⟨d, v1, fun q hq ↦ (hs q (hJ q hq)).trans (v2 q hq)⟩

end

section
variable [Host] {rt : Runtime} {S Sr Sd S1 F : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m e : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {q : BitVec 64} {ts : List (BitVec 64 × Nat)} {fw : List (Nat × Nat)} {w : Work} {C : SiteC} {k : Nat} {st : MachineState}
  {stop : MachineState → Prop} {N : Claim → Nat}

local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks ps m0
local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc

/-- The pool's bytes are none of the runtime's now. -/
theorem pool_rt (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (hq : PoolByte σ T pool wp cell sc m0 q) : ¬ RtMem σ' T lines' m.dmem q := fun hx ↦
  (h.back hx).elim (H.poolByte hq).2.1 fun ⟨r, hr, hin⟩ ↦ (H.poolByte hq).2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩

/-- A held block has no byte of read-only data. -/
theorem own_ro (h : Kept' F blocks ps m0 σ' lines' own m) (hq : InRegions own q) (h1 : (m0.dmem.get? q).isSome) (h2 : ¬ σ.own q) (h3 : ¬ InRegions (sc.regions T ++ (ps, proverStateBytes) :: blocks) q) : False := by
  obtain ⟨b, hb, hq⟩ := hq
  rcases h.own_src hb hq with (hx | hx | ⟨i, hi, hx⟩) | ⟨r, hr, hin⟩
  · exact h2 hx
  · exact not_none_of_some h1 hx
  · obtain ⟨r, hr, hin⟩ := line_region hi hx
    exact h3 ⟨r, List.mem_append_left _ hr, hin⟩
  · exact h3 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hin⟩

theorem offRt_of (h1 : ¬ RtMem σ' T lines' m.dmem q) (h2 : GotApart q 1) (h3 : ¬ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) : OffRt σ' T sc.tbs sc.off lines' q :=
  ⟨fun hx ↦ h1 (.inl hx), h2, fun i hi hx ↦ hx.elim (fun hx ↦ h3 ⟨i, hi, hx⟩) fun hx ↦ h1 (.inr (.inr ⟨i, hi, hx⟩))⟩

/-- No thread's record and no byte of the pool is in a scratch's line. -/
theorem line_ne (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) {b : BitVec 64 × Nat} (hq : InRange b.1 b.2 q) (hp : PoolByte σ T pool wp cell sc m0 q) : ∀ i < T, b ≠ lineBlock (lines' i) :=
  fun i hi he ↦ pool_rt H h hp (.inr (.inr ⟨i, hi, he ▸ hq⟩))

theorem holeUnmapped_begun (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (hSr : Sr + F ≤ S) (b : Begun Sr F tb m0 m e) (hh : HoleUnmapped m.dmem) :
    HoleUnmapped e.dmem := fun q hq ↦ by
  rw [b.same q fun ho ↦ not_none_of_some (opens_off H h t hSr ho).1 (hh q hq)]
  exact hh q hq

/-- The bytes of the tasks' writes are held. -/
theorem wr_off (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (U : JobUse S F σ T pool wp tb cell sc blocks ps own m0 fw w) (hq : w.Wr q) : ¬ scratchRet m0 S q ∧ ¬ PoolByte σ T pool wp cell sc m0 q ∧ (2 ≤ T → ¬ ThreadRo q) := by
  have ho := U.wr q hq
  obtain ⟨b, hb, hin⟩ := id ho
  refine ⟨h.own_stk H hb hin, h.own_pool H hb hin, fun h2 hx ↦ ?_⟩
  obtain ⟨-, h3, -, h5⟩ := H.threadRo h2 q hx
  exact own_ro h ho ((H.start h2).1 q (.inr hx)) h3 h5

/-- **The tasks are a job of the site.** -/
theorem work_jobAt (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (hSr : Sd + 136 + F ≤ S) {s : MachineData} (b : Begun (Sd + 136) F tb m0 m s) (hF : 48 ≤ F) (hT : 2 ≤ T)
    (R : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (hvt : (addrOf C.vt, vtableCall + 8) ∈ ts) (hOk : w.Ok cell m) (U : JobUse S F σ T pool wp tb cell sc blocks ps own m0 C.frW w) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F)
    (hhu : HoleUnmapped m.dmem) (hdata : w.job.data = slot m0 F C.env) (hvte : w.job.vtable = addrOf C.vt) (hentry : VtableSlotAt m0.dmem (addrOf C.vt) vtableCall w.job.entry)
    (htasks : w.job.tasks = (C.tkVal s (rspOf m0 - BitVec.ofNat 64 F)).toNat) (hd : DrainSpecMachine rt Sd cell sc.off) (hrun : EachCause (fun h s ↦ ∃ N, @ClaimRunAlloc h rt Sd T sc.tbs False w.job cell w.Inv w.J (loopEff w.task) w.W (fun _ ↦ w.R) N s) stop) :
    X64.DispSite.JobAt C rt (S - 8) σ' T pool wp cell { sc with lines := lines' } (atTop m0 m) (rspOf m0 - BitVec.ofNat 64 F) Sd lines' σ' w.job w.J (fun _ ↦ w.R) w.W (loopEff w.task) w.Wr stop s := by
  have hdr : drainFrame = 128 := rfl
  have h1 := H.rsp
  have eF := H.sub (n := F) (by omega)
  have hS : 48 ≤ S := by omega
  have use := fun {q} (hq : w.J q) ↦ use_byte (Sr := Sd + 136) H h hS hSr (fun x hx ↦ by have := hfw x hx; omega) U hq
  have jsame : ∀ q, w.J q → s.dmem.get? q = m.dmem.get? q := fun q hq ↦ b.same q (use hq).2.2.2.1
  have poolB : ∀ {q}, ProverAsm.Runtime.PoolBytes σ' T pool wp cell sc.tbs m.dmem q → PoolByte σ T pool wp cell sc m0 q := fun hx ↦ (h.shared_back hx).elim .inl fun hx ↦ .inr (.inl hx)
  refine ⟨hdata, hvte, ⟨R.word H h hvt (Nat.le_refl _) hentry.1, hentry.2⟩, htasks, hOk.small, fun q hq ↦ ?_, fun _ q _ hq ↦ .inl (hOk.reads q hq), fun c q _ hq ↦ hOk.writes c q hq, fun q hq ↦ ?_, fun hA hm hmap hJ ↦ ?_,
    fun D _ q n1 n2 ↦ ?_⟩
  · obtain ⟨u1, u2, u3, u4, u5, -⟩ := use hq
    exact ⟨b.kept q u1, fun hx ↦ u2 (poolB hx), u3, fun hx ↦ u4 (.inr (by omega)), fun ⟨x, hx, hin⟩ ↦ u5 x hx hin⟩
  · obtain ⟨u1, u2, u3⟩ := wr_off H h U hq
    refine ⟨fun hx ↦ u1 (H.stkR.mpr (by have := (atTop_stk H hS).mp hx; omega)), fun hx ↦ u2 (poolB hx), fun hx ↦ ?_⟩
    rcases hx with hx | hx | hx | hx
    · exact u2 (.inl (.inr (by rcases hx with hx | hx | hx; exacts [.inl hx, .inr (.inl hx), .inr (.inr (.inl hx))])))
    · exact u3 hT hx
    · have hr : InRegions ts q := ⟨_, hvt, BarFix.sub hx (Nat.le_refl _) (show vtableCall + 8 ≤ 2 ^ 32 by decide)⟩
      obtain ⟨f1, f2, -⟩ := R.free q hr
      exact own_ro h (U.wr q hq) (mapped_in (R.map _ hvt) (BarFix.sub hx (Nat.le_refl _) (show vtableCall + 8 ≤ 2 ^ 32 by decide))) f1 f2
    · exact u2 (.inl (.inr (.inr (.inr (.inr hx)))))
  · refine ClaimRunAlloc.dispatch_each hd hA hrun hOk.confined (fun c c' _ _ ha q hq ↦ hOk.apart c c' ha q hq) hJ
      (fun c d _ hag hmj ↦ hOk.inv d (fun q hq ↦ ((hag q (.inl hq)).trans (hm q (hOk.reads q hq))).trans (jsame q (hOk.reads q hq))) hmj) (fun q hq ↦ ?_) False.elim
    have := holeUnmapped_begun H h t hSr b hhu q hq
    rw [← Option.not_isSome] at this ⊢
    rwa [hmap]
  · obtain ⟨cs, -, hs⟩ := D.run
    exact (hs q fun hx ↦ n1 (hx.imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_right And.left)).trans (runClaims_same hOk cs _ n2)

/-- **The dispatch by the pool**, from `POOL`'s test to the release of the locks: a claim stops, or the tasks are done. -/
theorem site_done (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (hSr : Sd + 136 + F ≤ S) (b : Begun (Sd + 136) F tb m0 m st.data)
    (hF : F % 16 = 8) (hN : C.N ≤ F) (hkn : C.kn = []) (hT : 2 ≤ T) (R : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (hvt : (addrOf C.vt, vtableCall + 8) ∈ ts) (hOk : w.Ok cell m) (U : JobUse S F σ T pool wp tb cell sc blocks ps own m0 C.frW w)
    (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F) (hF48 : 48 ≤ F) (hhu : HoleUnmapped m.dmem) (hdata : w.job.data = slot m0 F C.env) (hvte : w.job.vtable = addrOf C.vt) (hentry : VtableSlotAt m0.dmem (addrOf C.vt) vtableCall w.job.entry)
    (htasks : w.job.tasks = (C.tkVal st.data (rspOf m0 - BitVec.ofNat 64 F)).toNat) (hd : DrainSpecMachine rt Sd cell sc.off) (hrun : EachCause (fun h s ↦ ∃ N, @ClaimRunAlloc h rt Sd T sc.tbs False w.job cell w.Inv w.J (loopEff w.task) w.W (fun _ ↦ w.R) N s) stop) (hst : StopsOk stop)
    (hbud : rt.budget ≤ Sd + drainFrame) (hpc : st.pc = Host.addrOf (k + C.start)) (hrsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨ ∃ σ2 l2, st'.pc = Host.addrOf (k + C.fin) ∧ rspOf st'.data = rspOf m0 - BitVec.ofNat 64 F ∧ st'.data.df = false ∧
      (∀ p ∈ C.regs, reg st'.data p.1 = p.2.val C.slots st.data (rspOf m0 - BitVec.ofNat 64 F) p.1) ∧
      Done rt (Sd + 136) F σ' T pool wp cell { sc with lines := lines' } m0 C.frW w m st.data σ2 l2 st'.data) st := by
  have hdr : drainFrame = 128 := rfl
  have h1 := H.rsp
  have eF := H.sub (n := F) (by omega)
  have hS : 48 ≤ S := by omega
  have hP := (begun_ready H h t hSr b).2
  have rtm := fun {q} ↦ begun_rt (q := q) H h t hSr b
  have pm := fun {q} ↦ begun_poolMem (q := q) H h t hSr b
  have hanw := (hP.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
  refine (site_run hC hp (begun_pt H h t hSr b hT hF hN (by omega) hkn R hvt) hpc hrsp hdf hbud hst (work_jobAt H h t hSr b hF48 hT R hvt hOk U hfw hhu hdata hvte hentry htasks hd hrun)).mono fun st' hr ↦
    hr.imp_right fun ⟨σ2, l2, E⟩ ↦ ⟨σ2, l2, E.pc, E.rsp, E.df, E.regs, E.dispatchRt hT hP (fun i hi q hq hx ↦ ?_) (fun i h0 hi j hj he ↦ ?_), E.kept, E.hole, fun q hq ↦ E.off q (fun hx ↦ ?_) (fun hx ↦ ?_) (fun hx ↦ ?_) (fun hx ↦ ?_)
      (fun hx ↦ hq (.inr (.inl hx))) fun hx ↦ hq (.inr (.inr hx)), ?_⟩
  · exact pool_rt H h (h.pool_back (.inl (.inl (.inl (pm.mp hx))))) (.inr (.inr ⟨i, hi, hq⟩))
  · have hl := ((hP.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).1
    have hpos := (h.la.2.2 _ hl).2.2.2.2.1
    exact line_ne H h (b := (σ'.thr i, threadBytes)) (inRange_lt' hpos) (h.pool_back (.inr (.inr ⟨hT, .inl (.inl ⟨i, h0, hi, .inl (inRange_lt' hpos)⟩)⟩))) j hj he
  · exact hq (.inl (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩))))))
  · refine hq (.inl (.inr (.inr (.inr (.inl ?_)))))
    rcases hx with hx | ⟨i, -, hi, hx⟩
    · exact .inr ⟨hT, hx⟩
    · refine .inl ⟨hT, .inr (.inl ?_)⟩
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at hx ⊢
      unfold workerBytes at h1
      bv_omega
  · exact hq (.inl (.inl ((h.callee_stk H hSr).mpr (by omega))))
  · rcases rtm.mp hx with hx | hx | ⟨i, hi, hx⟩
    · exact hq (.inl (.inr (.inl hx)))
    · exact hq (.inl (.inr (.inr (.inl hx))))
    · exact hq (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))))
  · obtain ⟨mv, m', D, d1, d2, d3⟩ := E.ends
    have use := fun {q} (hq : w.J q) ↦ use_byte (Sr := Sd + 136) H h hS hSr (fun x hx ↦ by have := hfw x hx; omega) U hq
    refine ⟨mv.dmem, fun q hq ↦ (d1 q hq).trans (b.same q (use hq).2.2.2.1), fun q hq ↦ (d3 q hq).trans ?_⟩
    obtain ⟨cs, ht, hs⟩ := D.run
    rw [hs q fun hx ↦ d2 q hq (hx.imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_right And.left), ht.runClaims_loop]
    rfl

/-- **At the entry of the trampoline**, that the function calls with all tasks. -/
structure Called (F : Nat) (m0 : MachineData) (w : Work) (e : MachineData) : Prop where
  rsp : rspOf e = rspOf m0 - BitVec.ofNat 64 (F + 8)
  rdi : reg e .rdi = w.job.data
  rsi : reg e .rsi = 0
  rdx : (reg e .rdx).toNat = w.job.tasks
  df : e.df = false

/-- **The tasks in one claim**, from the trampoline's entry to its return: the claim stops, or the tasks are done. `S1` bytes of stack for the claim. -/
theorem lone_done (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (hSr : Sr + F ≤ S) (hS1 : S1 + 776 ≤ Sr) (b : Begun Sr F tb m0 m e) (hF : F % 16 = 8) (hF48 : 48 ≤ F)
    (hOk : w.Ok cell m) (U : JobUse S F σ T pool wp tb cell sc blocks ps own m0 fw w) (hfw : ∀ x ∈ fw, x.1 + x.2 + 48 ≤ F) (hhu : HoleUnmapped m.dmem)
    (hrun : ClaimRunAlloc rt S1 1 sc.tbs False w.job cell w.Inv w.J (loopEff w.task) w.W (fun _ ↦ w.R) N stop) (L : LoneLib rt (sc.tbs 0)) (hpos : 0 < w.job.tasks) (E : Called F m0 w e) :
    Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨ st'.pc = retOf e ∧ rspOf st'.data = rspOf m0 - BitVec.ofNat 64 F ∧ st'.data.df = false ∧ (∀ g, calleeSaved g = true → reg st'.data g = reg e g) ∧
      ∃ σ2 l2, Done rt Sr F σ' T pool wp cell { sc with lines := lines' } m0 fw w m e σ2 l2 st'.data) ⟨e, w.job.entry⟩ := by
  have h1 := H.rsp
  have eF := H.sub (n := F + 8) (by omega)
  have hS : 48 ≤ S := by omega
  have hre : (rspOf e).toNat = (rspOf m0).toNat - (F + 8) := by rw [E.rsp, eF]
  obtain ⟨hrt, hP⟩ := begun_ready H h t hSr b
  have rtm := fun {q} ↦ begun_rt (q := q) H h t hSr b
  have pm := fun {q} ↦ begun_poolMem (q := q) H h t hSr b
  have h0 : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h0⟩ := hP.1.1
    exact h0
  have use := fun {q} (hq : w.J q) ↦ use_byte (Sr := Sr) H h hS hSr (fun x hx ↦ by have := hfw x hx; omega) U hq
  have jsame : ∀ q, w.J q → e.dmem.get? q = m.dmem.get? q := fun q hq ↦ b.same q (use hq).2.2.2.1
  have one : ∀ {q}, OffRt σ' T sc.tbs sc.off lines' q → OffRt σ' 1 sc.tbs sc.off lines' q := fun hx ↦ ⟨hx.1, hx.2.1, fun i hi ↦ hx.2.2 i (by omega)⟩
  have stk : ∀ {q}, scratchRet m0 S q → OffRt σ' T sc.tbs sc.off lines' q ∧ (e.dmem.get? q).isSome := fun {q} hq ↦
    ⟨offRt_of (h.stk_rt H hq) (gotApart_of fun l hl i hi e ↦ H.rt.2.2.2.2.2 l hl i hi (e ▸ hq)) fun hx ↦ (H.poolByte (.inr (.inr hx))).1 hq, b.kept q (h.stk_map H hq)⟩
  have lstk : ∀ {q}, LoneStk S1 e q → scratchRet m0 S q := fun hq ↦ H.stkR.mpr (by unfold LoneStk at hq; omega)
  have estk : ∀ {q}, scratchRet e S1 q → LoneStk S1 e q ∧ (rspOf m0).toNat - F - Sr ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - F := fun {q} hq ↦ by
    have e1 : (rspOf e - BitVec.ofNat 64 S1).toNat = (rspOf e).toNat - S1 := lone_sub (by omega)
    unfold scratchRet at hq
    rw [inRange_iff (by rw [e1]; omega), e1] at hq
    unfold LoneStk
    omega
  have fixedB : ∀ {q}, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → DispatchReads pool wp T cell m.dmem q := fun hq ↦ .inr (by
    rcases hq with (hx | hx | hx) | hx; exacts [.inl hx, .inr (.inl hx), .inr (.inr (.inl hx)), .inr (.inr (.inr hx))])
  have tls : TlsScratch σ' T sc.tbs sc.off lines' e.dmem := hP.1.2.2.2.1
  have Rm : LoneRoom rt S1 sc.tbs sc.off cell σ' lines' e := by
    refine ⟨hrt, ?_, fun i hi ↦ hP.2.1 i (by omega), by omega, by omega, fun q hq ↦ ⟨one (stk (lstk hq)).1, (stk (lstk hq)).2⟩, fun q hq ↦ ?_⟩
    · intro i hi
      obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := tls i (by omega)
      exact ⟨t1, t2, fun j hj ↦ t3 j (by omega), t4, t5, fun q hq ↦ ⟨(t6 q hq).1, (t6 q hq).2.1, fun j hj ↦ (t6 q hq).2.2 j (by omega)⟩, t7⟩
    · have hb := h.shared_back (.inl (fixedB hq))
      have hp : PoolByte σ T pool wp cell sc m0 q := hb.elim .inl fun hx ↦ .inr (.inl hx)
      refine ⟨fun hx ↦ (H.poolByte hp).1 (lstk hx), one (offRt_of (pool_rt H h hp) (H.got q hb) fun ⟨i, hi, hx⟩ ↦ ?_), ?_⟩
      · obtain ⟨r, hr, hin⟩ := cell_region hi hx
        exact (H.shared q hb).2.2 ⟨r, List.mem_append_left _ hr, hin⟩
      · rw [begun_pool H h t hSr b (.inl (.inl (fixedB hq)))]
        exact PoolReady.reads_mapped h.ready (.inl (fixedB hq))
  have hbytes := Rm.bytes (stop := stop) (job := w.job) (J := w.J) (R := fun _ ↦ w.R) (W := w.W)
    (fun q hq ↦ by
      obtain ⟨u1, u2, u3, u4, -⟩ := use hq
      refine ⟨?_, fun hx ↦ u2 (.inl (.inr (.inr (.inr (.inl ?_))))), one u3, b.kept q u1⟩
      · by_cases hs : LoneStk S1 e q
        · refine .inr ?_
          unfold LoneStk at hs
          have : ¬ _ := fun hx ↦ u4 (.inr hx)
          omega
        · exact .inl hs
      · exact hx)
    (fun _ q _ hq ↦ .inl (hOk.reads q hq))
    (fun c q _ hq ↦ by
      obtain ⟨hj, hw⟩ := hOk.writes c q hq
      obtain ⟨u1, u2, -⟩ := wr_off H h U hw
      exact ⟨hj, fun hx ↦ u1 (lstk hx), fun hx ↦ u2 ((h.shared_back (.inl (fixedB hx))).elim .inl fun hx ↦ .inr (.inl hx))⟩)
  have hst : StackOk e S1 := by
    refine ⟨by omega, by omega, fun i hi ↦ ?_⟩
    have hs : scratchRet e S1 (rspOf e - BitVec.ofNat 64 S1 + BitVec.ofNat 64 i) := inRange_lt' hi
    exact (Rm.stk _ (estk hs).1).2
  refine (ClaimRunAlloc.lone (T := T) hrun L Rm hbytes hOk.confined (fun c c' _ _ ha q hq ↦ hOk.apart c c' ha q hq)
    (fun c d _ hag hmj ↦ hOk.inv d (fun q hq ↦ (hag q (.inl hq)).trans (jsame q (hOk.reads q hq))) hmj) (holeUnmapped_begun H h t hSr b hhu) hpos
    ⟨E.rdi, by rw [E.rsi]; rfl, E.rdx, hst, by have := H.align; omega, fun _ _ hx ↦ hx.elim, hP.1.2.2.1, trivial, trivial, E.df⟩ h0 tls fun i hi _ q hq ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩).mono fun st' F' ↦
    F'.imp_right fun F' ↦ ⟨F'.pc, ?_, F'.df, F'.regs, ?_⟩
  · exact (wr_off H h U (hOk.writes _ q hx).2).2.1 (.inr (.inr ⟨i, hi, hq⟩))
  · exact (H.poolByte (.inr (.inr ⟨i, hi, hq⟩))).1 (lstk (estk hx).1)
  · rw [F'.rsp, E.rsp, show BitVec.ofNat 64 (F + 8) = BitVec.ofNat 64 F + 8#64 by rw [BitVec.ofNat_add], ← sub_sub]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨bs, σ2, l2, ⟨rfl, hval⟩, hstep, -, hhole, hkept⟩ := F'.run
  have hsame : ∀ q, ¬ w.Wr q → ¬ scratchRet e S1 q → ¬ InRange (scratchCell (sc.tbs 0) sc.off) scratchCellBytes q → ¬ RtMem σ' T lines' m.dmem q → st'.data.dmem.get? q = e.dmem.get? q := fun q n1 n2 n3 n4 ↦
    F'.same q fun hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact n1 (hOk.writes _ q hx).2
      · exact n2 hx
      · exact n3 hx
      · exact n4 (rtm.mp (hx.imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨i, Nat.lt_of_lt_of_le hi h0, hx⟩))
  have hpool : ∀ q, PoolByte σ T pool wp cell sc m0 q → ¬ InRegions (sc.regions T) q → st'.data.dmem.get? q = e.dmem.get? q := fun q hq hr ↦
    hsame q (fun hx ↦ (wr_off H h U hx).2.1 hq) (fun hx ↦ (H.poolByte hq).1 (lstk (estk hx).1)) (fun hx ↦ hr (cell_region h0 hx)) (pool_rt H h hq)
  have shared : ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ' wp T sc.tbs m.dmem q → st'.data.dmem.get? q = e.dmem.get? q := fun q hq ↦ by
    have hb := h.shared_back hq
    exact hpool q (hb.elim .inl fun hx ↦ .inr (.inl hx)) fun ⟨r, hr, hin⟩ ↦ (H.shared q hb).2.2 ⟨r, List.mem_append_left _ hr, hin⟩
  refine ⟨σ2, l2, dispatchRt_alone hP (fun _ hx ↦ hx) hstep (fun b' q hq hp ↦ line_ne H h hq (h.pool_back ?_)) (fun b' hb' ↦ (h.la.2.2 b' hb').2.2.2.2.1) (fun q hq ↦ shared q ?_) (fun q ⟨i, h0', hi, hq⟩ ↦ shared q (.inr (.inl ⟨i, hi, .inr hq⟩))),
    hkept, hhole, fun q hq ↦ hsame q (fun hx ↦ hq (.inr (.inl hx))) (fun hx ↦ hq (.inl (.inl ((h.callee_stk H hSr).mpr (estk hx).2)))) (fun hx ↦ hq (.inl (.inr (.inr (.inr (.inr (.inl ⟨0, h0, .inl hx⟩))))))) fun hx ↦ hq (.inl ?_),
    e.dmem, jsame, fun q hq ↦ ?_⟩
  · exact hp.elim (fun hp ↦ .inl (.inl (.inl (pm.mp hp)))) fun hp ↦ .inr (.inr hp)
  · rcases hq with hq | hq | hq | ⟨h2, hq⟩
    · exact .inl (.inl (pm.mp hq))
    · exact .inl (fixedB (.inl hq))
    · exact .inl (fixedB (.inr hq))
    · refine .inl (.inl ⟨h2, .inr (.inl ?_)⟩)
      unfold InRange at hq ⊢
      exact Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ h0)
  · rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))
  · by_cases hw : w.W ⟨0, w.job.tasks, 0⟩ q
    · exact hval q hw
    · refine Eq.trans ?_ (hOk.confined.1 w.all e.dmem q hw).symm
      obtain ⟨u1, u2, u3, u4, -, u6⟩ := use hq
      refine F'.same q fun hx ↦ ?_
      rcases hx with hx | hx | hx | hx
      · exact hw hx
      · exact u4 (.inr (estk hx).2)
      · exact u2 (.inr (.inr ⟨0, h0, hx⟩))
      · exact u6 (rtm.mp (hx.imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨i, Nat.lt_of_lt_of_le hi h0, hx⟩))

end

end

#guard_axioms site_done
#guard_axioms lone_done
#guard_axioms done_clear

end ProverAsm.Bus.X64.Balance.Leaves
