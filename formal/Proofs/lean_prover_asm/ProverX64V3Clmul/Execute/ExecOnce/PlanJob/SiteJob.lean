module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Job
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.SiteCode
public import ProverAsm.Runtime.X64.DispSite.End
import ProverAsm.Runtime.Order
import ProverAsm.Runtime.EndState
import ProverAsm.Heavy

/-!
# `Plan::new`'s dispatch in `execute_once` (x86-64): the job at the site

- `PlanEnd`: what the job leaves: each task's part in its slot, and the parts' blocks, live, each once, none a worker's lines; no other new block.
- `PlanAt`: the job at the site before the publication. `PlanAt.jobTo`: it is a job of the site (`DispSite.JobTo`), from the pool's contract and the
  closure's.
- `plan_site`: **the dispatch**, from the lock (`262`) to the clear of `IN_TASK` (`378`), or to a stop.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.DispSite
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (RHint numberTask)

@[expose] public section

/-- `Plan::new`'s closure's entry. -/
def closLabel : Label := ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel

/-- **The parts' blocks `bs`**, handed out between the runtime's states `σ` and `σ'`: live, each once, none of a worker's lines; no other block is new. -/
structure NewBlks (T : Nat) (σ : RtState) (l : Nat → BitVec 64 × Nat) (σ' : RtState) (l' : Nat → BitVec 64 × Nat) (bs : List Region) : Prop where
  nodup : bs.Nodup
  live : ∀ b ∈ bs, b ∈ σ'.live ∧ (∀ w < T, b ∉ lineTok (l' w)) ∧ (b ∉ σ.live ∨ ∃ w < T, b ∈ lineTok (l w))
  only : NewLiveIn σ σ' T l l' bs

/-- **What the job leaves** in memory `d`, its lists read in `d0`: every task's part in its slot, and the parts' blocks (`NewBlks`). -/
def PlanEnd (d0 : DataMem) (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (T : Nat) (σ : RtState) (l : Nat → BitVec 64 × Nat)
    (d : DataMem) (σ' : RtState) (l' : Nat → BitVec 64 × Nat) : Prop :=
  ∃ hs bs, bs.Perm (prevBlocks hs 0 e.tasks) ∧ NewBlks T σ l σ' l' bs ∧
    ∀ t < e.tasks, PartIn (HintNames d0 ls hp) d (e.slot t) (hs t) (numberTask (taskHints ls t))

section
variable [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (mE : MachineData)
  (F : BitVec 64) (Sd : Nat) (l : Nat → BitVec 64 × Nat) (σ : RtState)

/-- **The job at the site**, in the state `s` before the publication: the memory that the claims read (`PlanMem`), no
byte in the address hole, the environment in the frame at
`592(%rsp)`, the tasks' count in RBX, the closure in the vtable; the claims' bytes are ones that a job may use, those of the slots only the job's. -/
structure PlanAt (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (s : MachineData) : Prop where
  mem : PlanMem s.dmem e ls hp
  hole : HoleUnmapped s.dmem
  env : e.env = F + 592#64
  cnt : (reg s .rbx).toNat = e.tasks
  vt : VtableSlotAt mE.dmem (addrOf Disp.eoVt) vtableCall (Kraken.label! closLabel)
  rd : ∀ q, JobRd s.dmem e ls hp q → JobByte site σ0 T pool wp cell sc mE F Sd l σ s q
  wr : ∀ q, e.Slots 0 e.tasks q → JobByte site σ0 T pool wp cell sc mE F Sd l σ s q ∧ ¬ scratchRet mE S q ∧ ¬ ReadOnly cell Disp.eoVt q

/-- The job. -/
def planJob (e : PlanEnv) : Job := ⟨e.env, addrOf Disp.eoVt, e.tasks, Kraken.label! closLabel⟩

/-- Its bytes. -/
def planJ (d : DataMem) (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  JobRd d e ls hp q ∨ e.Slots 0 e.tasks q

end

end

public section

/-! ## The blocks -/

/-- The claims of a tiling are distinct. -/
theorem tiles_nodup {T : Nat} : ∀ {a n : Nat} {cs : List Claim}, Tiles T a n cs → cs.Nodup
  | _, _, [], _ => .nil
  | _, _, k :: cs, ⟨h1, h2, _, _, h4⟩ => List.nodup_cons.mpr ⟨fun h ↦ by have := h4.start_le k h; omega, tiles_nodup h4⟩

/-- A tiling's claim is a claim of the dispatch. -/
theorem tiles_of {T : Nat} : ∀ {a n : Nat} {cs : List Claim}, Tiles T a n cs → ∀ c ∈ cs, ClaimOf T n c
  | _, _, k :: cs, ⟨h1, h2, h3, h4, h5⟩, c, hc => (List.mem_cons.mp hc).elim (fun h ↦ by subst h; exact ⟨by omega, h3, h4⟩) fun h ↦ tiles_of h5 c h

/-- Blocks that are apart and not empty are distinct. -/
theorem nodup_of_apart {bs : List Region} (h : bs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hp : ∀ b ∈ bs, 0 < b.2 ∧ NoWrap b.1 b.2) : bs.Nodup := by
  refine List.Pairwise.imp_of_mem (R := fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (fun {b b'} hb _ ha he ↦ ?_) h
  subst he
  obtain ⟨h1, h2⟩ := hp b hb
  exact not_both_of_apart ha h2 h2 (show InRange b.1 b.2 b.1 by unfold InRange; rw [BitVec.sub_self]; exact h1)
    (show InRange b.1 b.2 b.1 by unfold InRange; rw [BitVec.sub_self]; exact h1)

/-- **All the claims' blocks are distinct.** -/
theorem blocks_nodup {gs : Claim → List Region} : ∀ {cs : List Claim}, cs.Nodup → (∀ c ∈ cs, (gs c).Nodup) →
    (∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → ∀ b ∈ gs c, b ∉ gs c') → (cs.flatMap gs).Nodup
  | [], _, _, _ => .nil
  | k :: cs, h, h1, h2 => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨h1 k List.mem_cons_self, blocks_nodup n2 (fun c hc ↦ h1 c (List.mem_cons_of_mem _ hc))
      fun c hc c' hc' ↦ h2 c (List.mem_cons_of_mem _ hc) c' (List.mem_cons_of_mem _ hc'), fun b hb b' hb' he ↦ ?_⟩
    subst he
    obtain ⟨c, hc, hb'⟩ := List.mem_flatMap.mp hb'
    exact h2 k List.mem_cons_self c (List.mem_cons_of_mem _ hc) (fun he ↦ n1 (he ▸ hc)) b hb hb'

/-! ## The dispatch -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec 64} {sc : Scratches} {mE : MachineData}
  {l : Nat → BitVec 64 × Nat} {s : MachineData} {e : PlanEnv} {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64} {stop : MachineState → Prop}

/-- **What the pool's contract leaves of the job** is a job's end at a site. -/
theorem plan_end (hM : PlanMem s.dmem e ls hp) {m : MachineData} (hwp : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp)
    {slot priv : BitVec 64 → Prop} {γ : Ghost} {d : DataMem}
    (h : LocalReal (dispOf rt Sd T sc.tbs sc.off (planJob e) cell σ l 0 m slot priv stop (fun _ ↦ 0) m.dmem) False (fun c ↦ e.Slots c.start c.stop)
      (PartsOf s.dmem e ls hp) γ d) :
    (∃ σ' l', JobEnd rt T wp sc Sd l σ (e.Slots 0 e.tasks) (fun _ d σ' l' ↦ PlanEnd s.dmem e ls hp T σ l d σ' l') m d σ' l') ∧
      Woken T wp σ.thr m.dmem d ∧ (WorkerIdsSet T wp sc.tbs m.dmem → WorkerIdsSet T wp sc.tbs d) := by
  subst hwp
  obtain ⟨⟨cs, gs, l', ht, hQ, hdis, hU, hst, hnew, hhole, hkept, -, hso⟩, hw, hid⟩ := h
  obtain ⟨hl1, hl2⟩ := hU id
  have hcof : ∀ c ∈ cs, ClaimOf T e.tasks c := fun c hc ↦ tiles_of ht c hc
  refine ⟨⟨γ.rt, l', hst, hhole, hkept, fun q hq hn ↦ ?_, ?_⟩, hw, hid⟩
  · by_cases hs : ∃ w < T, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q
    · obtain ⟨w, hw, hs⟩ := hs
      exact hl2 w hw q hs
    · refine hso q ?_
      rintro ((hx | hx | hx | hx) | hx | hx | ⟨c, hc, hx⟩)
      · exact hq (.inl hx)
      · exact hq (.inr (.inl (.inl hx)))
      · exact hq (.inr (.inl (.inr hx)))
      · exact hq (.inr (.inr (.inl hx)))
      · exact hq (.inr (.inr (.inr hx)))
      · exact hs hx
      · exact hn (slots_sub hM.slotsNW (Nat.le_of_lt (hcof c hc).1) (hcof c hc).2.1 hx)
  · obtain ⟨hs, hp, hpt⟩ := parts_all (Nat.zero_le _) ht fun c hc ↦ (hQ c hc).1
    refine ⟨hs, cs.flatMap gs, hp, ⟨blocks_nodup (tiles_nodup ht) (fun c hc ↦ ?_) hdis, fun b hb ↦ ?_, hnew⟩, fun t ht ↦ hpt t (Nat.zero_le _) ht⟩
    · obtain ⟨-, -, h2, h3, -⟩ := (hQ c hc).1
      exact nodup_of_apart h3 fun b hb ↦ ⟨(h2 b hb).2.1, (h2 b hb).2.2.2.1⟩
    · obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb
      exact (hQ c hc).2 b hb

/-- **`Plan::new`'s job at the site.** -/
theorem PlanAt.jobTo (h : PlanAt S σ0 T pool wp cell sc mE F Sd l σ e ls hp s) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hcl : ∀ w, ClosFns rt Sd (sc.tbs w) stop) :
    JobTo site rt S σ0 T pool wp cell sc mE F Sd l σ (planJob e) (planJ s.dmem e ls hp) (fun _ ↦ JobRd s.dmem e ls hp) (fun c ↦ e.Slots c.start c.stop)
      (fun _ d σ' l' ↦ PlanEnd s.dmem e ls hp T σ l d σ' l') (e.Slots 0 e.tasks) stop s := by
  have hW : ∀ c q, ClaimOf T e.tasks c → e.Slots c.start c.stop q → e.Slots 0 e.tasks q := fun c q hc ↦ slots_sub h.mem.slotsNW (Nat.le_of_lt hc.1) hc.2.1
  refine
    { data := h.env
      vtable := rfl
      entry := h.vt
      tasks := h.cnt.symm
      small := ?_
      byte := fun q hq ↦ hq.elim (h.rd q) fun hq ↦ (h.wr q hq).1
      reads := fun _ q _ hq ↦ .inl (.inl hq)
      writes := fun c q hc hq ↦ ⟨.inr (hW c q hc hq), hW c q hc hq⟩
      wr := fun q hq ↦ ⟨(h.wr q hq).2.1, (h.wr q hq).1.pool, (h.wr q hq).2.2⟩
      run := fun {o m slot out J₀ I} hA hm hmap hJ ↦ ?_ }
  · have h1 := h.mem.lists.2.1
    have h2 : e.tasks = (e.n + 1024 - 1) / 1024 := rfl
    unfold NoWrap at h1
    show e.tasks < _
    omega
  · have hrun := fun short ↦ @plan_claims (Host.because short)
    have hca : ∀ st, allocN _ st → stop st := (hcl 0).1
    refine (ClaimRunSlots.dispatch hd hA (ids := False) (orCause_ok allocN_ok hA.stops) (fun short c hc m' ks h1 h2 h3 h4 hh h5 ↦
      hrun short (T := T) (tbs := sc.tbs) (job := planJob e) (cell := cell) (J := planJ s.dmem e ls hp) (h.mem.because short) (fun w _ ↦ (hcl w).2 short) rfl rfl rfl (fun _ h ↦ h) c hc m' ks h1 h2 h3 h4 hh fun q hq ↦
      (h5 q hq).trans (hm q (hq.1.imp_right (hW c q hc)))) (plan_use h.mem rfl _) hJ (fun q hq ↦ ?hole) (fun hx ↦ False.elim hx)).mono fun st hx ↦ hx.imp (fun h ↦ h.stop allocN_here (hca _)) fun ⟨a, b, w, γ, hγ⟩ ↦ ?done
    case done =>
      obtain ⟨-, -, -, -, -, hγ⟩ := hγ.out
      obtain ⟨h1, h2⟩ := plan_end h.mem (there_wp hA.there) hγ
      exact ⟨a, b, w, h1, h2⟩
    case hole =>
      rw [← Option.not_isSome, hmap q, Option.not_isSome]
      exact h.hole q hq

/-- **`Plan::new`'s dispatch**, from the lock to the clear of `IN_TASK`, or to a stop of the job's claims. -/
theorem plan_site (hp' : NativeRustcX64.Placed site.code k) {s : MachineState} (P : Pt site rt S σ0 T pool wp cell sc mE F Sd l σ s.data)
    (hpc : s.pc = Host.addrOf (k + 262)) (hrsp : rspOf s.data = F) (hdf : s.data.df = false) (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk stop)
    (h : PlanAt S σ0 T pool wp cell sc mE F Sd l σ e ls hp s.data) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hcl : ∀ w, ClosFns rt Sd (sc.tbs w) stop) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ ∃ σ1 l1, SiteTo site k rt T pool wp cell sc F Sd l σ (planJ s.data.dmem e ls hp)
      (fun _ d σ' l' ↦ PlanEnd s.data.dmem e ls hp T σ l d σ' l') (e.Slots 0 e.tasks) s.data σ1 l1 st) s :=
  site_to site_ok hp' P hpc hrsp hdf hbud hst (h.jobTo hd hcl)

/-- **The dispatch where no request is refused.** Each claim allocates a block for each of its tasks and may stop at a failed allocation, with its cause. Where the cause is false the dispatch has no stop and comes to its end. -/
theorem plan_site_got (hp' : NativeRustcX64.Placed site.code k) {s : MachineState} (P : Pt site rt S σ0 T pool wp cell sc mE F Sd l σ s.data)
    (hpc : s.pc = Host.addrOf (k + 262)) (hrsp : rspOf s.data = F) (hdf : s.data.df = false) (hbud : rt.budget ≤ Sd + drainFrame)
    (h : PlanAt S σ0 T pool wp cell sc mE F Sd l σ e ls hp s.data) (hd : DrainSpecMachine rt Sd cell sc.off) (hcl : ∀ w, ClosFns rt Sd (sc.tbs w) Runtime.AllocAbort) (hn : ¬ Host.refuses) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ σ1 l1, SiteTo site k rt T pool wp cell sc F Sd l σ (planJ s.data.dmem e ls hp)
      (fun _ d σ' l' ↦ PlanEnd s.data.dmem e ls hp T σ l d σ' l') (e.Slots 0 e.tasks) s.data σ1 l1 st) s :=
  (plan_site hp' P hpc hrsp hdf hbud ⟨fun _ h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1, .inl fun _ h ↦ h.2.1⟩ h hd hcl).mono fun _ h ↦ h.resolve_left fun h ↦ hn h.2.2

end

end

#guard_axioms plan_site
#guard_axioms plan_site_got

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
