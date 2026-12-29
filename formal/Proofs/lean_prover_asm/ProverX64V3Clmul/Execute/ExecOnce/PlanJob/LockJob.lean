module

public import ProverAsm.Runtime.X64.DispSite.Open
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Lock
import ProverX64V3Clmul.Execute.ExecOnce.Below
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `Plan::new`'s job at the dispatch's lock

- `Kept0`: a byte of the walk's (a block of its own, an area of the caller's) is off all that the head writes:
`quiet_byte`;
- `eo_agree`: the memory at the lock agrees with 244's on what the job reads;
- `lock_plan`: the job at the site (`PlanAt`);
- **`plan_lock`**: from the lock to the clear of `IN_TASK` (378), or to a stop.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.DispSite
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (initKr eoVt)

public section

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off T : Nat} {σs : RtState} {ms : MachineData}
    {r r1 : RtState}
  {H H1 M Hq : BitVec 64 → Prop} {d d1 s : MachineData} {t : Option GPowHdr} {p wp : BitVec 64} {sc : Scratches}
      {q : BitVec 64} {L : List Region}

/-! ## The walk's bytes -/

/-- **A byte of data memory that is neither the runtime's nor shared nor on the stack** has its value at the lock, and
is still such a byte. -/
theorem quiet_byte (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H d.dmem) (E : Entered rt c tb off
    (readyVocab tb cell off σs ms) r H d r1 H1 d1 T)
    (h : HeadS c tb d1 s) (h1 : (d.dmem.get? q).isSome) (h2 : ¬ r.own q) (h3 : ¬ H q) (h4 : ¬ OnStk c q) :
    s.dmem.get? q = d.dmem.get? q ∧ (s.dmem.get? q).isSome ∧ ¬ r1.own q ∧ ¬ H1 q := by
  obtain ⟨M, t, hv, hm⟩ := vocab_iff.1 R.sh
  have ob : ∀ {o : Obj}, o ∈ setupObjs → ¬ InRange (o.at tb).1 (o.at tb).2 q := fun ho hq ↦
      h3 ((hm q).2 (.inl (obj_held hv R.img.loader.scratch ho hq)))
  obtain ⟨a1, a2, a3, -⟩ := E.mv.stay h1 h2 fun _ hf ↦ hf.elim
  have a3 := a3 fun hx ↦ hx.elim h4 fun ⟨o, ho, hq⟩ ↦ ob ho hq
  have e := (h.same q h4 fun e ↦ ob inTask_obj (e ▸ ProverAsm.Runtime.inRange_self Nat.one_pos)).trans a3
  refine ⟨e, by rw [e]; exact h1, a2, fun hq ↦ ?_⟩
  rcases E.grow q hq with hq | hq | hq | ⟨_, hf, -⟩
  · exact h3 hq
  · exact h2 hq
  · exact isNone_absurd h1 hq
  · exact hf

/-- A byte of one of the walk's blocks. -/
theorem block_free (he : Entry c) (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) L d) {b : Region}
    (hb : b ∈ L) (hq : InRange b.1 b.2 q) :
    (d.dmem.get? q).isSome ∧ ¬ r.own q ∧ ¬ H q ∧ ¬ OnStk c q ∧ GotApart q 1 := by
  obtain ⟨-, hla, hg⟩ := hrt.at'
  have hl := (hrt.live b).2 (.inl hb)
  have hgot := (hg.2.1 b hl).at_byte hq
  obtain ⟨i, hi, rfl⟩ := range_exists hq
  have ho := hla.1 b hl i hi
  exact ⟨(hla.2.2 b hl).1 i hi, fun hx ↦ ho (.inl hx), fun hx ↦ ho (.inr (.inl (.inl (hHq _ hx)))),
      he.ok.not_scratchRet_of_heapish (hrt.heapish hb i hi), hgot⟩

/-- The call's stack does not wrap around. -/
theorem stk_nw (he : Entry c) : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 2896)) (c.S + 2896 + 8) := by
  obtain ⟨-, h2, h3⟩ := base_nums he
  exact below_nw h2 h3

/-- A byte of an area of the caller's. -/
theorem area_free (he : Entry c) (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) L d) (hk : c.fr.Keeps d)
    {a : BitVec 64} {n : Nat} (ha : c.fr.Area a n) (hq : InRange a n q) :
    (d.dmem.get? q).isSome ∧ ¬ r.own q ∧ ¬ H q ∧ ¬ OnStk c q := by
  have hh := area_heapish he ha hq
  refine ⟨BarFix.mapped (ha.mapped hk) hq, fun hx ↦ hh (view_heap hHq hrt hk (.inl hx)), fun hx ↦
      hh (view_heap hHq hrt hk (.inr (.inl hx))), fun hx ↦ ?_⟩
  exact not_both_of_apart ha.2.2.1 (stk_nw he) ha.2.1 hx hq

/-- A byte that is not on the stack is off what the site writes on the stack. -/
theorem offstk_site (he : Entry c) {Sd : Nat} (hSd : Sd + drainFrame ≤ c.S) (h : ¬ OnStk c q) :
    ¬ ((siteF c).toNat - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < (siteF c).toNat) ∧ ¬ FrW site (siteF c) q := by
  obtain ⟨n1, n2, n3⟩ := siteF_nums he
  have hF : frameSize = 2896 := rfl
  refine ⟨fun hx ↦ h ((onStk_iff he).2 (by omega)), fun ⟨w, hw, hx⟩ ↦ h ((onStk_iff he).2 ?_)⟩
  have hb : w.1 + w.2 ≤ 40 := (show ∀ w ∈ site.frW, w.1 + w.2 ≤ 40 by decide) w hw
  have e : (siteF c + BitVec.ofNat 64 w.1).toNat = (siteF c).toNat + w.1 := toNat_add_ofNat _ _ (by omega)
  rw [Sym.inRange_iff (by rw [e]; omega), e] at hx
  omega

end

/-! ## The job -/

section
variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
    {N : Nat} {tb cell : BitVec 64} {off T n : Nat}
  {σs : RtState} {ms : MachineData} {r r1 : RtState} {H H1 M Hq : BitVec 64 → Prop} {g : Nat → BitVec 64}
      {st s : MachineState} {d1 : MachineData} {t : Option GPowHdr}
  {p wp : BitVec 64} {sc : Scratches} {bl : List Region} {hp : Nat → BitVec 64}

/-- **What the job reads is at the lock as at 244.** -/
theorem eo_agree (he : Entry c) (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem)
    (E : Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T) (h : HeadS c tb d1 s.data)
    (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data) :
    EoAgree c (eoBlks g hs bl) st.data.dmem s.data.dmem where
  frame o h1 h2 := (h.frame o h1 (by show o < 2896 + 8; omega)).trans (E.frame o h1 (by show o < 2896 + 8; omega))
  block b hb q hq := by
    obtain ⟨a1, a2, a3, a4, -⟩ := block_free he hHq hrt hb hq
    exact (quiet_byte R E h a1 a2 a3 a4).1
  area a n ha q hq := by
    obtain ⟨a1, a2, a3, a4⟩ := area_free he hHq hrt hk ha hq
    exact (quiet_byte R E h a1 a2 a3 a4).1

/-- **The job at the site.** -/
theorem lock_plan (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (E : Entered rt c tb off
    (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T)
    (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data)
    (hH : EoHints c nc hs ctrl N hp) (hG : EoGot c nc hs hp) (hro : EoPlanRo c)
    (hvt : EoVt c) {Sd : Nat} (hSd : Sd + drainFrame ≤ c.S) (A : AtLock k c tb cell off σs ms n T r1 H1 d1 p wp sc M t
    s) :
    PlanAt (c.S + frameSize) r1 T p wp cell sc (entAt c s.data.dmem) (siteF c) Sd sc.lines r1 (eoPlan c g hs.length)
        (eoLists nc hs) hp s.data := by
  have h := A.st
  have R1 := E.real
  obtain ⟨hmem, hrd⟩ := env_mem he he2 hA hrt hH hG hro (eo_agree he R E h hHq hrt hk)
  obtain ⟨n1, n2, n3⟩ := siteF_nums he
  have hF : frameSize = 2896 := rfl
  have K := h.img R1
  have byte := fun {q : BitVec 64} ↦ lock_byte (q := q) (Sd := Sd) R1 A.voc A.mem A.names h A.T2
  -- a byte of one of the walk's blocks
  have blk : ∀ {b : Region}, b ∈ eoBlks g hs bl → ∀ q, InRange b.1 b.2 q → JobByte site r1 T p wp cell sc
      (entAt c s.data.dmem) (siteF c) Sd sc.lines r1 s.data q ∧ ¬ OnStk c q ∧ ¬ H1 q :=
    fun hb q hq ↦ by
      obtain ⟨a1, a2, a3, a4, a5⟩ := block_free he hHq hrt hb hq
      obtain ⟨-, b2, b3, b4⟩ := quiet_byte R E h a1 a2 a3 a4
      obtain ⟨o1, o2⟩ := offstk_site he hSd a4
      exact ⟨byte b2 b3 b4 a5 o1 o2, a4, b4⟩
  refine ⟨hmem, K.hole, ?_, ?_, ⟨K.file.slot (eoVt, vtableCall, closLabel) (by decide +kernel), hvt.1.2⟩, fun q hq ↦
      ?_, fun q hq ↦ ?_⟩
  · show c.fr.base + 600#64 = c.fr.base + 8#64 + 592#64
    rw [BitVec.add_assoc]
    rfl
  · have hP : PTls c nc hs ctrl N tb g st.data := hA.p
    have hl := he2.hLt
    have e : reg s.data .rbx = BitVec.ofNat 64 ((hs.length + 1023) / 1024) := by
      refine (h.regs .rbx (by simp [initKr])).trans ?_
      show d1.regs.get64 .rbx = _
      rw [E.regs, hA.m.regs .rbx (.var 49) rfl]
      exact hP.g49
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show (hs.length + 1023) / 1024 = (hs.length + 1024 - 1) / 1024
    rfl
  · rcases hrd q hq with ⟨o, h1, h2, rfl⟩ | hq | ⟨a, n, ha, hg, hq⟩
    · have hs : OnStk c (c.fr.base + BitVec.ofNat 64 o) :=
        he.ok.frame_scratch (ProverAsm.Runtime.inRange_add (show o < frameSize + 8 by omega))
      obtain ⟨a1, a2, a3, a4⟩ := R1.stk _ hs
      obtain ⟨b1, -, -⟩ := base_nums he
      have e : (c.fr.base + BitVec.ofNat 64 o).toNat = (rspOf c.m0).toNat - 2896 + o :=
          by rw [toNat_add_ofNat _ _ (by omega), b1]
      refine byte (h.kept _ a1) a2 a3 a4 (by rw [e, n1]; omega) fun ⟨w, hw, hx⟩ ↦ ?_
      have hb : w.1 + w.2 ≤ 40 := (show ∀ w ∈ site.frW, w.1 + w.2 ≤ 40 by decide) w hw
      have e2 : (siteF c + BitVec.ofNat 64 w.1).toNat = (siteF c).toNat + w.1 := toNat_add_ofNat _ _ (by omega)
      rw [Sym.inRange_iff (by rw [e2]; omega), e2, e] at hx
      omega
    · exact (blk (mem_evBlk (pos_of_in hq)) q hq).1
    · obtain ⟨a1, a2, a3, a4⟩ := area_free he hHq hrt hk ha hq
      obtain ⟨-, b2, b3, b4⟩ := quiet_byte R E h a1 a2 a3 a4
      obtain ⟨o1, o2⟩ := offstk_site he hSd a4
      exact byte b2 b3 b4 (hg.at_byte hq) o1 o2
  · have hin := slot_in hq
    have hb : (g 48, 56 * eoTasks hs) ∈ eoBlks g hs bl := mem_chBlk (pos_of_in hin)
    obtain ⟨a1, a2, a3⟩ := blk hb q hin
    have ob : ∀ {o : Obj}, o ∈ setupObjs → ¬ InRange (o.at tb).1 (o.at tb).2 q := fun ho hx ↦
        a3 ((A.mem q).2 (.inl (obj_held A.voc R1.img.loader.scratch ho hx)))
    refine ⟨a1, a2, fun hx ↦ ?_⟩
    rcases hx with (hx | hx | hx) | hx | hx | hx
    · exact ob topology_obj (Nat.lt_of_lt_of_le hx (show topoBytes ≤ 24 by decide))
    · exact ob pool_obj (Nat.lt_of_lt_of_le hx (show poolStaticBytes ≤ 16 by decide))
    · exact ob worker_obj (show InRange (tb + addrOf workerIdDtpoffLabel) 8 q from A.voc.cellEq ▸ hx)
    · obtain ⟨f, hf, hx⟩ := K.threadRo hx
      have hl : (g 48, 56 * eoTasks hs) ∈ r.live := (mem_view.1 ((hrt.live _).2 (.inl hb))).1
      exact ((K.image f (fixed_region hf)).2 q hx).2 _ (E.mv.live _ hl id) hin
    · obtain ⟨i, hi, rfl⟩ := range_exists hin
      exact area_heapish he hvt.2 hx (hrt.heapish hb i hi)
    · exact ob panic_obj hx

/-- **`Plan::new`'s dispatch from its lock to the clear of `IN_TASK`**, or to a stop of the claims. -/
theorem plan_lock (hp' : NativeRustcX64.Placed site.code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (E : Entered rt c tb off
    (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T)
    (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data)
    (hH : EoHints c nc hs ctrl N hp) (hG : EoGot c nc hs hp) (hro : EoPlanRo c)
    (hvt : EoVt c) {Sd : Nat} (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget ≤ Sd + drainFrame) {stop : MachineState →
    Prop} (hst : StopsOk stop)
    (hd : DrainSpecMachine rt Sd cell off) (hcl : ∀ tb', ClosFn rt Sd tb' stop) (A : AtLock k c tb cell off σs ms n T r1
    H1 d1 p wp sc M t s) :
    Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨ ∃ σ1 l1, SiteTo site k rt T p wp cell sc (siteF c) Sd sc.lines r1
      (planJ s.data.dmem (eoPlan c g hs.length) (eoLists nc hs) hp)
      (fun _ d σ' l' ↦ PlanEnd s.data.dmem (eoPlan c g hs.length) (eoLists nc hs) hp T r1 sc.lines d σ' l')
          ((eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks)
      s.data σ1 l1 st') s :=
  plan_site hp' (lock_pt he A.st E.real A.voc A.mem A.names A.T2 hSd fun q hq hx ↦ area_heapish he hvt.2 hq
      (E.heap hHq hrt hk (.inl hx))) A.pc A.st.rsp A.st.df hbud hst
    (lock_plan he he2 hA R E hHq hrt hk hH hG hro hvt hSd A) (by rw [A.names.2.1]; exact hd) fun _ _ ↦ hcl _

end

end

#guard_axioms plan_lock

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
