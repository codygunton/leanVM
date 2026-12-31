module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverX64V3Clmul.Execute.ExecOnce.SegCall1229
public import ProverX64V3Clmul.Execute.ExecOnce.PartsRun
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Dispatch
import ProverX64V3Clmul.Execute.ExecOnce.CallState
import ProverX64V3Clmul.Execute.ExecOnce.PartsLen
import ProverX64V3Clmul.Execute.ExecOnce.ListsFrom
import ProverX64V3Clmul.Execute.ExecOnce.PlanFold
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from `Plan::new`'s dispatch (381) to the interpreter's call

- `OnceLib`: the contracts that the code between the dispatch and the call uses, at the call's runtime and stack;
- `seedState`: the walk's state at the call, from the program, the witness and the public input;
- `AtCalls`: the machine is at the call of `segments::run` (1229) or, with the flag clear, of `walk::<Mem>` (1249), and
  the callee's precondition holds there for each real runtime behind the walk's;
- `calls_of_381`: from 381 to `AtCalls`, or to an allocation failure.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt)
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr GPowNewAllocSpec gpowNewFrame)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr EoDone)
open LeanVM.Parameters (E)

@[expose] public section

/-- **The contracts of the callees between the dispatch and the interpreter's call.** -/
structure OnceLib [Host] (rt : Runtime) (S : Nat) : Prop where
  rehash : StrRehashSpec rt S
  bcmp : BcmpSpecDf S
  streams : GrowOneSpecForAlloc blockGrowOneSym 40 8 rt S
  pops : GrowOneSpecForAlloc usizeGrowOneSym 8 8 rt S
  free : FreeSpec rt S
  malloc : MallocSpec rt S
  calloc : CallocSpec rt S
  memcpy : MemcpySpec rt S
  new : ∃ Sg, Sg + gpowNewFrame = S ∧ GPowNewAllocSpec rt Sg
  grow : ∃ Sm, Sm + Grow.growFrame = S ∧ Grow.GrowHoleAbortSpec rt Sm

/-- **The walk's state at the call**: the memory with the public input `v0`, `v1`, the run at the start of the main
frame `mf` with the plan's streams, no Keccak step. -/
def seedState (cp : Compiled) (wit : List (String × List (List E))) (mf : Nat) (v0 v1 : E) :
    WalkState ProverAsm.Model.Hints.GPow :=
  (pubMem (max (cp.prog.size + 2) mf) (max mf 2) v0 v1, (⟨0, 0, mf, 0, (planNew cp wit).1.streams, fun _ ↦ 0⟩, #[]))

/-- **At the interpreter's call**, the return address after it. `pb`: the plan's buffers; `σ'`, `bl`: the walk's runtime
and the blocks that the callee owns; the walk's state behind the call (`CallBack`), for the caller's `Vec` `hk`. For each real runtime `r` behind `σ'` (`RtOpen`) and each environment of the pool
(`PoolIn`) the callee's precondition holds. Few of the shared reads are enough, for an entry with few bytes (`EntryTight`). -/
def AtCalls [WalkMem.SitesLaw] [Host] (k : Nat) (c : Call) (cp : Compiled) (wit : List (String × List (List E))) (wb : List Region)
    (pr : LeanVM.Semantics.LeanIsaProgram) (v0 v1 : E) (seg : Bool) (st : MachineState) : Prop :=
  ∃ (d0 : MachineData) (pb : List Region) (σ' : RtState) (bl : List Region),
    SegIn c d0 st.data ∧ RtPre c.rt c.S σ' st.data ∧ CallKeep c wb pb σ' st.data ∧ (∀ a, WalkW st.data bl a → ¬ σ'.own a) ∧
    (∀ b ∈ pb, b ∈ σ'.live ∧ b ∉ bl) ∧
    (∃ hk, VecHdrAt c.m0.dmem c.vec hk 0 ∧ CallBack k c hk seg σ' bl st.data) ∧
    if seg then
      (st.pc = Kraken.label! segRunLabel ∧ retOf st.data = Host.addrOf (k + 1230)) ∧
        (∀ {rt : Runtime} {S threads : Nat} {r : RtState} {tb : Option GPowHdr} {Ev : DispatchEnv},
          S + segRunFrame = c.S → RtOpen rt (S + segRunFrame) σ' r tb st.data →
          PoolIn Ev r (S + segRunFrame) threads bl st.data →
          SegRunPre (fixedKit (eoReadsOf c wb pb) rowsHeld) Ev rt S r (planNew cp wit).1 pr threads
            (seedState cp wit c.mf v0 v1) [] bl tb st.data) ∧
        (EntryTight c cp wit → TightAt (eoReadsOf c wb pb) (planNew cp wit).1 pr (planNew cp wit).1.streams st.data)
    else
      (st.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (k + 1250)) ∧
        reg st.data .r9 = c.fr.base + 88#64 ∧
        (∀ {rt : Runtime} {S threads : Nat} {r : RtState} {tb : Option GPowHdr} {Ev : DispatchEnv},
          S + segRunFrame = c.S → RtOpen rt (S + segRunFrame) σ' r tb st.data →
          PoolIn Ev r (S + segRunFrame) threads bl st.data →
          WalkMemPre (fixedKit (eoReadsOf c wb pb) rowsHeld) rt (S + 2448) r (planNew cp wit).1 pr
            (seedState cp wit c.mf v0 v1) [] .never bl tb st.data) ∧
        (EntryTight c cp wit → TightAt (eoReadsOf c wb pb) (planNew cp wit).1 pr (planNew cp wit).1.streams st.data)

end

public section

variable [Host] {k : Nat} {c c0 : Call} {cp : Compiled} {wit : List (String × List (List E))} {wb : List Region}
  {hk : VecHdr} {lq : Nat → BitVec 64} {ops : BitVec 64} {pr : LeanVM.Semantics.LeanIsaProgram} {v0 v1 : E}
  {R : BitVec 64 → Prop} {M : DataMem → Prop} {bl E : List Region} {g : Nat → BitVec 64} {ph : Nat → PartHdr}
  {ctrl : BitVec 64} {N : Nat} {seg : Bool} {st : MachineState}

omit [Host] in
/-- The entry's live blocks are off the function's frame. -/
theorem EntryLive.frame [Kraken.Labels] (hE : EntryLive c) (he : Entry c) :
    ∀ b ∈ c.σ.live, Apart b.1 b.2 c.fr.base (frameSize + 8) := fun b hb ↦ by
  obtain ⟨h1, -, h3, h4⟩ := he.ok.rsp_toNat
  have h1 : c.S + frameSize ≤ (rspOf c.m0).toNat := h1
  have h3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat = (rspOf c.m0).toNat - (c.S + frameSize) := h3
  have h4 : c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := h4
  have h := hE.stack b hb
  unfold Apart at h ⊢
  omega

omit [Host] in
/-- The state that the memory at the call holds is `seedState`. -/
private theorem callState_seed [Kraken.Labels] {F : DataMem → Prop} {pn : Nat → Nat → BitVec 64} {hp : BitVec 64} :
    callState (planPCx c cp.prog.size cp.hints wit g E F ph pn hp) c.mf cp.prog.size v0 v1 =
      seedState cp wit c.mf v0 v1 := by
  have hm : modelAt (planPCx c cp.prog.size cp.hints wit g E F ph pn hp)
      (planPCx c cp.prog.size cp.hints wit g E F ph pn hp).T = planFold cp wit := modelAt_plan rfl rfl
  unfold callState seedState startRun
  rw [hm]
  rfl

/-- **From the dispatch's end to the interpreter's call.** `hx`, `hP`: the state at 381, its events and its table named
by the call `c0` (`EoDone`); `hev`: the lists that the events hold have their hints at `lq`. -/
theorem calls_of_381 [WalkMem.SitesLaw] (hpl : Placed code k) (hS : EntrySeg c cp wit wb hk lq ops) (hl : EoLabs c)
    (hN : NamesOk c cp.hints R) (L : OnceLib c.rt c.S) (hhint : HintRo c (· = c.m0.dmem)) (henv : EnvLookupP c)
    (hsa : SegArg c seg) (hnp : ∀ e ∈ cp.hints, ∀ x ∈ e.2, x.isPrint = false) (hwf : PlanWF (planNew cp wit).1)
    (hins : InsMatch (planNew cp wit).1 pr) (hcnt : (cp.hints.flatMap (·.2)).length < 2 ^ 32)
    (hT : 32 * cp.hints.length < 2 ^ 64) (h0 : 0 < cp.prog.size) (h32 : cp.prog.size + 2 < 2 ^ 32)
    (hu : max (cp.prog.size + 2) c.mf < ProverAsm.Model.Hints.maxIndex) (hmf : c.mf < 2 ^ 32) (hmf0 : c0.mf = c.mf)
    (hv0 : PubAt c v0 0) (hv1 : PubAt c v1 24)
    (hev : ∀ d, EoDone c0 cp.prog.size cp.hints ctrl N g E d →
      ListsAt d (g 34) cp.hints.length lq (listLen cp.hints) (listFirst cp.prog.size cp.hints))
    (hx : PlanParts R c cp.prog.size cp.hints M (fun _ ↦ False) bl g E
      (EoDone c0 cp.prog.size cp.hints ctrl N g E) ph)
    (hP : PlanDone k c cp.prog.size cp.hints M (fun _ ↦ False) bl g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ AtCalls k c cp wit wb pr v0 v1 seg st') st := by
  have hF := (hx.mem _ hP.at'.p.mem).1
  have h30 : g 30 = BitVec.ofNat 64 c.mf := hmf0 ▸ hF.g30
  have h36 : g 36 = BitVec.ofNat 64 (max c.mf 2) := hmf0 ▸ hF.g36
  obtain ⟨b1, hE, hTb⟩ := hF.blocks
  obtain rfl : b1 = [(g 32, 4 * cp.prog.size)] := hTb.elim (fun h ↦ absurd h.1 (by omega)) (·.2)
  have hL : ListsH c E (EoDone c0 cp.prog.size cp.hints ctrl N g E) (g 34) cp.hints.length lq (listLen cp.hints)
      (listFirst cp.prog.size cp.hints) [(g 32, 4 * cp.prog.size)]
      (fun d ↦ AtOk d (g 32) cp.prog.size (hmFold cp.prog.size cp.hints cp.hints.length).1) :=
    { perm := by rw [hE]; exact List.Perm.refl _
      held := fun d d' hag h pc hpc ↦ (h pc hpc).of_agree fun j hj ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hag _ (.inl ⟨_, List.mem_singleton_self _, inRange_add (by dsimp only; omega)⟩)
      mem := fun d hd ↦ ⟨hd.at', hev d hd⟩
      lt := hT }
  have hDs : DispSeg cp c.mf (g 34) [(g 32, 4 * cp.prog.size)]
      (fun d ↦ AtOk d (g 32) cp.prog.size (hmFold cp.prog.size cp.hints cp.hints.length).1) g :=
    ⟨fun _ h ↦ h, List.mem_singleton_self _, h30, hF.g31, rfl, hF.g45, hF.cap.elim (fun h ↦ by rw [h.1]; exact h.2.2) (·.2)⟩
  have hK := hmFold_fits (nc := cp.prog.size) hcnt
  have hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ (fun _ : BitVec 64 ↦ False) (a + BitVec.ofNat 64 i) :=
    fun _ _ _ _ _ ↦ id
  refine (plan_run hpl hS.entry hl hS.loop hN L.rehash L.bcmp L.streams L.pops L.free L.malloc hcnt (by omega) wit
    hx hP).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨pn, hp, h1⟩ | h1
  rotate_left
  · exact .done _ (.inl h1)
  obtain ⟨Sg, hSg, hnew⟩ := L.new
  obtain ⟨Sm, hSm, hgrow⟩ := L.grow
  refine (to_1216 hpl hS.entry hl hS.loop L.free hSg hSm hnew L.memcpy hgrow L.calloc henv (hS.live.frame hS.entry)
    hhint hD hsa rfl (fun q _ ↦ eoPart_ids q) eoPart_len (Nat.lt_of_le_of_lt hK (by decide)) hL
    (fun l hl ↦ listFirst_le hl) rfl hF.g45 h30 hF.g31 h36 hmf (by omega) hu hv0 hv1 h1).bind fun s2 h2 ↦ ?_
  rcases h2 with h2 | h2
  rotate_left
  · exact .done _ (.inl h2)
  let pb := planBufs (planPCx c cp.prog.size cp.hints wit g E (EoDone c0 cp.prog.size cp.hints ctrl N g E) ph pn hp)
    (g 34) cp.hints.length [(g 32, 4 * cp.prog.size)]
  cases seg with
  | true =>
    refine (to_segRun hpl hS hDs hnp hwf hins (Nat.lt_of_le_of_lt hK (by decide)) hmf h0 (by omega) hu (by omega) h2).mono
      fun s3 ⟨a1, a2, σ', bl', a3, ak, a4, a7, a8, a9, a5⟩ ↦ .inr ⟨_, pb, σ', bl', a2, a3, ak, a4, a7, ⟨hk, hS.vec, a8⟩, a1, ?_, a9⟩
    rw [← callState_seed (c := c) (g := g) (E := E) (ph := ph) (pn := pn) (hp := hp)
      (F := EoDone c0 cp.prog.size cp.hints ctrl N g E)]
    exact a5
  | false =>
    refine (to_walkMem hpl hS hDs hwf hins (Nat.lt_of_le_of_lt hK (by decide)) hmf h0 (by omega) hu (by omega) h2).mono
      fun s3 ⟨a1, a2, a6, σ', bl', a3, ak, a4, a7, a8, a9, a5⟩ ↦
        .inr ⟨_, pb, σ', bl', a2, a3, ak, a4, a7, ⟨hk, hS.vec, a8⟩, a1, a6, ?_, a9⟩
    rw [← callState_seed (c := c) (g := g) (E := E) (ph := ph) (pn := pn) (hp := hp)
      (F := EoDone c0 cp.prog.size cp.hints ctrl N g E)]
    exact a5

#guard_axioms calls_of_381

end

end ProverX64V3Clmul.Execute.ExecOnce
