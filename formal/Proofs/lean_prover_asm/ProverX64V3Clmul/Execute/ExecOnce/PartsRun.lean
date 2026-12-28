module

public import ProverX64V3Clmul.Execute.ExecOnce.PartsStart
public import ProverX64V3Clmul.Execute.ExecOnce.ToLoop
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `Plan::new`'s parts, from the dispatch's end (381) to the list marks (931)

- `At931`: every part in the streams, the parts dropped: `streams`, `pops` and `stream_of` as the model's fold over the
  parts has them (`modelAt`), `hint_streams`, `printing`, and the blocks `E` of the dispatch with their fact `F`;
- `done_931`: from the loop's end (925) to there;
- `plan_run`: from `PlanDone` and `PlanParts` to there, with a part or without one, or to an allocation failure.

Not proved here: `PlanParts` and `PlanDone` (the dispatch, `PlanDispatch`) and `StrRehashSpec`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)

@[expose] public section

/-- **After the parts' drop** (931), `x` the loop's data, `E` the dispatch's other blocks: `hint_streams` holds `hsv`,
the streams' buffers `H` the streams `ss` and their pops `ps`, as the model has them (`PSt.mod`). -/
def At931 [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 : Nat → BitVec 64) (x : PCx) (E : List Region)
    (st : MachineState) : Prop :=
  ∃ (H : StrHdr) (ss : List StrE) (ps : List Nat) (tm : String → Option Nat) (hsv : List Nat) (g : Nat → BitVec 64),
    StrA c (hsBlk x.K x.hp ++ E) (MIds x.G0 x.hp hsv) H ss ps tm ∧ PSt c x x.T H ss ps hsv ∧ StrG H ss.length g ∧
    HsG x x.T hsv.length g ∧
    AtD k c D c931 (PAft c g0 (H.blocks ++ (hsBlk x.K x.hp ++ E)) (StrM c (MIds x.G0 x.hp hsv) H ss ps)) g st

end

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {g0 g : Nat → BitVec 64} {x : PCx} {st : MachineState}
  {E : List Region}

/-- **The parts' drop** (925 to 931). -/
theorem done_931 (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S) (hx : PartsH c g0 x)
    (hE : x.E0 = slotsBlk x.T (g0 48) ++ E) (hG0 : HeldM c E x.G0) (hT : x.T < 2 ^ 64)
    (hA : AtDone k c D c925 g0 x x.T (fun _ ↦ True) st) : Eventually (step1 Host.exe) (At931 k c D g0 x E) st := by
  obtain ⟨H, ss, ps, tm, hsv, g, hS, hst, hG, hH, -, hA⟩ := hA
  have hP : PAft c g0 _ _ g st.data := hA.p
  have h48 : g 48 = g0 48 := hP.ghosts 48 (by decide)
  have hperm : (H.blocks ++ (RemBlk x.ph x.T x.T ++ x.E)).Perm
      (slotsBlk x.T (g 48) ++ (H.blocks ++ (hsBlk x.K x.hp ++ E))) := by
    rw [remBlk_end, h48]
    show (H.blocks ++ ([] ++ (hsBlk x.K x.hp ++ x.E0))).Perm _
    rw [hE]
    exact List.perm_iff_count.mpr fun a ↦ by
      simp only [List.count_append, List.count_nil]
      omega
  have hnd := hperm.nodup_iff.mp hS.nd
  have hroom := hst.room
  have hS' : StrA c (hsBlk x.K x.hp ++ E) (MIds x.G0 x.hp hsv) H ss ps tm :=
    ⟨hS.ok, (List.nodup_append.mp hnd).2.1, held_and (hG0.mono fun _ hX ↦ List.mem_append_right _ hX)
      (idsAt_held (n := x.K) (fun h0 ↦ List.mem_append_left _ (mem_hsBlk fun hK ↦ h0
        (List.length_eq_zero_iff.mp (by omega)))) (by omega))⟩
  exact (c925_step (g0 := g0) hp he hl hfree ((hP.ghosts 49 (by decide)).trans hx.cnt) hT
    (fun b hb hb' ↦ (List.nodup_append.mp hnd).2.2 b hb b hb' rfl) (hS.heldM.mono fun _ hY ↦ hperm.mem_iff.mp hY)
    hS'.heldM (fun _ hd ↦ ⟨hd.1.1, hd.2⟩) hA (hP.perm (fun _ ↦ hperm.symm.mem_iff) fun _ hd ↦ hd)).mono
    fun st' ⟨g', hk, hB⟩ ↦ ⟨H, ss, ps, tm, hsv, g', hS', hst, hG.of fun q _ _ ↦ hk q,
      hH.of ((hk 67).trans hH.g67) fun j _ _ _ _ ↦ hk j, hB⟩

variable {R : BitVec 64 → Prop} {nc : Nat} {hs : List (Nat × List RHint)} {M : DataMem → Prop} {bl : List Region}
  {F : DataMem → Prop} {ph : Nat → PartHdr}

/-- **`Plan::new`'s streams**, from the dispatch's end (381): every part's names numbered through the table of streams,
its ids in `hint_streams`, the parts dropped (931); or an allocation failure. -/
theorem plan_run (hpl : Placed code k) (he : Entry c) (hl : EoLabs c) (hro : LoopRo c) (hN : NamesOk c hs R)
    (hrh : StrRehashSpec c.rt c.S) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (hgs : GrowOneSpecForAlloc blockGrowOneSym 40 8 c.rt c.S) (hgu : GrowOneSpecForAlloc usizeGrowOneSym 8 8 c.rt c.S)
    (hfree : FreeSpec c.rt c.S) (hmal : MallocSpec c.rt c.S) (hcnt : (hs.flatMap (·.2)).length < 2 ^ 32)
    (hT : hs.length < 2 ^ 63) (wit : List (String × List (List LeanVM.Parameters.E)))
    (hx : PlanParts R c nc hs M D bl g E F ph) (h : PlanDone k c nc hs M D bl g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ pn hp, At931 k c D g (planPCx c nc hs wit g E F ph pn hp) E st') ∨ AtAllocFailure st') st := by
  have hT64 : eoTasks hs < 2 ^ 64 := by
    show (hs.length + 1023) / 1024 < 2 ^ 64
    omega
  have h49 : g 49 = BitVec.ofNat 64 (eoTasks hs) := h.parts
  have hG0 : HeldM c E fun d ↦ SrcAt c d ∧ F d := held_and (srcAt_held he hro) hx.rest
  refine (post_p451 hpl he hl hmal h.hints (hmFold_fits hcnt) h.held h.at').bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨g1, h1⟩ | h1
  swap
  · exact .done _ (.inr h1)
  refine (p451_lp79 hpl he hl h.parts hT64 h.buf h.held h.cap h1).bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨g2, h2⟩ | ⟨g2, h2⟩
  · -- no part
    obtain ⟨hP, h0, h80⟩ := h2.p
    have h0 : eoTasks hs = 0 := h0
    obtain ⟨pn, hH, hS, hst, hG, hHs, hPA⟩ := start_state (wit := wit) he hro hN hcnt h49 hx
      (srcAt_of (more := [(52, 32), (156, 16)]) he hro rfl rfl h2 hx.area) hP
    have g48 : g2 48 = g 48 := hP.ghosts 48 (by decide)
    refine (c893_step hpl he (((hP.ghosts 49 (by decide)).trans h49).trans (by rw [h0])) (h80.trans g48.symm)
      hS.heldM h2 hPA).bind fun s3 ⟨g3, k3, h3⟩ ↦ ?_
    refine (done_931 hpl he hl hfree hH rfl hG0 hT64 ?_).mono fun _ h ↦ .inl ⟨pn, _, h⟩
    have e : (planPCx c nc hs wit g E F ph pn (g2 70)).T = 0 := h0
    rw [e]
    exact ⟨hdr0, [], [], _, [], g3, hS, hst, hG.of fun q _ _ ↦ k3 q,
      hHs.of ((k3 67).trans hHs.g67) fun j _ _ _ _ ↦ k3 j, trivial, h3⟩
  · -- the loop
    have hP : PLp0 c g bl M _ _ g2 s2.data := h2.p
    have hpos : 0 < eoTasks hs := Nat.pos_of_ne_zero hP.nz
    obtain ⟨pn, hH, hS, hst, hG, hHs, hPA⟩ := start_state (wit := wit) he hro hN hcnt h49 hx
      (srcAt_of (more := [(52, 32), (156, 16), (55, 56)]) he hro rfl rfl h2 hx.area) hP.toPInit
    have h71 : g2 71 = (ph 0).names.cap := by
      have h3 := ((hx.mem _ hP.mem).2 0 hpos).1.1.1
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h3
      exact BitVec.eq_of_toNat_eq (hP.cap.2.symm.trans h3.2)
    have h55 : g2 55 = g 48 + BitVec.ofNat 64 (56 * 0) := hP.part.trans (BitVec.add_zero _).symm
    refine (parts_loop hpl he hl hrh hbcmp hdk hgs hgu hfree hmal hH (eoTasks hs) 0 s2 hpos (Nat.le_add_left _ _)
      ⟨hdr0, [], [], _, [], g2, hS, hst, hG, hHs, h71, { h2 with p := { toPAft := hPA, part := h55 } }⟩).bind
      fun s3 h3 ↦ h3.elim (fun h3 ↦ ?_) fun h3 ↦ .done _ (.inr h3)
    exact (done_931 hpl he hl hfree hH rfl hG0 hT64 h3).mono fun _ h ↦ .inl ⟨pn, _, h⟩

#guard_axioms plan_run

end

end ProverX64V3Clmul.Execute.ExecOnce
