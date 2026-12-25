module

public import ProverX64V3Clmul.Ntt.Transform.ValHoSteps

/-!
# The hand-over on `drain`'s race-free route (CONDITIONAL)

`SinkAdmissible` has two branches, and `TransformSpec` quantifies over every admissible sink, so the hand-over must
take both. `Call.seg_hoS` takes the linearizable branch (`HoLinOk`); this file takes the race-free one, which the
witness writing sink takes (its `TransformPre` is at the empty program, so it has no code to realize the
linearizable branch's steps).

CONDITIONAL: `drain`'s race-free contract on lane A's line asks a job without heap (`kit_drain` takes `H d = []`) and
states no `HeapOld`. The race-free route here takes the OPEN premise `RaceFreeLive01` (lane B's held drafts 01 and
02, restated proof-side in `ValKitRF`): one bound `Live` fixed before `drain` runs, and `HeapOld02` of the same run.
No result discharges it by assumption, and the segment gets no milestone credit until the actual runtime contract
and a witness discharge it. The family's single-witness issue stays open. `RaceFreeLive01` must not become a
hypothesis of `Statement/Theorems.lean` or of an end theorem.

- `HoRFW`, `Call.HoRFOk`: `SinkAdmissible`'s race-free branch at the witnesses (`B` empty, the race-free and
  commuting claims, `ReadyFrame`), with rev 6's `hP` (held). `Call.HoRFOk.eff` gives the end's facts `HoEffOk`.
- `Call.HoGuardRF`: the readiness's guard kept by `Same`, by a change of the cells (`HoGuard`) and by the other
  claims' writes (`ReadyFrame`'s part, named: the heap off the regions is not kept by a write to `J` for every sink).
  `Call.hoGuardRF_of` gives it from the heap's three facts.
- `Call.ho_drainRF`: `drain`'s contract for the hand-over's job (`kit_drain_rf`).
- `Call.ho_hinRF`: the kit's facts at the head (`Call.ho_hinG`), `drain`'s precondition from `drainInH_of_head`.
- `Call.seg_hoRF`: the hand-over's segment on the race-free route.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverX64V3Clmul.DispKit

@[expose] public section

/-- **The witnesses of `SinkAdmissible`'s race-free branch**: the renaming `B`, `P`, the footprints `W`, `R`, the
atomic words `A`. -/
structure HoRFW where
  B : DataMem → BitVec 64 → Prop
  P : BitVec 64 → Prop
  W : Claim → BitVec 64 → Prop
  R : Claim → BitVec 64 → Prop
  A : BitVec 64 → Prop

/-- The race-free branch's witnesses the end reads. -/
abbrev HoRFW.eff (x : HoRFW) : HoEffW := ⟨x.B, x.P, x.W⟩

namespace Call
variable [Kraken.Labels] (c : Call)

/-- **`SinkAdmissible`'s race-free branch** at the witnesses `x` (`TransformPre`'s): the common clauses
(`UpToBlocks`, `ConfinedB`, `InvFrame`, `InvSame`, `ReadySame`, `FreeFrame`, the footprints in `J`) and the branch's
own (no block allocated, `RaceFree`, `AtomicWords`, `CommuteUpTo`, `ReadyFrame`), with the held draft R1'(a)
rev 6's `hP` (the renamed words in `J`, `Fresh` or the cells). -/
structure HoRFOk (x : HoRFW) : Prop where
  hu : UpToBlocks c.hoEff c.j.Same x.B x.P
  hcf : ConfinedB c.hoEff x.W x.R x.B c.cell
  hBe : ∀ d p, ¬ x.B d p
  hif : InvFrame c.j.Inv x.W
  his : InvSame c.j.Same c.j.Inv
  hrsm : ReadySame c.j.Same (c.a.claimReady c.j c.kL)
  hff : FreeFrame c.hoEff c.j.Inv (c.a.claimReady c.j c.kL) c.cellsF
  hWJ : ∀ cl p, x.W cl p → c.J p
  hrace : RaceFree x.W x.R x.A
  hat : AtomicWords x.A
  hcom : CommuteUpTo c.j.Same c.hoEff
  hrf : ReadyFrame (c.a.claimReady c.j c.kL) x.W
  hP : ∀ p, x.P p → c.J p ∨ c.j.Fresh p ∨ c.cellsF p

/-- **The readiness's guard on the race-free route** (named): `HoGuard`, and kept by the claims' writes
(`ReadyFrame` asks it of the other claims' footprints). -/
structure HoGuardRF (x : HoRFW) : Prop where
  g : c.HoGuard
  w : ∀ d d', c.hoG d → Kept d d' → SameOutside d d' (fun p ↦ ∃ cl, x.W cl p) → c.hoG d'

end Call

namespace Call
variable [Host] (c : Call)

/-- **`drain`'s precondition beyond `DrainPre` for the hand-over's job on the race-free route**, with `Sd` bytes of
stack for the claims: `DrainInRF` with no output byte, `drain`'s stack within `transform`'s, RDI the pool, two
threads at least (as `Call.hoPreD`). -/
def hoPreRF (Sd : Nat) (σ : RtState) (l : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  DrainInRF c.rt Sd c.T c.sc.tbs c.sc.off c.hoJob c.j.Inv c.hoArgs.Jc c.hoReady c.H c.j.Fresh (fun _ ↦ False) σ l m ∧
    (∀ q, scratch m (Sd + drainFrame) q → hoK.Stk (c.kctx 0) q) ∧ reg m .rdi = c.pool ∧ 2 ≤ c.T

end Call

section
variable {c : Call}

/-- The end's facts from the race-free branch's (`B` empty). -/
theorem Call.HoRFOk.eff {x : HoRFW} (hx : c.HoRFOk x) : c.HoEffOk x.eff :=
  ⟨hx.hu, hx.hcf.1, hx.hWJ, fun d p h ↦ (hx.hBe d p h).elim, hx.hP⟩

/-- **The guard on the race-free route**, from `hoGuard_of`'s facts and the heap off the regions kept by the claims'
writes (`hHw`): the regions' words and the window are off the footprints, which are in `J`. -/
theorem Call.hoGuardRF_of {x : HoRFW} (hx : c.HoRFOk x)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p)
    (hCrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.cellsF p)
    (hHs : ∀ d d', c.j.Same d d' → c.hoArgs.HeapOff d → c.hoArgs.HeapOff d')
    (hHf : ∀ d d', c.hoArgs.HeapOff d → Kept d d' → SameOutside d d' c.cellsF → c.hoArgs.HeapOff d')
    (hHw : ∀ d d', c.hoArgs.HeapOff d → Kept d d' → SameOutside d d' (fun p ↦ ∃ cl, x.W cl p) →
      c.hoArgs.HeapOff d') :
    c.HoGuardRF x := by
  refine ⟨Call.hoGuard_of hx.eff hJrs hFrs hCrs hHs hHf, fun d d' hg hk hso ↦ ?_⟩
  unfold Call.hoG at hg ⊢
  obtain ⟨he, hw, ho⟩ := hg
  obtain ⟨he', hw'⟩ := Call.envWin_of_agree ⟨he, hw⟩ fun p hp ↦
    hso p fun ⟨cl, h⟩ ↦ hJrs p hp (hx.hWJ cl p h)
  exact ⟨he', hw', hHw d d' ho hk hso⟩

end

section
variable [Host] {c : Call}

/-- **`drain`'s contract for the hand-over's job on the race-free route** (`kit_drain_rf`), with `Sd` bytes of stack
for the claims, at a dispatch's head after the dispatches so far (`Call.DoneAt`), with `HeapOld` of the same run:
CONDITIONAL on the OPEN premise `RaceFreeLive01` (held drafts 01 and 02), from it, `HandOverSpec`
(`Call.ho_jobSpec`), `SinkAdmissible`'s race-free branch with rev 6 (`HoRFOk`), the guard's facts (`HoGuardRF`),
the sink's call slot off `J` (`hslot`, rev 3's (4)) and `Fresh` off the bytes the dispatches keep
(`Call.FreshOff`), all named. -/
theorem Call.ho_drainRF (h : Pre c) {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off : Nat}
    (hc : c.Of rt S Ss cell tb off) (hnf : c.plan.fusesRows = false) {Sd : Nat}
    (hd : RaceFreeLive01 c.rt Sd c.cell c.sc.off)
    (hho : HandOverSpec c.rt Sd c.Ss c.cell c.sc.tbs c.sc.off) (hSd : c.Ss + 32 ≤ Sd)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) {x : HoRFW} (hx : c.HoRFOk x) (hg : c.HoGuardRF x)
    (hF : c.FreshOff) {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hd0 : c.DoneAt bs σc lines d) (w0 : Nat) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.T c.hoJob c.cell 0 w0 m ∧
        DrainInRF c.rt Sd c.T c.sc.tbs c.sc.off c.hoJob c.j.Inv c.hoArgs.Jc c.hoReady c.H c.j.Fresh
          (c.hoBf σc lines d) σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        (c.hoBf σc lines d) c.rt σc c.T c.sc.tbs c.sc.off lines
        (JobValLinOld c.T c.hoJob.tasks c.hoEff c.j.Same (drainStk Sd) c.cellsF c.sc.tbs c.sc.off c.H) m m') :=
  kit_drain_rf hd hx.hu (c.ho_jobSpec h hc hnf hho hSd hslot)
    (fun d d' hag ↦ h.heapReads d d' fun p hp ↦ hag p (hp.imp_left .inr))
    ⟨fun cl d q hq ↦ hx.hcf.1 cl d q fun h ↦ h.elim hq (hx.hBe _ q), hx.hcf.2.1, hx.hcf.2.2⟩ hx.hif
    (fun cl d d' ⟨hr, hgd⟩ hk hso ↦ ⟨hx.hrf cl d d' hr hk hso,
      hg.w d d' hgd hk fun q hq ↦ hso q fun ⟨c', _, h⟩ ↦ hq ⟨c', h⟩⟩) hx.his
    (fun cl d d' hs ⟨hr, hgd⟩ ↦ ⟨hx.hrsm cl d d' hs hr, hg.g.same d d' hs hgd⟩)
    ⟨hx.hff.inv, fun cl d d' ⟨hr, hgd⟩ hk hso ↦ ⟨hx.hff.ready cl d d' hr hk hso, hg.g.free d d' hgd hk hso⟩,
      hx.hff.eff⟩
    hx.hrace hx.hat hx.hcom (c.hoBf_drain h hF hd0 hx.hWJ (fun d p h ↦ (hx.hBe d p h).elim) hx.hP)

/-- **The hand-over's dispatch's head on the race-free route** (`Call.ho_hinG`): `drain`'s contract from
`Call.ho_drainRF` (CONDITIONAL on the OPEN premise `RaceFreeLive01`), its precondition at its entry from
`drainInH_of_head` with the heap's facts of `Call.HoHead.pub`. -/
theorem Call.ho_hinRF {k Sd Sw : Nat} (h : Pre c) {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {o : Nat}
    (hc : c.Of rt S Ss cell tb o)
    (hrf : RaceFreeLive01 c.rt Sd c.cell c.sc.off)
    (hho : HandOverSpec c.rt Sd c.Ss c.cell c.sc.tbs c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S) (hSs : c.Ss + 32 ≤ Sd)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) (hs4 : c.SlotR4)
    {x : HoRFW} (hx : c.HoRFOk x) (hg : c.HoGuardRF x) (hF : c.FreshOff)
    (hJA : ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
      ¬ InRange (reg c.m0 .rsi) 48 q)
    (hFA : ∀ q, c.ArgR q → (c.m0.dmem.get? q).isSome → ¬ c.j.Fresh q)
    (hHead : ∀ g st, At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st → c.HoHead Sd st.data)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st) :
    KitInP hoK k c.Out (c.hoBfD st.data) c.hoValK (c.hoPreRF Sd) g (g 8) c.rt c.tpX c.HoHd st.data := by
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  refine c.ho_hinG (PreD := c.hoPreRF Sd) h hw hSd hSw hJA hFA hHead (fun g st w0 _ hnf hdn hbf ↦ ?_)
    (fun g st w0 st' hA hI hdn hA' ↦ ?_) g st hA
  · -- `drain`'s contract
    rintro m ⟨hpre, ⟨⟨a1, a2, a3, a4, a5, a6, a7, -, -⟩, a8⟩, hstk, hrdi, hT2⟩
    exact (c.ho_drainRF h hc hnf hrf hho hSs hslot hx hg hF hdn w0 m ⟨hpre, ⟨a1, a2, a3, a4, a5, a6, a7,
      fun q hq hb ↦ (hbf q hb).1 (hstk q hq),
      fun q hq hb ↦ (hbf q hb).2 (.inl (.inl ⟨hT2, .inl (cnt_pool (p := c.pool) (by rw [← hrdi]; exact hq))⟩))⟩,
      a8⟩).mono
      fun _ hpo ↦ hpo.imp_left fun ⟨h1, h2, hq⟩ ↦
        ⟨h1, h2, (let ⟨e1, e2, σ', l', e3, e4, e5⟩ := hq
          ⟨e1, e2, σ', l', e3, e4, Or.inl (JobValLinOld.mono_stk e5 fun q h ↦ h.imp (hstk q) fun h ↦ hrdi ▸ h)⟩)⟩
  · -- `drain`'s precondition at its entry
    have hSd' : Sd + drainFrame + 8 ≤ (c.kctx w0).S := by show _ ≤ c.S - fsz; omega
    refine ⟨⟨drainInH_of_head hI hA' hSd' (fun d' hag hk ↦ ((hHead g st hA).pub w0 d' hag hk).2)
      (fun p hp ↦ (c.ho_jobBytes h hS hs4 hdn hI p hp).2) (h.cell_off hS (K := hoK) rfl hdn w0)
      (fun _ h ↦ h.elim), fun p hp ↦ ?_⟩, fun q hq ↦ scratchRet_stk hI.fr hA'.rsp hSd' (scratch_ret hq),
      hA'.rdi, hA'.T2⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFr, -⟩ := h.pre
    refine hFr p (hdn.rtMem ?_)
    rcases hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (isNone_of_kept hA'.keep.kept h1))
    · exact .inr (.inr h1)

/-- **The hand-over's segment on `drain`'s race-free route** (`Call.seg_ho` with the head from `Call.ho_hinRF`, the
end from `Call.ho_hout_of` and `Call.ho_done`, the head's facts from `Call.ho_head` and `Call.ho_heapHd`).
CONDITIONAL: its premise `hrf` is the OPEN premise `RaceFreeLive01` (lane B's held drafts 01 and 02: one `Live`
fixed before `drain` runs, `HeapOld02` of the same run; the family's single-witness issue stays open), and it gets no
milestone credit until the actual runtime contract and a witness discharge it. Remaining, named: the contracts
`HandOverSpec`, `FutexWakeSpec` and the stack bounds; the held drafts `hslot`, `hs4`, `hsW` (rev 3's (4), rev 4),
`hFrs`, `hF` (rev 3's (3), rev 5's (B)), `hJA`, `hFA`, `hE` (`HoEntryHeapOff`), rev 6's `hP` inside `hx`; the race-free
branch at `x` (`hx`, `TransformPre`'s `SinkAdmissible`) and the guard (`hg`). No `StepsRealized`: the race-free route
does not ask the trampoline's code to realize the claims' steps. -/
theorem Call.seg_hoRF {k Sd Sw : Nat} (hk : Placed AdditiveNttF64Transform.code k) (h : Pre c) {rt : Runtime}
    {S Ss : Nat} {cell tb : BitVec 64} {o : Nat} (hc : c.Of rt S Ss cell tb o)
    (hrf : RaceFreeLive01 c.rt Sd c.cell c.sc.off)
    (hho : HandOverSpec c.rt Sd c.Ss c.cell c.sc.tbs c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S) (hSs : c.Ss + 32 ≤ Sd)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) (hs4 : c.SlotR4) (hsW : ∀ p, InRange c.slotA 8 p → ¬ c.Wr p)
    {x : HoRFW} (hx : c.HoRFOk x) (hg : c.HoGuardRF x)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) (hF : c.FreshOff)
    (hJA : ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
      ¬ InRange (reg c.m0 .rsi) 48 q)
    (hFA : ∀ q, c.ArgR q → (c.m0.dmem.get? q).isSome → ¬ c.j.Fresh q)
    (hE : c.HoEntryHeapOff) :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1231 c1417 := by
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  have hHead : ∀ g st, At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st → c.HoHead Sd st.data :=
    fun g st hA ↦ c.ho_head h hS hc.composes.1 hx.eff hslot hs4 hsW hFrs hA (c.ho_heapHd h hE hA)
  exact c.seg_ho hk h hc hS hslot hs4
    (fun g st hA ↦ c.ho_hinRF h hc hrf hho hw hSd hSw hSs hslot hs4 hx hg hF hJA hFA hHead g st hA)
    (c.ho_hout_of hS hx.eff (c.ho_rsJ h hslot) hFrs
      (c.ho_seq h hc.composes.1 fun p hp ↦ hFrs p ⟨_, Call.win_rs, hp⟩) (fun hnf ↦ c.ho_fin h hnf) hHead
      (c.ho_done hS hF hx.eff hc.composes.1 hc.steps hFrs))
    fun _ _ _ _ _ _ hv ↦ .inr hv

end

end

end ProverX64V3Clmul.Ntt.Transform
