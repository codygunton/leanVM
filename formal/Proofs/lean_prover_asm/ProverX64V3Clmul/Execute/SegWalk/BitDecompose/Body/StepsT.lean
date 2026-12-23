module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.StepsC

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: the event

From the cell stored (`stored`): an own cell to `linked` (`PutKit.own_leaf`); any other's event
pushed, through `grow_one<Event>` when the events' `Vec` is full (`PutKit.room_leaf` to `grow`;
`PutKit.grow_leaf` to `gret`, then `gret_grow`), the new event's place (`grow_next`, to
`evSlot`), the event and the length written (`ev_next`, to `linked`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx AtP PT PG PV PL LaneSym flag_eval own_leaf
  room_leaf grow_leaf gret_leaf evSlot_leaf push_leaf)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **Back from `grow_one`**: from `gret`, to `grow`, nothing written. -/
theorem gret_grow (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH gret (PG X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X grow (PG X fr)) st :=
  hA.walk hp wR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (gret_leaf H.toLPre (A := gret) (B := grow) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA ok_RG.1
      ok_RG.2 hl.1 hl.2.2), trivial⟩

/-- **The event's place**: from `grow`, the new event's 32 bytes in the events' block
(`evSlot`). -/
theorem grow_next (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH grow (PG X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X evSlot (PV X fr)) st :=
  hA.walk hp wG ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (evSlot_leaf H.toLPre (A := grow) (B := evSlot) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
      ok_G_regs.1 ok_G_regs.2 ok_GV.1 ok_GV.2 hl.1 hl.2.2), trivial⟩

/-- **The event pushed**: from `evSlot`, the event `Put(t, v)` and the length plus one written,
to `linked`. -/
theorem ev_next (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH evSlot (PV X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X linked (PL X fr)) st := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := ok_V_push
  exact hA.walk hp wV ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (push_leaf H.toLPre (A := evSlot) (B := linked) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA
      ok_VL.1 ok_VL.2 p0 p1 p2 p3 p4 p5 LaneSym.v0 (LaneSym.zero H.v1) (LaneSym.zero H.v2) hl.1
      hl.2.2), trivial⟩

/-- **The event `Put`**: from the cell stored, an own cell to `linked`; any other's event pushed
(through `grow_one<Event>` if the events' `Vec` is full), then `linked`; or a stop entry in
`grow_one`. -/
theorem stored_next (hp : Placed code k)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH stored (PT X fr) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X linked (PL X fr) st' ∨ AtStop st') st := by
  have hfl : PutKit.Flag X (stored.envAt k g st.data).vars :=
    hA.p.2.2.choose_spec.choose_spec.choose_spec.2.2.2
  have eF := flag_eval hfl
  have fromGrow : ∀ st', AtP k X grow (PG X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X linked (PL X fr) st' ∨ AtStop st') st' :=
    fun st' ⟨_, hG'⟩ ↦ ((grow_next hp H hG').bind fun st'' ⟨_, hV⟩ ↦ ev_next hp H hV).mono
      fun _ h ↦ .inl h
  refine hA.walk hp wT ⟨trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;> simp only [CondsOk, AllOf, eF, and_true] at hcd
  · exact .done _ (.inl (own_leaf H.toLPre (A := stored) (B := linked) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl hA hcd ok_TL.1 ok_TL.2 hm hpc))
  · simp only [SBool.eval, Bool.not_eq_eq_eq_not, Bool.not_true] at hcd
    have hown : X.d.s.own X.t = false := by simpa using hcd.2
    exact fromGrow st' (room_leaf H.toLPre (A := stored) (B := grow) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl hA hown ok_T_r14.1 ok_TG.1 ok_TG.2 hm hcd.1 hpc)
  · have hown : X.d.s.own X.t = false := by simpa using hcd.2
    obtain ⟨hok, hlim, hcov, hrsp, hrdi⟩ := ok_TGc
    exact (grow_leaf hG H.toLPre (A := stored) (B := gret) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl
      hA hown ok_T_r14.2 hok hlim hcov hrsp hrdi hm hpc).bind fun st'' h ↦
      h.elim (fun ⟨_, hR⟩ ↦ (gret_grow hp H hR).bind fun st3 h3 ↦ fromGrow st3 h3)
        fun h ↦ .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
