module

public import ProverAsm.Commit.X64.Keep.Finish
public import ProverAsm.Runtime.Hole

/-!
# The hole unmapped before the first window

`holeJ J` is the builder's state `J` and, before the first window, no byte of the hole mapped (`HoleUnmapped`). The
sink's model places the claims' flags in the hole, and the sink's code realizes its steps from memory where that
place is unmapped: at the first window's call, since `transform`'s contract does not say that it leaves the hole
alone. After that window the real flags are allocated and no step allocates again.

`J`'s bridge facts carry over: the hole is unmapped at the pins' entry (`JStart.hole`: `CommitPre`'s `HoleUnmapped`,
`PinStart`'s `HoleKept`); a walk changes only bytes mapped at the start (`JFrame.hole`); `free` leaves the hole alone
(`JFree.hole`); every other fact is `J`'s own.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle LeanVM.Parameters

@[expose] public section

/-- **`J`, and the hole unmapped before the first window.** -/
def holeJ (J : JRel) : JRel := fun os i σ lines d => J os i σ lines d ∧ (i = 0 → HoleUnmapped d.dmem)

section
variable [Kraken.Labels] {rt : Runtime} {Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {j : SinkJob} {J : JRel}
  {H : DataMem → List (BitVec 64 × Nat)}

omit [Kraken.Labels] in
theorem JFrame.hole (h : JFrame σ0 T sc m0 J) (h0 : HoleUnmapped m0.dmem) : JFrame σ0 T sc m0 (holeJ J) :=
  fun os i σ lines d d' ⟨hJ, hH⟩ hk hs => ⟨h os i σ lines d d' hJ hk hs, fun hi p hp => by
    rw [hs p fun hR => by
      have := hR.1.2.1
      rw [Option.isNone_iff_eq_none.mp (h0 p hp)] at this
      cases this]
    exact hH hi p hp⟩

theorem JFree.hole (h : JFree rt Sr σ0 T sc m0 J) : JFree rt Sr σ0 T sc m0 (holeJ J) :=
  fun os i σ σ' lines d d' bb G ⟨hJ, hH⟩ hbb hfb hG hsc hpost hkeep hhole =>
    ⟨h os i σ σ' lines d d' bb G hJ hbb hfb hG hsc hpost hkeep hhole, fun hi => (hH hi).of_kept hhole⟩

theorem JStart.hole {J : JPins → JRel} (h : JStart rt σ0 T pool wp cell lanes sc m0 J) (h0 : HoleUnmapped m0.dmem) :
    JStart rt σ0 T pool wp cell lanes sc m0 fun pin => holeJ (J pin) :=
  fun pin σ d hps => ⟨h pin σ d hps, fun _ => h0.of_kept hps.2.2.2.2.2.2.2.2.2.2.1⟩

omit [Kraken.Labels] in
theorem JFinish.hole (h : JFinish σ0 T sc lanes m0 msg J) : JFinish σ0 T sc lanes m0 msg (holeJ J) :=
  fun bb ev tb b σ lines d hb hbb hJ => h bb ev tb b σ lines d hb hbb hJ.1

theorem SinkFoot.hole (h : SinkFoot σ0 T sc m0 msg j J) : SinkFoot σ0 T sc m0 msg j (holeJ J) :=
  fun b w buf ev tb σ lines d bs dd hb hw hwb hJ => h b w buf ev tb σ lines d bs dd hb hw hwb hJ.1

theorem SinkStep.hole (h : SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H J) :
    SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H (holeJ J) :=
  fun b w buf ev tb σ σ' lines lines' d d' bs dd hb hw hwb hsp hrt hfb hlb hJ hbl hs hD hso hk hH =>
    ⟨h b w buf ev tb σ σ' lines lines' d d' bs dd hb hw hwb hsp hrt hfb hlb hJ.1 hbl hs hD hso hk hH,
      fun hi => absurd hi (Nat.succ_ne_zero _)⟩

end

theorem SinkReady.hole [Host] {rt : Runtime} {Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 : MachineData} {j : SinkJob} {Jb : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {J : JRel}
    (h : SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J) :
    SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (holeJ J) :=
  fun b w buf ev tb σ lines d hb hw hwb hsp hdi hro henv hrt hfb hlb hft hJ =>
    h b w buf ev tb σ lines d hb hw hwb hsp hdi hro henv hrt hfb hlb hft hJ.1

end

end ProverAsm.Commit.X64.Keep
