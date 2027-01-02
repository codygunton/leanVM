module

public import ProverAsm.Commit.X64.Keep.CommitField
import ProverAsm.Heavy

/-!
# The commitment's run through its first call of `transform`

`transform_from_call`: from a state with all premises of `transform`'s contract (`TransformCall`), the run of
`transform`, with the Merkle sink, to its return (`TransformReturn`) or to a stop.

`commit_through_transform`: from the commitment's start to that return. The run reaches the entry of `transform`, or it
stops for one of the reasons of `KeepStop`. From the entry on, a stop can only be inside `transform`.

The pool's contract, `DrainSpec`, lets each allocation in a claim fail, also where the heap has room. The Merkle sink
allocates in its claims. So this contract alone does not exclude the stop inside `transform`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit (TransformSpecOnce)
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Contract.Commit.Room

@[expose] public section

/-- **The return of `transform` from the commitment's call** `d`, in the state `d'`: `transform`'s postcondition for one
window and the Merkle sink's job at the builder's blocks `pin`, and the hole left alone. -/
def TransformReturn [Host] (rt : Runtime) (Sr lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 d d' : MachineData) : Prop :=
  ∃ (b w : Nat) (buf : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (cx : Ctx) (pin : JPins)
    (a : BitVec 64), b ≤ 1 ∧ 0 < w ∧ w ≤ 2 ^ b ∧
    (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
    TransformPost rt Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf)
      (readJobP cx σ0 T sc lanes m0 msg pin a) (readHeap lanes m0 pin) d d' ∧ HoleKept d d'

end

public section

section
variable [Host] {rt : Runtime} {S0 Sw : Nat} {cell tb : BitVec 64} {off : Nat}

/-- **`transform` from the commitment's call**: its return, or a stop. -/
theorem transform_from_call {Sr Ss lanes : Nat} (htr : TransformSpecOnce InHole rt Sr Ss cell tb off) {σ0 : RtState}
    {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData} (htb : sc.tbs 0 = tb)
    (hoff : sc.off = off) {s : MachineState} (hpc : s.pc = Kraken.label! transformLabel)
    (hc : TransformCall rt Sr Ss lanes σ0 T pool wp cell sc msg m0 s.data) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧
      TransformReturn rt Sr lanes σ0 T pool wp cell sc msg m0 s.data st.data) ∨ AtStop st) s := by
  obtain ⟨b, w, buf, σ, lines, cx, pin, a, hb, hw0, hwb, -, hps, hsink, hst, hcomp, hfr, hpre⟩ := hc
  obtain ⟨d, pc⟩ := s
  change pc = _ at hpc
  subst hpc
  exact (htr σ T pool wp { sc with lines := lines } (keepArgs m0 msg b w buf) _ _ _ htb hoff hsink hst hcomp hfr d
    hpre).mono fun _ => Or.imp_left fun ⟨h1, h2, h3, h4, _⟩ =>
      ⟨h1, h2, b, w, buf, σ, lines, cx, pin, a, hb, hw0, hwb, hps, h3, h4⟩

/-- **The commitment's run through its first call of `transform`**, for the placed code: from `commit_field`'s start to
the entry of `transform`, or to a stop of `KeepStop` (`commit_to_transformAt`). From the entry the run goes on to the
return of `transform`, at 3568, or to a stop inside it. The premises are the runtime's contracts, `drain`'s
among them (`RuntimeContracts`). -/
theorem commit_through_transform (hP : CodePlaced commitCode) {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hb : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw)
    {R : Nat → Runtime} {F : Prop} {a : Nat}
    (hrooms : Rooms R F S0) (hw : Weaker (R a) rt) (hfree : ∀ a, FreeSpec (R a) S0) {S : Nat}
    (hS : commitStack S0 ≤ S) {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K}
    {m : MachineData} (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (h : CommitPre (R (commitRoom m + a)) S σ0 T pool wp cell sc proveCommitLoc msg m)
    (ho : KeepTls S σ0 T pool wp cell sc msg m) (hI : ImageSource S σ0 T cell sc m) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Kraken.label! transformLabel ∧
      TransformCall rt (transformStack S0) (sinkStack S0) 4 σ0 T pool wp cell sc msg m s.data ∧
      Eventually (step1 Host.exe) (fun st => (st.pc = Host.addrOf (k + 3568) ∧
        TransformReturn rt (transformStack S0) 4 σ0 T pool wp cell sc msg m s.data st.data) ∨ AtStop st) s) ∨
          KeepStop F m s) ⟨m, Host.addrOf (k + 3267)⟩ := by
  have htr := transform_code (CommitCode.of_placed hP) hR hb hbc hSw
  obtain ⟨⟨-, -, hmc, -, hms, -, -, hcal, -⟩, -, -⟩ := hR
  exact (commit_to_transformAt hP hp hrooms hw (Nat.le_of_eq hb) hmc hms hcal hfree hS h ho hI).mono fun s =>
    Or.imp_left fun ⟨h1, h2, h3, _⟩ => ⟨h1, h3, (transform_from_call htr htb hoff h1 h3).mono fun _ =>
      Or.imp_left fun ⟨g1, _, g3⟩ => ⟨g1.trans h2, g3⟩⟩

end

end

#guard_axioms transform_from_call
#guard_axioms commit_through_transform

end ProverAsm.Commit.X64.Keep
