module

public import ProverX64V3Clmul.Execute.Ends.BasicDef

/-!
# Part of `Drop` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.Ends.Drop`:
`R_sub_add`, `Base`, `CS`.
-/

namespace ProverX64V3Clmul.Execute.Ends

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The callees' stack below a frame at `R`: `Sc` bytes and the calls' return slot. -/
def CS (R : BitVec 64) (Sc : Nat) (p : BitVec 64) : Prop :=
  InRange (R - BitVec.ofNat 64 (Sc + 8)) (Sc + 8) p

/-- **What an exit needs of the loop's state `me`**: RSP `R`, the direction flag clear, the
runtime's precondition for calls with `Sc` bytes of stack; the frame (`F` bytes from `R - 8`) data
memory, not wrapping, none the runtime's, apart from its GOT slots; the loop's blocks `bl` live,
pairwise apart, of positive size, none the runtime's, apart from the frame and the callees'
stack. -/
structure Base [Kraken.Labels] (rt : Runtime) (Sc F : Nat) (R : BitVec 64) (σ : RtState)
    (bl : List Region) (me : MachineData) : Prop where
  rsp : rspOf me = R
  df : me.df = false
  rt : RtPre rt (Sc + 8) σ me
  frameLe : 16 ≤ F
  frameNoWrap : NoWrap (R - 8#64) F
  frameMapped : Mapped me.dmem (R - 8#64) F
  frameOwn : ∀ p, InRange (R - 8#64) F p → ¬ σ.own p
  frameGot : GotApart (R - 8#64) F
  live : BlocksLive σ me.dmem bl
  disj : bl.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2
  pos : ∀ b ∈ bl, 0 < b.2
  own : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬ σ.own p
  frame : ∀ b ∈ bl, Apart b.1 b.2 (R - 8#64) F
  stack : ∀ b ∈ bl, Apart b.1 b.2 (R - BitVec.ofNat 64 (Sc + 8)) (Sc + 8)

end

public section
variable [Kraken.Labels] {rt : Runtime} {Sc F : Nat} {R : BitVec 64} {σ σ' : RtState}
  {bl d : List Region} {me m : MachineData} {EW X : BitVec 64 → Prop}

omit [Kraken.Labels] in
/-- `R - 8 + 8 = R`. -/
theorem R_sub_add (R : BitVec 64) : R - 8#64 + BitVec.ofInt 64 8 = R := by
  rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

end

end ProverX64V3Clmul.Execute.Ends
