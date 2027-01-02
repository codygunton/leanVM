module

public import ProverAsm.Contract.Commit.Room
public import ProverAsm.Commit.X64.Absorb.OnceInit
import ProverAsm.Heavy

/-!
# The heap after the call that allocates the flags

`OnceInitPost` says that `initialize` keeps each live block and that the flags' block is new. It does not say that no
other block is new. The contract of a sink asks for this. The closure's post has it (`ClosurePost`: the new state's list
is the block and the old list).

- `callRet_live`: `OnceInitPost`'s facts with that list. `back_post` is applied to a runtime whose invariant also says
  that its state is the old one or has one block more (`growRt`), so its proof is not done again.
- `once_call_run`: from the entry of `Once::call` to its return, by the program's own steps, from the contracts of
  `Once::call` and the closure.
-/

namespace ProverAsm.Commit.X64.OnceInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit
open ProverAsm.Commit.X64.Once (closureFrame ClosurePost ClosureAt)

@[expose] public section

/-- The runtime `rt` at the states that are `σ` or have one block of `n` bytes more. -/
def growRt (rt : Runtime) (σ : RtState) (n : Nat) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ1 d := rt.Inv σ1 d ∧ (σ1 = σ ∨ ∃ p, σ1.live = (p, n) :: σ.live)
  inv_frame σ1 d d' h hd := ⟨rt.inv_frame σ1 d d' h.1 hd, h.2⟩
  inv_rec σ1 d h := rt.inv_rec σ1 d h.1
  inv_tls σ1 σ2 d h1 h2 := rt.inv_tls σ1 σ2 d h1.1 h2.1

section
variable [Host] {rt : Runtime} {Sc n : Nat} {σ : RtState} {m0 : MachineData}

/-- **`Once::call` on no flags returned**: what `OnceInitPost` says, and that the flags' block `(f, n)` is the only new
one. -/
theorem callRet_live (h : OnceInitPre rt (initStack Sc) σ n none m0) {st2 st3 : MachineState}
    (a : AtCall m0 st2.data) (hr : RetOf (CallRet rt Sc n σ m0) st2.data st3) :
    ∃ σ' f, RtPost rt (initStack Sc) σ σ' (InRange (reg m0 .rdi) 24) m0 st3.data ∧
      (∀ x, InRange (reg m0 .rdi) 24 x → ¬ σ'.own x) ∧ σ'.live = (f, n) :: σ.live ∧
      OnceLockAt st3.data.dmem (reg m0 .rdi) (some (f, n)) ∧ Fresh (initStack Sc) σ σ' m0 st3.data f n ∧
      HoleKept m0 st3.data := by
  obtain ⟨-, -, hsv, hdf, hpost3, -⟩ := hr
  obtain ⟨m1, m2, hcb, -, hpost, hk23, hw0, hs23⟩ := hpost3 (once_pre h a).2.2.2.1
  have hp : OnceInitPre (growRt rt σ n) (initStack Sc) σ n none m0 := by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    exact ⟨⟨h1, ⟨h2, .inl rfl⟩, h3⟩, h4⟩
  have hc : OnceCallback (growRt rt σ n) (Sc + closureFrame) σ st2.data m1 := by
    obtain ⟨c1, c2, c3, c4, c5, c6, ⟨c7, c8, c9⟩⟩ := hcb
    exact ⟨c1, c2, c3, c4, c5, c6, c7, ⟨c8, .inl rfl⟩, c9⟩
  have hq : ClosurePost (growRt rt σ n) Sc σ (off (stackBelow m0 48) 24) (reg m0 .rdi) n m1 m2 := by
    obtain ⟨e1, σ1, p, ⟨q1, q2, q3⟩, q4, q5, q6, q7⟩ := hpost
    exact ⟨e1, σ1, p, ⟨q1, ⟨q2, .inr ⟨p, q6⟩⟩, q3⟩, q4, q5, q6, q7⟩
  obtain ⟨σ', ⟨f, n'⟩, ⟨r1, ⟨r2, r3⟩, r4⟩, hno, -, -, hlock, hnew, -, hhole⟩ :=
    back_post (rt := growRt rt σ n) hp a hsv hdf hc hq hk23 hw0 hs23
  obtain ⟨hn, -, hfr⟩ := hnew rfl
  change n' = n at hn
  subst hn
  have hlive : σ'.live = (f, n') :: σ.live := by
    rcases r3 with rfl | ⟨p, hp⟩
    · exact absurd hfr.2.1 hfr.2.2
    · have hf := hfr.2.1
      rw [hp] at hf
      rcases List.mem_cons.mp hf with e | hf
      · rw [hp, ← e]
      · exact absurd hf hfr.2.2
  exact ⟨σ', f, ⟨r1, r2, r4⟩, hno, hlive, hlock, hfr, hhole⟩

/-- `Once::call`'s return at a runtime with a weaker invariant. -/
theorem CallRet.weak {rt rt' : Runtime} (hw : Room.Weaker rt' rt) {Sc n : Nat} {σ : RtState}
    {m0 m m' : MachineData} (h : CallRet rt' Sc n σ m0 m m') : CallRet rt Sc n σ m0 m m' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun hc ↦ ?_, h4⟩
  obtain ⟨m1, m2, ⟨c1, c2, c3, c4, c5, c6, ⟨c7, c8, c9⟩⟩, hr, ⟨e1, σ1, p, ⟨q1, q2, q3⟩, q4⟩, h5⟩ := h3 hc
  exact ⟨m1, m2, ⟨c1, c2, c3, c4, c5, c6, ⟨c7, hw _ _ c8, c9⟩⟩, hr, ⟨e1, σ1, p, ⟨q1, hw _ _ q2, q3⟩, q4⟩, h5⟩

/-- **`Once::call`, by the program's own steps**, from its entry (`AtCall`) to its return, from its contract and the
closure's at the state `σ`. It stops only in `Stp`. -/
theorem once_call_run {Stp : MachineState → Prop} (honce : OnceCallSpec rt (Sc + closureFrame)) (hcl : ClosureAt rt Sc σ n Stp)
    (hz : reg m0 .rsi ≠ 0) (h : OnceInitPre rt (initStack Sc) σ n none m0) {st2 : MachineState}
    (a : AtCall m0 st2.data) (hpc : st2.pc = Kraken.label! onceCallLabel) :
    Eventually (step1 Host.exe) (fun st ↦ RetOf (CallRet rt Sc n σ m0) st2.data st ∨ (AtStop st ∧ Stp st)) st2 := by
  refine eventually_at hpc (honce Stp σ (Kraken.label! claimOnceClosureLabel) (fun m ↦ m = st2.data)
    (fun _ m1 m2 ↦ ClosurePost rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rdi) n m1 m2) ?_ st2.data
    (by obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := once_pre h a
        exact ⟨rfl, h1, h2, h3, .inl h4, h5, h6, h7, h8, h9⟩))
  rintro m rfl m1 hcb1
  exact (hcl (off (stackBelow m0 48) 24) (reg m0 .rsi) (reg m0 .rdi) m1 hz (closure_pre h a hcb1)).mono fun st h' ↦
    h'.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, closure_ret h a hcb1 h3, h3⟩

/-- **`OnceLock::initialize` with its stops**, on a word `3`, from `Once::call`'s contract and the closure's at the state
`σ`: it stops only in `Stp`. -/
theorem once_init_stops {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code k)
    {Stp : MachineState → Prop} (honce : OnceCallSpec rt (Sc + closureFrame)) (hcl : ClosureAt rt Sc σ n Stp)
    (hz : reg m0 .rsi ≠ 0) (h : OnceInitPre rt (initStack Sc) σ n none m0) :
    Eventually (step1 Host.exe)
      (fun st ↦ RetOf (OnceInitPost rt (initStack Sc) σ n none) m0 st ∨ (AtStop st ∧ Stp st))
      ⟨m0, Kraken.label! onceInitLabel⟩ :=
  once_init_run (Stp := fun st ↦ AtStop st ∧ Stp st) hp h (fun _ _ h ↦ Kraken.Effects.AllAcc.step1 h)
    fun _ _ a hpc ↦ once_call_run honce hcl hz h a hpc

end

end

#guard_axioms callRet_live
#guard_axioms once_call_run
#guard_axioms once_init_stops

end ProverAsm.Commit.X64.OnceInit
