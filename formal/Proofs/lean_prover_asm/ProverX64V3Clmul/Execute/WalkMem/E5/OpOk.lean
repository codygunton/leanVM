module

public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.Run
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): `OpOk 5` around the inlined `keccak_f`

The handler (`.LBB484_586`, 3497, entry `5` of `.LJTI484_2`) computes the 17 read cells, reads them
(`Machine::read`), calls `keccak_input`, pushes the lanes on `keccak_steps`, runs the inlined
`keccak_f` (directives 4237 to 4718, `Rounds.rounds_run`) and writes the output cells and the row.

`AroundOk`: the handler's obligation with the inlined `keccak_f` given by its contract: from the
entry in `OpPre`, the machine reaches `OpPost`, or directive 4237 in `RoundsPre` with the lanes
`a`, from where every state at 4718 in `RoundsPost` reaches `OpPost`. `opOk_keccak`: with
`rounds_run`, it makes `OpOk 5`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open Rounds (RoundsPre RoundsPost rounds_run)

@[expose] public section

variable [Host]

/-- **The `KECCAK` handler but its inlined `keccak_f`**: from the entry (3497) in `OpPre`, the
machine reaches `OpPost` (an error exit or a stop on the way), or directive 4237 with the lanes `a`
in the frame's slots (`RoundsPre`), from where each state at 4718 after the rounds
(`RoundsPost`) reaches `OpPost`. -/
def AroundOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s L op m, c.K = K → c.rt = rt → c.S = S →
    opTag op = 5 → OpPre c s L op m →
    Eventually (step1 Host.exe) (fun st ↦ OpPost c k s L op m st ∨
      (st.pc = Host.addrOf (k + 4237) ∧ ∃ a : KeccakState, RoundsPre st.data a ∧
        ∀ st' : MachineState, st'.pc = Host.addrOf (k + 4718) → RoundsPost st.data a st' →
          Eventually (step1 Host.exe) (OpPost c k s L op m) st'))
      ⟨m, Host.addrOf (k + 3497)⟩

/-- **`KECCAK`'s handler meets `OpOk 5`**, from the handler around its inlined `keccak_f`. -/
theorem opOk_keccak {K : MemWalkKit} {rt : Runtime} {S : Nat} (h : AroundOk K rt S) :
    OpOk K rt S 5 := by
  intro k hp c s L op m hK hrt hS ht hpre
  refine (h k hp c s L op m hK hrt hS ht hpre).bind ?_
  rintro ⟨d, pc⟩ (hpost | ⟨hpc, a, hR, hcont⟩)
  · exact .done _ hpost
  · dsimp only at hpc
    subst hpc
    exact (rounds_run hp hR).bind fun st' ⟨h1, h2⟩ ↦ hcont st' h1 h2

end

#guard_axioms opOk_keccak

end ProverX64V3Clmul.Execute.WalkMem.E5
