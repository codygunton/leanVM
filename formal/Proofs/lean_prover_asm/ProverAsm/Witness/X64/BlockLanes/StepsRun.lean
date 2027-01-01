module

public import ProverAsm.Witness.X64.BlockLanes.StepsFree

/-!
# `block_lanes_into`'s body, from the entry to the return

`rounds`: the loop of rounds, from a round's start to the frees, by the rounds left. `bl_run`: from
the entry, the function returns with `BlockLanesPost`, or a failed allocation ends in a stop
entry.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.BlockLanes (BlLanesSpec)
open ProverAsm.Contract.KeccakGkr (BlockLanesPost)

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The loop of rounds**: from a round's start, the frees. -/
theorem rounds {rt : Runtime} (hp : Placed code k) (hx : Ok x) (hls : BlLanesSpec x.S')
    (hlin : ProverAsm.Statement.Keccak.LinearSpec) (hcpy : x.tag = true → MemcpySpec rt x.S') :
    ∀ n (g : Nat → BitVec 64) (st : MachineState),
      At2 k x.m0 48 x.Out (Hs x) (c460 x.tag) (P460 x) g st (rtRel x.σ0.own) → x.last - rnd g ≤ n →
      Eventually (step1 Host.exe) (fun st' ↦
        (∃ g', At2 k x.m0 48 x.Out (Hs x) (c618 x.tag) (P618 x) g' st' (rtRel x.σ0.own))) st
  | n, g, st, hA, hn => by
    have hrl : rnd g ≤ x.last := hA.p.2.2.1
    refine (c460_step hp hx hlin hcpy hA).bind fun st1 h1 ↦ ?_
    obtain ⟨g1, hA1, -, hr1⟩ := h1
    have latch : ∀ {g2 : Nat → BitVec 64} {st2 : MachineState},
        At2 k x.m0 48 x.Out (Hs x) (c452 x.tag) (P617 x) g2 st2 (rtRel x.σ0.own) → rnd g2 = rnd g →
        Eventually (step1 Host.exe) (fun st' ↦
          (∃ g', At2 k x.m0 48 x.Out (Hs x) (c618 x.tag) (P618 x) g' st' (rtRel x.σ0.own))) st2 :=
      fun hA2 hr2 ↦ (c452_step hp hx hA2).bind fun st3 h3 ↦ by
        rcases h3 with h | ⟨g3, hA3, hr3⟩
        · exact .done _ h
        · have hle : rnd g3 ≤ x.last := hA3.p.2.2.1
          cases n with
          | zero => omega
          | succ n => exact rounds hp hx hls hlin hcpy n g3 st3 hA3 (by omega)
    refine (c590_step hp hx hls hA1).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, hA2, hr2⟩ | ⟨g2, hA2, hr2⟩
    · exact latch hA2 (hr2.trans hr1)
    · exact (c617_step hp hx hA2).bind fun st3 ⟨g3, hA3, hr3⟩ ↦
        latch hA3 (hr3.trans (hr2.trans hr1))

/-- **A failed allocation of `block_lanes_into`, named**, on the run from `s0`: the machine is at `handle_error`
(`FailStop`) after a call of `malloc` or `calloc` on that run, returning to some `e`, answered `0`. -/
def BlFail (s0 st : MachineState) : Prop :=
  FailStop st ∧ ∃ e, AnsweredVia s0 "malloc" e (· = 0) (fun _ _ ↦ True) st ∨
    AnsweredVia s0 "calloc" e (· = 0) (fun _ _ ↦ True) st

/-- **`block_lanes_into`'s body, its failures named**: from the entry, the function returns with
`BlockLanesPost`, or its `malloc` of the buffer or a `calloc` of the state or of `u` answered `0` and the run is at
`handle_error` (`BlFail`). -/
theorem bl_runN (hp : Placed code k) (hx : Ok x) (hms : MallocSpec x.rt x.S')
    (hcs : CallocSpec x.rt x.S') (hfs : FreeSpec x.rt x.S') (hls : BlLanesSpec x.S')
    (hlin : ProverAsm.Statement.Keccak.LinearSpec) (hcpy : x.tag = true → MemcpySpec x.rt x.S') (hslice : BlSliceSpec k) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧
        BlockLanesPost x.rt x.S x.σ0 x.depth x.sl x.m0 st.data) ∨ BlFail ⟨x.m0, Host.addrOf k⟩ st)
      ⟨x.m0, Host.addrOf k⟩ := by
  -- from the frees to the return
  have tail : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k x.m0 48 x.Out (Hs x) (c618 x.tag) (P618 x) g st (rtRel x.σ0.own) →
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧
          BlockLanesPost x.rt x.S x.σ0 x.depth x.sl x.m0 st.data) ∨ BlFail ⟨x.m0, Host.addrOf k⟩ st) st :=
    fun hA ↦ (c618_step hp hx hfs hA).bind fun _ ⟨_, hA1⟩ ↦
      (c624_step hp hx hfs hA1).bind fun _ ⟨_, hA2⟩ ↦
        (c626_exit hp hx hA2).mono fun _ h ↦ .inl h
  refine (eventually_reaches (to_c10 hp hx)).bind fun _ ⟨⟨_, h10⟩, r10⟩ ↦ ?_
  refine (eventually_reaches (c10_step hp hx h10)).bind fun _ ⟨⟨_, h19⟩, r19⟩ ↦ ?_
  refine (c19_stepR hp hx hms h19).bind fun _ ⟨_, h36, m36⟩ ↦ ?_
  have m36' := m36.pre (r10.trans r19)
  refine (eventually_reaches (c36_stepR hp hx h36)).bind fun _ ⟨h, r39⟩ ↦ ?_
  rcases h with ⟨hs, h0, hr⟩ | ⟨_, h39⟩
  · exact .done _ (.inr ⟨hs, _, .inl (CallAnswered.answered (by rwa [h0] at m36') hr)⟩)
  refine (c39_stepR hp hx hcs h39).bind fun _ ⟨_, h49, m49⟩ ↦ ?_
  have m49' := m49.pre (m36'.reaches.trans r39)
  refine (c49_stepR hp hx hcs h49).bind fun _ h ↦ ?_
  rcases h with ⟨hs, h0, hr⟩ | ⟨_, h56, m56⟩
  · exact .done _ (.inr ⟨hs, _, .inr (CallAnswered.answered (by rwa [h0] at m49') hr)⟩)
  have m56' := m56.pre m49'.reaches
  refine (c56_stepR hp hx h56).bind fun _ h ↦ ?_
  rcases h with ⟨hs, h0, hr⟩ | ⟨_, h62⟩
  · exact .done _ (.inr ⟨hs, _, .inr (CallAnswered.answered (by rwa [h0] at m56') hr)⟩)
  refine (c62_step hx hslice h62).bind fun _ h372 ↦ ?_
  refine (c372_step hp hx hls hcpy h372).bind fun _ ⟨_, h429⟩ ↦ ?_
  refine (c429_step hp hx h429).bind fun _ h ↦ ?_
  rcases h with ⟨_, h618⟩ | ⟨g', h460, -⟩
  · exact tail h618
  · refine (rounds hp hx hls hlin hcpy _ g' _ h460 le_rfl).bind fun _ ⟨_, h618⟩ ↦ tail h618

/-- **`block_lanes_into`'s body**: from the entry, the function returns with
`BlockLanesPost`, or a failed allocation ends in a stop entry. -/
theorem bl_run (hp : Placed code k) (hx : Ok x) (hms : MallocSpec x.rt x.S')
    (hcs : CallocSpec x.rt x.S') (hfs : FreeSpec x.rt x.S') (hls : BlLanesSpec x.S')
    (hlin : ProverAsm.Statement.Keccak.LinearSpec) (hcpy : x.tag = true → MemcpySpec x.rt x.S') (hslice : BlSliceSpec k) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧
        BlockLanesPost x.rt x.S x.σ0 x.depth x.sl x.m0 st.data) ∨ FailStop st)
      ⟨x.m0, Host.addrOf k⟩ :=
  (bl_runN hp hx hms hcs hfs hls hlin hcpy hslice).mono fun _ h ↦ h.imp_right (·.1)

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
