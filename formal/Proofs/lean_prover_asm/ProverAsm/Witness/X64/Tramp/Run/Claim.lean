module

public import ProverAsm.Witness.X64.Tramp.Run.Loop
public import ProverAsm.Witness.X64.Tramp.Run.Free
public import ProverAsm.Witness.X64.Tramp.Slice.Spec
public import ProverAsm.Witness.X64.Tramp.Round.Spec
public import ProverAsm.Witness.X64.Tramp.Pad

/-!
# `run`'s trampoline on a claim

The pieces, cut by cut, joined to the claim's walk (`AllocGo`), each of whose segments ends at a call of the
allocator:

- `block_step`: a block task between its allocations and its frees (`c98` to `c26`), inside a segment: the inputs
  sliced
  (`SliceSpec`), segment `0`, the rounds and their segments;
- `task_go`: a task, from the loop's head to its end (`c34`): a task below `written` has four calls, `calloc` twice
  and `free` twice,
  and holds no block after them; a task past the inputs has the padding (`PadSpec`) and no call;
- `claim_go`: the claim's tasks, `segs` calls;
- `run_go`: from the trampoline's entry to the return with `RunPost`, the claim holding no block.

`SliceSpec`, `RoundSpec`, `PadSpec` and `LanesSpec` are the pieces' theorems; `positions::linear`'s is the hypothesis
`hlin`.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (LanesSpec)
open ProverAsm.Witness.X64.Linear (LinearSpecIn)
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx} {tb : BitVec 64} {stop : MachineState → Prop} {E : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **A block task between its calls of the allocator**, from `block`'s first loop to the frees. -/
theorem block_step (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.rt x.S') (hlin : LinearSpecIn) {g : Nat →
    BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c98 (P98 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g)) (fun st' ↦ x.Ran (blks g) st st' ∧
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g' st' (rtRel x.Oth) ∧ LowEq g g') st := by
  refine (c98_step hx (Slice.slice_spec hp) hA).bindR fun st1 ⟨hA1, r1⟩ ↦ ?_
  refine (c507_step hp hx hls hA1).bindR fun st2 ⟨g2, hA2, he2, r2⟩ ↦ ?_
  have h2 := c557_step hp hx hA2
  rw [he2.blks] at h2
  refine h2.bindR fun st3 ⟨r3, h3⟩ ↦ ?_
  rcases h3 with ⟨g3, hA3, he3, -⟩ | ⟨-, g3, hA3, he3⟩
  · have h4 := rounds_step hp hx hls (Round.roundSpec hp hlin) _ g3 st3 hA3 le_rfl
    rw [(he2.trans he3).blks] at h4
    exact h4.monoR fun st4 ⟨r4, g4, hA4, he4⟩ ↦
      ⟨((r1.trans r2).trans r3).trans r4, g4, hA4, (he2.trans he3).trans he4⟩
  · exact .done _ ⟨(r1.trans r2).trans r3, g3, hA3, he2.trans he3⟩

/-- What the claim's walk ends with: no block held, the return with `RunPost`. -/
def GoEnd (x : Ctx) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  bs = [] ∧ st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧ RunPost x st.data

/-- **The rest of the claim's walk** from `st`, the claim holding `bs`, with `n` more calls of the allocator. -/
abbrev Go (x : Ctx) (tb : BitVec 64) (stop : MachineState → Prop) (n : Nat) (bs : List (BitVec 64 × Nat))
    (st : MachineState) : Prop :=
  AllocGo x.rt x.S tb x.R x.W x.m0 (fun _ _ ↦ True) stop (GoEnd x) n bs st

/-- `Go` to any end `E`. -/
abbrev GoTo (x : Ctx) (tb : BitVec 64) (stop : MachineState → Prop) (E : List (BitVec 64 × Nat) → MachineState → Prop) (n : Nat)
    (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  AllocGo x.rt x.S tb x.R x.W x.m0 (fun _ _ ↦ True) stop E n bs st

/-- A run to a call of the allocator, and the walk from each state that its return allows. -/
theorem Go.call {n : Nat} {bs : List (BitVec 64 × Nat)} {st : MachineState} {G : List (BitVec 64 × Nat) →
    MachineState → Prop}
    (h : Eventually (x.tr bs) (fun st' ↦ stop st' ∨ AtCall x tb bs G st st') st)
    (hG : ∀ bs' st', G bs' st' → GoTo x tb stop E n bs' st') : GoTo x tb stop E (n + 1) bs st := by
  rw [GoTo, AllocGo]
  exact h.monoR fun st1 h1 ↦ h1.imp_right fun ⟨hr, hc⟩ ↦ ⟨hr, hc.mono fun bs' st' h2 ↦ ⟨trivial, hG bs' st' h2⟩⟩

/-- **A block task's two frees**, to the task's end. -/
theorem frees_go (hp : Placed code k) (hx : Ok x) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g st (rtRel x.Oth))
    (cont : ∀ g' st', At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g' st' (rtRel x.Oth) → g' 25 = g 25 → GoTo x tb stop E n [] st') :
    GoTo x tb stop E (n + 2) (blks g) st := by
  refine Go.call ((c26_step hp hx hA).monoR fun _ h ↦ .inr h) fun bs4 st4 ⟨g4, hA4, e4, hb4⟩ ↦ ?_
  rw [hb4]
  refine Go.call ((c32_step hp hx hA4).monoR fun _ h ↦ .inr h) fun bs5 st5 ⟨g5, hA5, e5, hb5⟩ ↦ ?_
  rw [hb5]
  exact cont g5 st5 hA5 (e5.trans e4)

/-- **A block task's calls**, from the first one's return: the second allocation, the block, the two frees. -/
theorem blockTask_go (hstop : ∀ st, ClaimNull (runCalls k) st → stop st) (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.rt x.S')
    (hlin : LinearSpecIn) {n : Nat} {bs : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c88 (P88 x bs) g st (rtRel x.Oth))
    (cont : ∀ g' st', At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g' st' (rtRel x.Oth) → g' 25 = g 25 → GoTo x tb stop E n
        [] st') :
    GoTo x tb stop E (n + 3) bs st := by
  refine Go.call ((c88_step hp hx hA).monoR fun _ h ↦ h.imp_left (hstop _)) fun bs1 st1 ⟨g1, hA1, e1⟩ ↦ ?_
  refine AllocGo.run ((c94_step hp hx hA1).bindR fun st2 h2 ↦ ?_)
  rcases h2 with h2 | ⟨r2, g2, hA2, e2, rfl⟩
  · exact .done _ (.inl (hstop _ h2))
  refine (block_step hp hx hls hlin hA2).monoR fun st3 ⟨r3, g3, hA3, he3⟩ ↦ ?_
  refine .inr ⟨r2.trans r3, ?_⟩
  rw [← he3.blks]
  exact frees_go hp hx hA3 fun g5 st5 hA5 e5 ↦ cont g5 st5 hA5 (by rw [e5, he3 25 (by decide), e2, e1])

/-- **A task**, from the loop's head to its end: four calls below `written`, else none. -/
theorem task_go (hstop : ∀ st, ClaimNull (runCalls k) st → stop st) (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.rt x.S')
    (hlin : LinearSpecIn) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st (rtRel x.Oth))
    (cont : ∀ g' st', At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g' st' (rtRel x.Oth) → g' 25 = g 25 → GoTo x tb stop E n
        [] st') :
    GoTo x tb stop E (n + if (g 25).toNat < x.written then 4 else 0) [] st := by
  split
  · rename_i hw
    refine Go.call (G := fun bs' st2 ↦ ∃ g', At2 k x.m0 48 x.Out (Hh x) c88 (P88 x bs') g' st2 (rtRel x.Oth) ∧
        g' 25 = g 25)
      ((head_step (tb := tb) hp hx hA).monoR fun st1 h1 ↦ ?_) fun bs1 st1 ⟨g1, hA1, e1⟩ ↦
      blockTask_go hstop hp hx hls hlin hA1 fun g' st' h e ↦ cont g' st' h (e.trans e1)
    rcases h1 with ⟨g1, hA1, e1, -⟩ | ⟨-, h1⟩
    · have h2 := hA1.p.2
      rw [e1] at h2; omega
    · exact .inr h1
  · rename_i hw
    refine AllocGo.run ((head_step (tb := tb) hp hx hA).bindR fun st1 h1 ↦ ?_)
    rcases h1 with ⟨g1, hA1, e1, r1⟩ | ⟨h1, -⟩
    · exact (pad_step hx (pad_spec hp (by have := hx.budget; omega)) hA1).monoR fun st2 ⟨hA2, r2⟩ ↦
        .inr ⟨r1.trans r2, cont g1 st2 hA2 e1⟩
    · exact absurd h1 hw

/-- The calls of the allocator of the claim's tasks from `t` on. -/
def segs (x : Ctx) (t : Nat) : Nat := 4 * (min x.stop x.written - t)

/-- **The claim's tasks**, from the loop's head to the return. -/
theorem claim_go (hstop : ∀ st, ClaimNull (runCalls k) st → stop st) (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.rt x.S')
    (hlin : LinearSpecIn) : ∀ n (g : Nat → BitVec 64) (st : MachineState),
      At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st (rtRel x.Oth) → x.stop - (g 25).toNat ≤ n →
      Go x tb stop (segs x (g 25).toNat) [] st
  | n, g, st, hA, hn => by
    have ht := hA.p.2.1
    have e : segs x (g 25).toNat = segs x ((g 25).toNat + 1) + if (g 25).toNat < x.written then 4 else 0 := by
      have := ht.2.1
      unfold segs
      split <;> omega
    rw [e]
    refine task_go hstop hp hx hls hlin hA fun g1 st1 hA1 e1 ↦ AllocGo.run ((c34_step hp hx hA1).bindR fun st2 ⟨r2,
        h2⟩ ↦ ?_)
    rcases h2 with ⟨g2, hA2, e2⟩ | ⟨g2, hA2, e2⟩
    · rw [e1] at e2
      cases n with
      | zero => have := ht.2.1; omega
      | succ n => exact .done _ (.inr ⟨r2, e2 ▸ claim_go hstop hp hx hls hlin n g2 st2 hA2 (by rw [e2]; omega)⟩)
    · rw [e1] at e2
      have h0 : segs x ((g 25).toNat + 1) = 0 := by unfold segs; omega
      rw [h0]
      refine .done _ (.inr ⟨r2, ?_⟩)
      rw [AllocGo]
      exact (c846_exit hp hx hA2).monoR fun st3 ⟨r3, h1, h2, h3⟩ ↦ .inr ⟨r3, rfl, h1, h2, h3⟩

/-- **`run`'s trampoline on a claim**, from its entry: the return with `RunPost`, no block held, or a failed
allocation.
-/
theorem run_go (hstop : ∀ st, ClaimNull (runCalls k) st → stop st) (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.rt x.S')
    (hlin : LinearSpecIn) : Go x tb stop (segs x x.start) [] ⟨x.m0, Host.addrOf k⟩ :=
  AllocGo.run ((to_c10 hp hx).bindR fun _ ⟨_, hA1, r1⟩ ↦ (c10_step hp hx hA1).monoR fun st2 ⟨g2, hA2, e2, r2⟩ ↦
    .inr ⟨r1.trans r2, e2 ▸ claim_go hstop hp hx hls hlin _ g2 st2 hA2 le_rfl⟩)

#guard_axioms run_go

end

end

end ProverAsm.Witness.X64.Tramp.Run
