module

public import ProverAsm.Bus.X64.LayoutOf.Body.Rules
public import ProverAsm.Runtime.X64.Reach
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
import ProverAsm.Heavy

/-!
# A refused allocation of `layout_of`

- `NullBack`: an own call answered `0` and is back in the code;
- `mallocAt_of`, `callocAt_of`: the contracts of the own calls (`MallocAt`, `CallocAt`) from the runtime's, a null answer in `Stp`;
- `null_run`: from a null answer the code goes to a stop of a failed allocation. `nullTab` has the walks, one for each call.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.End

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Bus.X64.LayoutOf.Body

@[expose] public section

/-- **The call of `l` entered at `c` answered `0`**, back at `st`, directive `i` of the code at `k`. The return address and the start of
the caller's frame are still data memory. -/
structure NullBack [Host] (k : Nat) (l : Label) (i : Nat) (c st : MachineState) : Prop where
  entry : c.pc = Kraken.label! l
  ret : retOf c.data = Host.addrOf (k + i)
  pc : st.pc = Host.addrOf (k + i)
  run : ProverAsm.Runtime.Reaches c st
  rsp : rspOf st.data = rspOf c.data + 8#64
  null : reg st.data .rax = 0
  wrap : (rspOf c.data).toNat + 192 ≤ 2 ^ 64
  slot : Mapped st.data.dmem (rspOf c.data) 192
  why : Host.refuses

/-- The cut at a null answer: RAX, ghost 1, RSP, the return address below it and the start of the frame. -/
def nullCut (i : Nat) : Cut2 where
  i := i
  rs := [(0, 192)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 1)]
  words := []

/-- A leaf of the walk: at a stop of a failed allocation, or on the branch for an address that is not `0`. -/
def nullLeaf (r : Nat) (lf : Leaf) : Bool :=
  match lf.stop with
  | .call l j => decide (j = r) &&
      decide (l = handleAllocErrorLabel ∨ l = rawVecHandleErrorLabel ∧ lf.S.reg .rdi = some (.lit 8))
  | .at _ => lf.conds.any fun c ↦ decide (c = (.cmp .eq .W64 (.bin .and .W64 (.var 1) (.var 1)) (.lit 0), false))
  | _ => false

/-- The walk from directive `i`, to the cut `n` or to the call that returns to `r`. -/
def nullOk (p : Nat × Nat × Nat) : Bool :=
  match run code (jumpTable code) [p.2.1] p.1 (nullCut p.1).S with
  | some lv => lv.all (nullLeaf p.2.2)
  | none => false

/-- For each own call: its return, the directive after the test of its answer, and the return of the call that stops. -/
def nullTab : List (Nat × Nat × Nat) :=
  [(14, 16, 2012), (88, 90, 1902), (113, 115, 1902), (193, 195, 1902), (234, 236, 1902), (340, 342, 2016),
    (527, 529, 1712), (592, 594, 1942), (636, 638, 2007), (659, 661, 2007), (768, 770, 2021), (1032, 1034, 2026),
    (1173, 1176, 1164), (1238, 1240, 1991), (1360, 1362, 1924), (1377, 1379, 1908), (1503, 1507, 1495)]

end

public section

variable [Host] {rt : Runtime} {S k i : Nat} {Stp : MachineState → Prop}

omit [Host] in
theorem nullTab_ok : ∀ p ∈ nullTab, nullOk p = true := by decide +kernel

omit [Host] in
theorem nullTab_all : ∀ i ∈ ownMallocs ++ ownCallocs, i ∈ nullTab.map (·.1) := by decide

/-- **From a null answer the code goes to a stop of a failed allocation.** -/
theorem null_run (hp : Placed code k) {l : Label} (hi : i ∈ ownMallocs ++ ownCallocs) {c st : MachineState}
    (h : NullBack k l i c st) : Eventually (step1 Host.exe) AllocStop st := by
  obtain ⟨p, hmem, hpi⟩ := List.mem_map.mp (nullTab_all i hi)
  have hck := nullTab_ok _ hmem
  unfold nullOk at hck
  split at hck
  swap
  · cases hck
  rename_i lv hw
  have hck := List.all_eq_true.mp hck
  let g : Nat → BitVec 64 := fun j ↦ if j = 0 then rspOf c.data else reg st.data .rax
  have hM : Match ((nullCut p.1).env g st.data (Host.addrOf (k + p.2.2)).toBitVec) (nullCut p.1).S st.data := by
    refine Cut2.match_of (fun q hq ↦ ?_) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      (fun _ h ↦ nomatch h) fun _ h ↦ nomatch h
    simp only [nullCut, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h.rsp
    · rfl
  have hwf : ((nullCut p.1).env g st.data (Host.addrOf (k + p.2.2)).toBitVec).WFRo := by
    have hr : ∀ {j : Nat} {b : BitVec 64} {m : Nat}, [(rspOf c.data, 192)][j]? = some (b, m) → j = 0 ∧ b = rspOf c.data ∧ m = 192 := by
      intro j b m hj
      cases j with
      | zero => exact ⟨rfl, (Prod.ext_iff.mp (Option.some.inj hj)).1.symm, (Prod.ext_iff.mp (Option.some.inj hj)).2.symm⟩
      | succ j => exact absurd hj (by simp)
    refine ⟨fun j b m hj ↦ ?_, fun j b m hj x hx ↦ ?_, fun j j' b b' m m' _ hne hj hj' ↦ ?_⟩
    · obtain ⟨-, rfl, rfl⟩ := hr hj
      exact h.wrap
    · obtain ⟨-, rfl, rfl⟩ := hr hj
      exact h.slot x hx
    · exact absurd ((hr hj).1.trans (hr hj').1.symm) hne
  refine walk_then hp hw hwf (allOf_of_forall fun lf hl ↦ ?_) (by rw [hpi]; exact h.pc) hM (allOf_of_forall fun lf hl st' ⟨hm, hcs, hpc⟩ ↦ ?_) <;>
    have hs := hck lf hl <;> unfold nullLeaf at hs <;> split at hs
  · rename_i l' j e
    rw [Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [e, hs.1]
    rfl
  · rename_i e
    rw [e]
    trivial
  · cases hs
  · rename_i l' j e
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs
    rw [e] at hpc
    exact .done _ (allocStop_of hm hpc hs.2 h.why)
  · obtain ⟨c', hc1, hc2⟩ := List.any_eq_true.mp hs
    obtain rfl := of_decide_eq_true hc2
    exact absurd ((null_test (.var 1) (mem_of_allOf hcs hc1)).mp h.null) (by decide)
  · cases hs

/-- What the runtime's contracts give of a null answer. -/
theorem nullBack_of {m : MachineData} {l : Label} {st : MachineState} {σ σ' : RtState} (hm : FrameOk σ m)
    (hret : retOf m = Host.addrOf (k + i)) (h1 : st.pc = retOf m) (h2 : rspOf st.data = rspOf m + 8#64)
    (hpost : RtPost rt S σ σ' (fun _ ↦ False) m st.data) (hr : ProverAsm.Runtime.Reaches ⟨m, Kraken.label! l⟩ st)
    (h0 : reg st.data .rax = 0) (hrf : Host.refuses) : NullBack k l i ⟨m, Kraken.label! l⟩ st :=
  ⟨rfl, hret, h1.trans hret, hr, h2, h0, hm.1, fun x hx ↦
    hpost.1.2 _ (fun h ↦ h.elim (hm.2 x hx).2 id) (hm.2 x hx).1, hrf⟩

/-- **The own calls of `malloc`**, a null answer in `Stp`, or the call itself. -/
theorem mallocAt_of (hmal : MallocSpec rt S)
    (h : ∀ m : MachineData, Stp ⟨m, Kraken.label! "malloc"⟩ ∨
      ∀ i ∈ ownMallocs, ∀ st, NullBack k "malloc" i ⟨m, Kraken.label! "malloc"⟩ st → Stp st) :
    MallocAt Stp k rt S := fun σ m ⟨hm, hf, i, hi, hret⟩ ↦ by
  rcases h m with h | h
  · exact .done _ (.inr h)
  · refine (eventually_reaches (hmal σ m hm)).mono fun st ⟨⟨h1, h2, h3⟩, hr⟩ ↦ ?_
    by_cases h0 : reg st.data .rax = 0
    · obtain ⟨⟨σ', hpost, hres, -⟩, -⟩ := h3
      exact .inr (h i hi st (nullBack_of hf hret h1 h2 hpost hr h0 (ProverAsm.Runtime.cause_of_null hres h0)))
    · exact .inl ⟨h1, h2, h3, h0⟩

/-- **The own call of `calloc`**, a null answer in `Stp`, or the call itself. -/
theorem callocAt_of (hcal : CallocSpec rt S)
    (h : ∀ m : MachineData, Stp ⟨m, Kraken.label! "calloc"⟩ ∨
      ∀ i ∈ ownCallocs, ∀ st, NullBack k "calloc" i ⟨m, Kraken.label! "calloc"⟩ st → Stp st) :
    CallocAt Stp k rt S := fun σ m ⟨hm, hf, i, hi, hret⟩ ↦ by
  rcases h m with h | h
  · exact .done _ (.inr h)
  · refine (eventually_reaches (hcal σ m hm)).mono fun st ⟨⟨h1, h2, h3⟩, hr⟩ ↦ ?_
    by_cases h0 : reg st.data .rax = 0
    · obtain ⟨⟨σ', ⟨hpost, hres, -⟩, -⟩, -⟩ := h3
      exact .inr (h i hi st (nullBack_of hf hret h1 h2 hpost hr h0 (ProverAsm.Runtime.cause_of_null hres h0)))
    · exact .inl ⟨h1, h2, h3, h0⟩

end

#guard_axioms null_run
#guard_axioms mallocAt_of
#guard_axioms callocAt_of

end ProverAsm.Bus.X64.LayoutOf.Tail.End
