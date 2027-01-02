module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: allocation failures

The cells' `malloc(16)` returning null goes to `.LBB520_1707` (directive 10701), the prior words'
`malloc(16 n)` to `.LBB520_1232` (10709); each calls `raw_vec::handle_error`, an
allocation failure's entry.
`stop_alloc` finishes a walk at such a directive; `allocErr10701_walk`, `allocErr10709_walk`: these two.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.SegmentsSegment
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (RunCfg walkE)
open ProverAsm.Statement (allocFailureEntries)
open ProverX64V3Clmul.Execute.SegWalk.Arith (stT)

set_option Elab.async false

sym_walk wAllocErr10701 := run code [] [] 10701 stT.S
sym_walk wAllocErr10709 := run code [] [] 10709 stT.S

public section

variable [Host] {ρ : RunCfg} {k : Nat}

/-- **An allocation failure**: from the directive `i` whose walk is one call of an allocation failure's entry, with the 8 bytes below RSP data memory that
does not wrap around, on a host that refuses, the machine reaches that entry. -/
theorem stop_alloc (hR : ρ.Ok) (hp : Placed code k) {jt : List (Nat × Nat)} {i : Nat}
    (hw : ∃ l S' j, l ∈ allocFailureEntries ∧ (l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ ∃ v : Nat, S'.reg .rdi = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0#64) ∧ run code jt [] i stT.S = some [⟨[], S', .call l j⟩]) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8)
    (hs : ∀ q, InRange (rspOf m - 8#64) 8 q → ρ.Stk q) (href : Host.refuses) : Eventually ρ.tr ρ.Stp ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨l, S', j, hl, ha, hw⟩ := hw
  let env := stT.env m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Tpl.wf_of (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; exact ⟨hmap, hnw⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r <;> rcases r' with _ | r'
      · exact absurd rfl hne
      all_goals simp at hb hb')
  have hm : Match env stT.S m := by
    refine Tpl.match_of (by simp [RegionsOk, stT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [stT] at hp)
      (fun p hp ↦ by simp [stT] at hp) (fun p hp ↦ by simp [stT] at hp)
      (fun w hw ↦ by simp [stT] at hw) (fun p hp ↦ by simp [stT] at hp)
    simp only [stT, List.mem_singleton] at hp
    subst hp
    show rspOf m = rspOf m - 8#64 + BitVec.ofInt 64 8
    exact (BitVec.sub_add_cancel _ _).symm
  have hrg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ρ.Rd m.dmem (b + BitVec.ofNat 64 i) ∧ ρ.Wr m.dmem (b + BitVec.ofNat 64 i) := by
    intro r b n hb i hi
    have hb' : ([(rspOf m - 8#64, 8)] : List (BitVec 64 × Nat))[r]? = some (b, n) := hb
    match r with
    | 0 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
      exact hR.stk _ _ (hs _ (ProverAsm.Runtime.inRange_at _ hi))
    | r + 1 => simp at hb'
  refine walkE hR hp hw hwf ⟨rfl, trivial⟩ (fun r b n h i hi ↦ (hrg r b n h i hi).1) (fun r b n h _ i hi ↦ (hrg r b n h i hi).2) rfl hm
    ⟨fun st hl' ↦ ?_, trivial⟩
  exact .done _ (hR.stop _ ⟨l, hl, hl'.2.2.1⟩ ⟨.inr ⟨by rw [← ha.1]; exact hl'.2.2.1, by
    obtain ⟨-, v, hr, hv⟩ := ha
    rw [show reg st.data .rdi = BitVec.ofNat 64 v from hl'.1.regs .rdi (.lit v) hr]; exact hv⟩, href⟩)

omit [Host] in
/-- **The cells' `malloc(16)` fails.** -/
theorem allocErr10701_walk : ∃ l S' j, l ∈ allocFailureEntries ∧ (l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ ∃ v : Nat, S'.reg .rdi = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0#64) ∧ run code [] [] 10701 stT.S = some [⟨[], S', .call l j⟩] :=
  ⟨_, _, _, by simp [allocFailureEntries, ProverAsm.Runtime.rawVecHandleErrorLabel], ⟨rfl, _, rfl, by decide⟩, wAllocErr10701⟩

omit [Host] in
/-- **The prior words' `malloc(16 n)` fails.** -/
theorem allocErr10709_walk : ∃ l S' j, l ∈ allocFailureEntries ∧ (l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ ∃ v : Nat, S'.reg .rdi = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0#64) ∧ run code [] [] 10709 stT.S = some [⟨[], S', .call l j⟩] :=
  ⟨_, _, _, by simp [allocFailureEntries, ProverAsm.Runtime.rawVecHandleErrorLabel], ⟨rfl, _, rfl, by decide⟩, wAllocErr10709⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
