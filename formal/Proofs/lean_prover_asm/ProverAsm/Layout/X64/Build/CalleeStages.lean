module

public import ProverAsm.Layout.X64.Build.Callees
public import ProverAsm.Layout.X64.Build.Named
public import ProverAsm.Runtime.X64.BuildStage

/-!
# The build's callees as stages of their own

A callee of the build with its own named ends (`SubSite`, `buildCallees`) has a contract whose run ends at its return
or at one of its ends for the call. With `StopOkC` that end is a stop of the build's `Stp` (`StopOkC.spec`), so the
contracts the walks take (`ReserveS Stp`, `SortS Stp`, `BlockLanesS Stp`) follow from the callees' own:

- `ReserveE`, `ReserveS.of_sub`: `do_reserve_and_handle` of the pairs (`reserveSub`);
- `SortE`, `SortS.of_sub`: `ipnsort` of the pairs (`sortSub`);
- `BlockLanesE`, `BlockLanesS.of_sub`: `block_lanes_into` (`blockLanesSub`).

Each site's ends are `False` until its row gives them (`SubSite.none`): the contract is then one with no stop.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Sort (ipnsortLabel SortPre SortPost TripleAt)
open ProverAsm.Statement.RawVec (coreReserveSym ReservePreFor ReservePostFor)

@[expose] public section

variable [Host]

/-- **A contract whose run ends at the return or at an end of the callee `d`** for the call at its entry. -/
abbrev SpecE (d : SubSite) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦
    (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ d.Ends ⟨m, Kraken.label! d.entry⟩ st)
      ⟨m, Kraken.label! d.entry⟩

/-- `do_reserve_and_handle`'s contract for the pairs, with its own ends (`reserveSub`). -/
def ReserveE (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecE reserveSub (fun m => ReservePreFor 24 8 true rt S σ h m ∧ PairsFit h m) (ReservePostFor 24 8 rt S σ h)

/-- `ipnsort<(usize, Placement)>`'s contract with the hole left alone, with its own ends (`sortSub`). -/
def SortE (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecE sortSub (SortPre rt S σ TripleAt 24 21 xs) (fun m m' =>
    SortPost rt S σ TripleAt 24 (List.Pairwise fun x y ↦ x.2.2 ≤ y.2.2) xs m m' ∧ HoleKept m m')

/-- `block_lanes_into`'s contract, with its own ends (`blockLanesSub`). -/
def BlockLanesE (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ depth, SpecE blockLanesSub (BlockLanesIntoPre rt S σ depth) (BlockLanesIntoPost rt S σ depth)

variable {G : Stage} {Stp : MachineState → Prop} {a : BuildArgs} {rt : Runtime} {S : Nat}

theorem ReserveS.of_sub [StopOkC G Stp a] (hd : reserveSub ∈ G.subs) (h : ReserveE rt S) : ReserveS Stp rt S :=
  fun σ v => StopOkC.spec (a := a) hd (h σ v)

theorem SortS.of_sub [StopOkC G Stp a] (hd : sortSub ∈ G.subs) (h : SortE rt S) : SortS Stp rt S :=
  fun σ xs m hm => StopOkC.spec (G := G) (Stp := Stp) (a := a) (P := SortPre rt S σ TripleAt 24 21 xs)
    (Q := fun m m' => SortPost rt S σ TripleAt 24 (List.Pairwise fun x y ↦ x.2.2 ≤ y.2.2) xs m m' ∧ HoleKept m m')
    hd (h σ xs) m hm

theorem BlockLanesS.of_sub [StopOkC G Stp a] (hd : blockLanesSub ∈ G.subs) (h : BlockLanesE rt S) :
    BlockLanesS Stp rt S :=
  fun σ depth => StopOkC.spec (a := a) hd (h σ depth)

/-- The reserve is a callee of the build's stage. -/
theorem reserveSub_mem {calls : List LibSite} {cd ka : Nat} : reserveSub ∈ (buildStage calls cd ka).subs := List.mem_cons_self

/-- The sort is a callee of the build's stage. -/
theorem sortSub_mem {calls : List LibSite} {cd ka : Nat} : sortSub ∈ (buildStage calls cd ka).subs :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- `block_lanes_into` is a callee of the build's stage. -/
theorem blockLanesSub_mem {calls : List LibSite} {cd ka : Nat} : blockLanesSub ∈ (buildStage calls cd ka).subs :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.ReserveS.of_sub
#guard_axioms ProverAsm.Layout.X64.Build.SortS.of_sub
#guard_axioms ProverAsm.Layout.X64.Build.BlockLanesS.of_sub
