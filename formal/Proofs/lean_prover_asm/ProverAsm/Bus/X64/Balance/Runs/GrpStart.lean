module

public import ProverAsm.Bus.X64.Balance.Runs.ShapeJoin
public import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Sort.IpnUU.Closed
import ProverAsm.Bus.X64.Sort.InsUU.Spec
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The shapes of `leaf::prove_balance` from the levels' buffers

`grpCtx_of`: what the groups' stretch has all along (`GrpCtx`), from the state at 1584 (`AtLevels`) and the placed code; the two sorts of the shapes return by their own proofs. `shapes_step`: from 1584 to the shapes at 1654.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Stages ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.Sort
open ProverAsm.Whir.Rec.Kit
open LeanVM.Protocol.Compile

public section

variable [Host] {k : Nat} {c : Call} {F : Fix} {B : Blk} {V : Lev} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {m : MachineData} {R : MachineState → Prop}

/-- The blocks that are held at 1584. -/
@[expose] def own4 (c : Call) (F : Fix) (B : Blk) (V : Lev) (s : BusState) : List (BitVec 64 × Nat) := c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s))

/-- An ingested function, by its place in the list. -/
theorem placed_at {S0 Sw offS : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) {d i : Nat} {l : String} {P : List Directive} {D : List (String × List Directive)} (h1 : ProverAsm.Statement.X64.proverDirs[d]? = some D) (h2 : D[i]? = some (l, P)) : ∃ k, Placed P k :=
  hB.list (_, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩)

/-- **What the groups' stretch has all along**, from the levels' buffers. -/
theorem grpCtx_of {S0 Sw offS : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : AtLevels c F B V s sp σ' lines m) :
    GrpCtx k (S0 + 15072) c (lbsOf c.a s) B.buf (own4 c F B V s) m s0 := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hpos := shapesM_pos (a := c.a) (s := s) hE.call.honest
  obtain ⟨⟨h1, h2⟩, -, h3⟩ := h.blocks.blocks
  have hle : (lbsOf c.a s).length ≤ B.buf.2 := (show VecOf _ _ _ _ from ⟨h1, h2⟩).le
  have hlen : 0 < (lbsOf c.a s).length := Nat.lt_of_lt_of_le hpos (shapes_length _)
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hB.contracts.1
  obtain ⟨_, hins⟩ := placed_at hB (d := 11) (i := 51) rfl rfl
  have hipn : IpnUU.SortPlaced := ⟨placed_at hB (d := 11) (i := 48) rfl rfl, placed_at hB (d := 11) (i := 53) rfl rfl, placed_at hB (d := 11) (i := 50) rfl rfl, placed_at hB (d := 11) (i := 52) rfl rfl, placed_at hB (d := 11) (i := 49) rfl rfl⟩
  exact {
    entry := hE
    placed := hp
    jobs := leafJob_allocs hB.list
    core := placed_at hB (d := 10) (i := 47) rfl rfl
    grow := placed_at hB (d := 10) (i := 13) rfl rfl
    malloc := hmal.up (by omega)
    realloc := hre.up (by omega)
    sortFew := fun xs _ σ ↦ (sort_holeX pairAt_mapped (X := fun _ _ ↦ True) (fun _ _ h ↦ h) c.rt (fun _ _ σ m hm ↦ InsUU.insertion_uu_nostop hins σ xs m hm.1) σ).spec
    sortMany := fun xs hx σ ↦ (IpnUU.ipnsort_few hipn (by omega) c.rt hx σ).spec
    stack := by omega
    mem := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (by rw [vb, ite_eq_right (by omega)]; exact List.mem_singleton_self _))))
    size := hle
    few := lbs_length hE.call.inputs.bounded
    some16 := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨b, hb, h4, -⟩ := mem_shapes.mp hx
      exact ⟨b, hb, h4⟩
    heads := fun j hj ↦ by
      obtain ⟨⟨-, -, -, h4, h5, -⟩, -⟩ := h3 j hj
      exact ⟨h4, h5⟩ }

/-- **From the levels' buffers to the shapes** (1584 to 1654), or a refused allocation. -/
theorem shapes_step {S0 Sw offS : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : AtLevels c F B V s sp σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 1584)) (hs : Reaches s0 st)
    (hR : ∀ st', BalanceRefused k s0 st' → R st') (cont : ∀ ts st', AtShapes c (own4 c F B V s) lines st.data (shapesM c.a s) ts st'.data → st'.pc = Host.addrOf (k + 1654) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  shapes_all (grpCtx_of hB hp hS hE h) h.base.body h.r12 h.r13 h.rax rfl hpc hs hR cont

#guard_axioms shapes_step

end

end ProverAsm.Bus.X64.Balance.CutState
