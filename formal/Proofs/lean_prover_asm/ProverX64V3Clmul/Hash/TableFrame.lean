module

public import ProverX64V3Clmul.Shim.Callees.Frame
public import ProverAsm.Runtime.HashTable
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# A table's header as a function's object

`fpre_of_table`: `TablePre` gives the frame library's precondition (`Shim.Callees.FPre`) for the one
object at RDI, the table's 32-byte header.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

public section

/-- A byte of the word at `o`. -/
theorem word_mapped {a : BitVec 64} {d : DataMem} {o v i : Nat} (h : WordAt d (a + BitVec.ofNat 64 o) 8 v)
    (h1 : o ≤ i) (h2 : i < o + 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have := h.1 (i - o) (by omega)
  rwa [addr_add, Nat.add_sub_cancel' h1] at this

/-- **The header is an object of the function's**, the runtime at `σ`. -/
theorem fpre_of_table [Host] {K V : Type} [DecidableEq K] {size : Nat} {E : DataMem → BitVec 64 → K → V → Prop}
    {hash : K → Nat} {ps : List (Label × List UInt8)} {extra : MachineData → Prop} {rt : Runtime} {S : Nat}
    {σ : RtState} {ctrl : BitVec 64} {t : RawTable K V} {mp : K → Option V} {m : MachineData}
    (h : TablePre size E hash ps extra rt S σ ctrl t mp m) :
    ProverX64V3Clmul.Shim.Callees.FPre rt S σ [(.rdi, 32)] m := by
  obtain ⟨hdf, hrt, htab, -, -, -, hdisj, hown, hgot, -⟩ := h
  refine ⟨(by call_rule hdf), hrt, fun o ho ↦ ?_, List.pairwise_singleton _ _⟩
  obtain rfl : o = (reg m .rdi, 32) := List.mem_singleton.1 ho
  refine ⟨fun i hi ↦ ?_, hdisj.1 _ List.mem_cons_self,
    (List.pairwise_cons.1 hdisj.2).1 _ List.mem_cons_self, fun i hi hx ↦ ?_, hgot⟩
  · rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with h | h | h | h
    · exact htab.ptr.1 i h
    · exact word_mapped (o := 8) htab.mask h.1 (by omega)
    · exact word_mapped (o := 16) htab.growth h.1 (by omega)
    · exact word_mapped (o := 24) htab.items h (by have : i < 32 := hi; omega)
  · refine hown _ ⟨_, List.mem_cons_self, ?_⟩ hx
    show InRange _ 32 _
    unfold InRange
    rw [ProverAsm.Runtime.X64.FinishGrow.add_ofNat_sub, Nat.mod_eq_of_lt (by have : i < 32 := hi; omega)]
    exact hi

end

end ProverX64V3Clmul.Hash
