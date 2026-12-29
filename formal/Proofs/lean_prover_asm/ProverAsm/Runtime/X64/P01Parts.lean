import ProverAsm.Runtime.X64.UsedFormAll
import ProverAsm.Runtime.X64.Wave0Host
import ProverAsm.Runtime.X64.ParsedEq.All
import ProverAsm.Runtime.X64.TablesEq

/-!
# P.01

`p01`: `P01 parsed tables`, for the `parsed` and `tables` read from the pinned assembly. `directSound`: a direct step of
an instruction is a step of the executable; no part of `P01`.
-/

namespace Wave0.Host

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustcX64.Sym
open ProverAsm.Statement.X64 Wave0.P01.Parsed

/-- The function at index `b` of the directory at index `a`. -/
theorem mem_codeFns {f : Label × Program} {dir : List (Label × Program)} (a b : Nat)
    (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some f) : f ∈ pinnedSpec.codeFns :=
  show f ∈ proverDirs.flatten from
    List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩

theorem pinnedEntries : PinnedEntries :=
  ⟨mem_codeFns (dir := proveFns) 9 10 rfl rfl, mem_codeFns (dir := proveFns) 9 5 rfl rfl⟩

/-- Every directive of every function is sound where a rule of the symbolic executor applies. -/
theorem usedFormSound {code : Program} {j : Nat} {d : Directive} (hd : code[j]? = some d) : UsedFormSound code j d :=
  fun _ hp S env m hwf hm =>
    have h := usedStep_sound hd hp S env m hwf hm
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, usedDiv_sound hd hp S env m hwf hm⟩

theorem directSound {u : DirectUse} {ins : Instr} (hd : u.code[u.index]? = some (.instr ins)) : DirectSound u ins :=
  fun _ hp m post h => usedDirect_sound hd hp m post h

/-- **P.01.** -/
theorem p01 : P01 parsed tables :=
  ⟨pinnedEntries, parsed_eq, tables_eq, fun _ _ _ _ hd => usedFormSound hd⟩

end Wave0.Host

#print axioms Wave0.Host.p01
#print axioms Wave0.Host.directSound
