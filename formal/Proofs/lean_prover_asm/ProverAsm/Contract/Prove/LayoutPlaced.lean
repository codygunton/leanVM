module

public import ProverAsm.Contract.Prove.LayoutCut
public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Format
public import ProverAsm.Witness.LayoutLinked
import ProverAsm.Heavy

/-!
# `prove_execution` from directive 69 to 118, from the placed code

`layout_cut` and `layout_cut_image` have the contract of `layout_of` as a premise. Here it is proved from the code
(`layoutOf_spec`). What is left as premises:

- `LayoutCode`: the code of `layout_of` and of all functions that it needs is in the program;
- `LayoutLib`: the contracts of seven library functions, with `Sr` bytes of stack;
- `LayoutSecs`: three checked sections of the linked file, and that their labels are at their addresses;
- the stack: `Sr + 23040` bytes for `1280 ≤ Sr ≤ 17424`.

`LayoutCall` has them all.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Bus (keccakHeadLabel)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Bus.X64.LayoutTables (inPrefixLabel)
open ProverAsm.Bus.X64.LayoutTables (PlacedT)
open ProverAsm.Bus.X64.LayoutOf.Tail.End (PlacedL layoutOf_spec)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 HeadPre RunMem)

@[expose] public section

/-- **The code of `layout_of`** and of all functions that it needs is in the program. -/
structure LayoutCode [Host] : Prop where
  code : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k
  callees : PlacedL
  tables : PlacedT

/-- **The library functions that `layout_of` needs**, each with `Sr` bytes of stack. -/
structure LayoutLib [Host] (rt : Runtime) (Sr : Nat) : Prop where
  malloc : MallocSpec rt Sr
  calloc : CallocSpec rt Sr
  realloc : ReallocSpec rt Sr
  free : FreeSpec rt Sr
  memset : MemsetSpec Sr
  memcpy : MemcpySpec Sr
  memmove : MemmoveSpec Sr

/-- **What `layout_of` needs of the checked sections `secs`** of the linked file, laid out with the sizes `l`: `p`, `q`
and `v` are the sections of the prefix `"in"`, of `KECCAK_HEAD` and of `String`'s `fmt::Write` table.

- `ok`: the check of the layout accepts the sections;
- `prefixAt`, `headAt`, `writeAt`: the label of each is at its address;
- `prefixPos`, `headPos`: the first two are not at the address `0`;
- `headLen`, `writeLen`: the bytes of the last two. -/
structure LayoutSecs [Kraken.Labels] (l : Sizes) (secs : List (FlatSec Instr ConstExpr))
    (p q v : FlatSec Instr ConstExpr) : Prop where
  ok : flatSecsOk l secs 0 = true
  prefixIn : p ∈ secs
  headIn : q ∈ secs
  writeIn : v ∈ secs
  prefixAt : Kraken.label! inPrefixLabel = Int64.ofNat p.vaddr
  headAt : Kraken.label! keccakHeadLabel = Int64.ofNat q.vaddr
  writeAt : Kraken.label! strWriteVtLabel = Int64.ofNat v.vaddr
  prefixPos : 0 < p.vaddr
  headPos : 0 < q.vaddr
  headLen : 288 ≤ q.byteLen
  writeLen : 32 ≤ v.byteLen

/-- **What the call of `layout_of` needs**, with `S` bytes of stack for it and `Sr` for each library function. For
`1280 ≤ Sr ≤ 17424`, `S = Sr + 23040` is sufficient. -/
structure LayoutCall [Host] (rt : Runtime) (S Sr : Nat) (l : Sizes) (secs : List (FlatSec Instr ConstExpr))
    (p q v : FlatSec Instr ConstExpr) : Prop where
  code : LayoutCode
  lib : LayoutLib rt Sr
  linked : LayoutSecs l secs p q v
  libStack : 176 ≤ Sr
  tablesStack : 2 * Sr + 5616 ≤ S
  sortStack : Sr + 23040 ≤ S
  fixedStack : 24320 ≤ S

end

public section

variable [Host] {rt : Runtime} {S Sr k : Nat} {σ : RtState} {mx d : MachineData} {l : Sizes}
  {secs : List (FlatSec Instr ConstExpr)} {p q v : FlatSec Instr ConstExpr}

/-- **The contract of `layout_of`** from what its call needs. -/
theorem layoutOf_placed (D : LayoutCall rt S Sr l secs p q v) : LayoutOfFormatSpec rt S :=
  let ⟨C, L, E, hr, h1, h2, h3⟩ := D
  let ⟨_, hp⟩ := C.code
  layoutOf_spec hp C.callees C.tables
    (ProverAsm.Witness.LayoutLinked.layoutLinked_of_secs E.ok E.prefixIn E.headIn E.writeIn E.prefixAt E.headAt
      E.writeAt E.prefixPos E.headPos E.headLen E.writeLen)
    L.malloc L.calloc L.realloc L.free L.memset L.memcpy L.memmove hr h1 h2 h3

/-- **From directive 69 through `layout_of` to 118 or 112**, with the set `H` held, or to a stop entry. As `layout_cut`,
with no contract of `layout_of` as a premise. -/
theorem layout_cut_placed {H : HoldSet} {a : RunMem} {B : BitVec 64 → Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (D : LayoutCall rt S Sr l secs p q v)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hH : HeldAt H (S + hF.P + 8) σ mx) (hI : HoldsImage layoutImage H) (hE : HoldsImage formatImage H)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ H.F q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragHeldOk H rt (S + 8) σ d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data) ∨ AtStop st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut hp (Nat.le_refl _) (layoutOf_placed D) hh hA hpre hH hI hE hobj

/-- **The same stretch for a call that knows only the loaded image.** As `layout_cut_image`, with no contract of
`layout_of` as a premise. -/
theorem layout_cut_image_placed {J : Image} {a : RunMem} {B : BitVec 64 → Nat} {tb : BitVec 64} {off : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (D : LayoutCall rt S Sr l secs p q v)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hl : layoutImage.Sub J) (hf : formatImage.Sub J) (hI : ImageHere J (S + hF.P + 8) σ tb off mx)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ InRegions (imageRegions J tb) q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragOk rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragErr rt (S + 8) σ proveLayoutOfLoc d st.data) ∨ AtStop st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut_image hp (Nat.le_refl _) (layoutOf_placed D) hh hA hpre hl hf hI hobj

end

#guard_axioms layoutOf_placed
#guard_axioms layout_cut_placed
#guard_axioms layout_cut_image_placed

end ProverAsm.Contract.Prove.EntryImage
