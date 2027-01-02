module

public import Bridge.Elf.ElfWitness
public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.FunctionsMore
public import ProverAsm.Contract.Prove.LayoutCut
public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Format
import ProverAsm.Heavy

/-!
# `layout_of` on a linked file, and `prove_execution` from directive 69 to 118

`layoutOf_spec` has as premises that 81 functions are placed (`PlacedL`, `PlacedT` and `layout_of`) and four facts
about linked addresses (`LayoutLinked`). Here they come from what a linked file gives. `layoutOf_linked_alloc`
proves `LayoutOfAllocSpec`, the contract of `layout_of`, from these (`layoutOf_linked` is the weaker `LayoutOfRun`,
`layoutOf_linked_named` the stronger `LayoutOfNamed`, which has the cause of each stop):

- `ListPlaced`: each function of the list `proverFunctions` is in the program;
- `LayoutMorePlaced`: so are three functions of the list `proverFunctionsMore`. `MorePlaced`, that all of that list are,
  gives it (`MorePlaced.layout`), also if the list gets more functions;
- `LayoutSecs`: three checked sections of the linked file, and that their labels are at their addresses
  (`layoutLinked_of_secs`: `LayoutLinked` from them);
- `LayoutLib`: the contracts of seven library functions, with `Sr` bytes of stack;
- the stack: `Sr + 23040` bytes for `1280 ≤ Sr ≤ 17424`.

`LayoutCall` has the last three and `LayoutCode`, the code of `layout_of` and of all functions that it needs. With it
`layout_cut_placed` and `layout_cut_image_placed` go from directive 69 through `layout_of`: they are `layout_cut` and
`layout_cut_image` with no contract of `layout_of` as a premise. `.._placed_alloc` have the narrow end.

Each function of the first list is found by its two places in the list, so the kernel compares no names.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Bus (keccakHeadLabel)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Bus.X64.LayoutTables (LayoutLinked inPrefixLabel)
open ProverAsm.Bus.X64.LayoutTables (PlacedT)
open ProverAsm.Bus.X64.LayoutOf.Tail.End (PlacedL layoutOf_named)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 HeadPre RunMem)
open ProverAsm.Layout.X64.Frag (PowLens)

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
  memset : MemsetSpec rt Sr
  memcpy : MemcpySpec rt Sr
  memmove : MemmoveSpec rt Sr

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

/-! ## From a checked layout -/

/-- **Each section of a checked layout ends strictly below `2 ^ 64`.** -/
theorem flatSecsOk_lt {Instr Const : Type} {l : Sizes} : ∀ {secs : List (FlatSec Instr Const)} {k : Nat},
    flatSecsOk l secs k = true → ∀ s ∈ secs, s.vaddr + s.byteLen < 2 ^ 64
  | [], _, _, _, hs => absurd hs List.not_mem_nil
  | [s], _, h, s', hs => by
    obtain rfl := List.mem_singleton.mp hs
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  | s1 :: s2 :: rest, _, h, s', hs => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · have := flatSecsOk_lt h.2 s2 List.mem_cons_self
      omega
    · exact flatSecsOk_lt h.2 s' hs

/-- **`LayoutLinked` from a checked layout**: `p`, `q` and `v` are the sections of the prefix `"in"`, of `KECCAK_HEAD`
and of `String`'s `fmt::Write` table. Open premises: the labels are at the sections, `p` and `q` are not at the address
`0`, and `q` and `v` have their bytes. -/
theorem layoutLinked_of_secs [Host] {Instr Const : Type} {l : Sizes} {secs : List (FlatSec Instr Const)}
    {k : Nat} (h : flatSecsOk l secs k = true) {p q v : FlatSec Instr Const} (hp : p ∈ secs) (hq : q ∈ secs)
    (hv : v ∈ secs) (ep : Kraken.label! inPrefixLabel = Int64.ofNat p.vaddr)
    (eq : Kraken.label! keccakHeadLabel = Int64.ofNat q.vaddr)
    (ev : Kraken.label! strWriteVtLabel = Int64.ofNat v.vaddr) (p0 : 0 < p.vaddr) (q0 : 0 < q.vaddr)
    (qn : 288 ≤ q.byteLen) (vn : 32 ≤ v.byteLen) : LayoutLinked := by
  have h1 := flatSecsOk_lt h p hp
  have h2 := flatSecsOk_lt h q hq
  have h3 := flatSecsOk_lt h v hv
  have key : ∀ {x : Nat}, x < 2 ^ 64 → (Int64.ofNat x).toBitVec.toNat = x := fun {x} hx ↦ by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hx
  have ne : ∀ {x : Nat}, 0 < x → x < 2 ^ 64 → (Int64.ofNat x).toBitVec ≠ 0 := fun h0 hx he ↦ by
    have := key hx
    rw [he] at this
    exact absurd this (Nat.ne_of_lt h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ep]
    exact ne p0 (by omega)
  · rw [eq]
    exact ne q0 (by omega)
  · rw [eq, key (by omega)]
    omega
  · unfold NoWrap addrOf
    rw [ev, key (by omega)]
    omega

/-! ## `layout_of` -/

variable [Host] {rt : Runtime} {S Sr k : Nat} {σ : RtState} {mx d : MachineData} {l : Sizes}
  {secs : List (FlatSec Instr ConstExpr)} {p q v : FlatSec Instr ConstExpr}

/-- **The contract of `layout_of` with the cause of each stop** (`LayoutOfNamed`), its code at `k`, from what its call needs. -/
theorem layoutOf_placed_named (D : LayoutCall rt S Sr l secs p q v) (hp : Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k) :
    LayoutOfNamed k rt S :=
  let ⟨C, L, E, hr, h1, h2, h3⟩ := D
  layoutOf_named hp C.callees C.tables
    (layoutLinked_of_secs E.ok E.prefixIn E.headIn E.writeIn E.prefixAt E.headAt E.writeAt E.prefixPos E.headPos
      E.headLen E.writeLen)
    L.malloc L.calloc L.realloc L.free L.memset L.memcpy L.memmove hr h1 h2 h3

/-- **The contract of `layout_of`** with one kind of stop, the entry of a failed allocation, from what its
call needs. -/
theorem layoutOf_placed_alloc (D : LayoutCall rt S Sr l secs p q v) : LayoutOfAllocSpec rt S :=
  let ⟨_, hp⟩ := D.code.code
  (layoutOf_placed_named D hp).alloc

/-- **The contract of `layout_of` in a run** from what its call needs. -/
theorem layoutOf_placed (D : LayoutCall rt S Sr l secs p q v) : LayoutOfRun rt S := (layoutOf_placed_alloc D).run

/-- **From directive 69 through `layout_of` to 118 or 112**, with the set `H` held, or to a stop inside the call. As
`layout_cut`, with no contract of `layout_of` as a premise. -/
theorem layout_cut_placed {H : HoldSet} {a : RunMem} {B : BitVec 64 → Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (D : LayoutCall rt S Sr l secs p q v) (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hH : HeldAt H (S + hF.P + 8) σ mx) (hI : HoldsImage layoutImage H) (hE : HoldsImage formatImage H)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ H.F q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragHeldOk H rt (S + 8) σ d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data) ∨ LayoutStopIn rt S k d st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut hp (Nat.le_refl _) (layoutOf_placed D) hw hh hA hpre hH hI hE hobj

/-- **`layout_cut_placed` with the narrow end**: a stop is at the entry of a failed allocation, inside the call. -/
theorem layout_cut_placed_alloc {H : HoldSet} {a : RunMem} {B : BitVec 64 → Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (D : LayoutCall rt S Sr l secs p q v) (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hH : HeldAt H (S + hF.P + 8) σ mx) (hI : HoldsImage layoutImage H) (hE : HoldsImage formatImage H)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ H.F q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragHeldOk H rt (S + 8) σ d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data) ∨ LayoutStopAlloc rt S k d st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut_alloc hp (Nat.le_refl _) (layoutOf_placed_alloc D) hw hh hA hpre hH hI hE hobj

/-- **The same stretch for a call that knows only the loaded image.** As `layout_cut_image`, with no contract of
`layout_of` as a premise. -/
theorem layout_cut_image_placed {J : Image} {a : RunMem} {B : BitVec 64 → Nat} {tb : BitVec 64} {off : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (D : LayoutCall rt S Sr l secs p q v) (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hl : layoutImage.Sub J) (hf : formatImage.Sub J) (hI : ImageHere J (S + hF.P + 8) σ tb off mx)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ InRegions (imageRegions J tb) q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragOk rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragErr rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      LayoutStopIn rt S k d st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut_image hp (Nat.le_refl _) (layoutOf_placed D) hw hh hA hpre hl hf hI hobj

/-- **`layout_cut_image_placed` with the narrow end**: a stop is at the entry of a failed allocation, inside the call. -/
theorem layout_cut_image_placed_alloc {J : Image} {a : RunMem} {B : BitVec 64 → Nat} {tb : BitVec 64} {off : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (D : LayoutCall rt S Sr l secs p q v) (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hl : layoutImage.Sub J) (hf : formatImage.Sub J) (hI : ImageHere J (S + hF.P + 8) σ tb off mx)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ InRegions (imageRegions J tb) q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragOk rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragErr rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      LayoutStopAlloc rt S k d st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut_image_alloc hp (Nat.le_refl _) (layoutOf_placed_alloc D) hw hh hA hpre hl hf hI hobj

end

#guard_axioms layoutLinked_of_secs
#guard_axioms layoutOf_placed
#guard_axioms layoutOf_placed_named
#guard_axioms layoutOf_placed_alloc
#guard_axioms layout_cut_placed
#guard_axioms layout_cut_image_placed
#guard_axioms layout_cut_placed_alloc
#guard_axioms layout_cut_image_placed_alloc

end ProverAsm.Contract.Prove.EntryImage

namespace ProverAsm.Contract.Prove.PlacedCode

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Bus.X64.LayoutTables (PlacedT)
open ProverAsm.Bus.X64.LayoutOf.Tail.End (PlacedL)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.X64.Fmt (FmtPlaced)

set_option Elab.async false

@[expose] public section

/-- **Each function of `proverFunctions` is in the program.** -/
def ListPlaced [Host] : Prop := ∀ f ∈ proverFunctions, ∃ k, Placed f.2 k

/-- **Each function of `proverFunctions` but two is in the program**: the pool's `drain` (place 10 of directory 8) and `prove_execution` (place 1 of directory 9). This holds too at a host with data at the entry of `drain` and at a place in `prove_execution`. -/
structure ListPlacedBut [Host] : Prop where
  at_ : ∀ {a b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, proverDirs[a]? = some dir → dir[b]? = some (l, F) → (a, b) ≠ (8, 10) → (a, b) ≠ (9, 1) → ∃ k, Placed F k

/-- **Each function of `proverFunctionsMain`, those of `proverFunctionsMore` but the last (`proverFunctionsAside`), is in
the program.** -/
def MorePlaced [Host] : Prop := ∀ f ∈ proverFunctionsMain, ∃ k, Placed f.2 k

/-- **The functions of the second list that `layout_of` needs placed**: the drop of a `BTreeMap<usize, u64>`,
`driftsort_main` and `drift::sort`. -/
structure LayoutMorePlaced [Host] : Prop where
  dropMap : ∃ k, Placed ProverX64V3Clmul.Verifier.MapBTreeMap.code k
  driftMain : ∃ k, Placed ProverX64V3Clmul.Verifier.PairDriftsortMain.code k
  drift : ∃ k, Placed ProverX64V3Clmul.Verifier.SortByClosure03.code k

end

public section

variable [Host]

/-- The whole list has them. -/
theorem ListPlaced.but (h : ListPlaced) : ListPlacedBut where
  at_ ha hb _ _ := h (_, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

instance : Coe ListPlaced ListPlacedBut := ⟨ListPlaced.but⟩

/-- The second list has these functions. -/
theorem MorePlaced.layout (h : MorePlaced) : LayoutMorePlaced where
  dropMap := h (ProverX64V3Clmul.Verifier.MapBTreeMap.entryLabel, ProverX64V3Clmul.Verifier.MapBTreeMap.code) (by
    simp only [proverFunctionsMain, List.mem_cons, true_or])
  driftMain := h (ProverX64V3Clmul.Verifier.PairDriftsortMain.entryLabel,
    ProverX64V3Clmul.Verifier.PairDriftsortMain.code) (by
    simp only [proverFunctionsMain, List.mem_cons, true_or, or_true])
  drift := h (ProverX64V3Clmul.Verifier.SortByClosure03.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure03.code) (by
    simp only [proverFunctionsMain, List.mem_cons, true_or, or_true])

/-- The function at place `b` of the directory at place `a`. -/
private theorem placed_at (h : ListPlacedBut) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String}
    {F : Program} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) (h1 : (a, b) ≠ (8, 10)) (h2 : (a, b) ≠ (9, 1)) : ∃ k, Placed F k :=
  h.at_ ha hb h1 h2

private theorem busAt (h : ListPlacedBut) (b : Nat) {l : String} {F : Program} (hb : busFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 0 rfl hb (by simp) (by simp)

private theorem isaAt (h : ListPlacedBut) (b : Nat) {l : String} {F : Program} (hb : isaFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 4 rfl hb (by simp) (by simp)

private theorem runtimeAt (h : ListPlacedBut) (b : Nat) {l : String} {F : Program} (hb : runtimeFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 10 rfl hb (by simp) (by simp)

private theorem verifierAt (h : ListPlacedBut) (b : Nat) {l : String} {F : Program} (hb : verifierFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 13 rfl hb (by simp) (by simp)

private theorem witnessAt (h : ListPlacedBut) (b : Nat) {l : String} {F : Program} (hb : witnessFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 15 rfl hb (by simp) (by simp)

/-- **The code of `format!`** from the list. -/
theorem fmtPlaced (h : ListPlacedBut) : FmtPlaced where
  inner := runtimeAt h 26 rfl
  write := runtimeAt h 24 rfl
  writeStr := runtimeAt h 57 rfl
  reserve := runtimeAt h 46 rfl
  grow := isaAt h 37 rfl
  pad := runtimeAt h 17 rfl
  padIntegral := runtimeAt h 18 rfl
  writePrefix := runtimeAt h 25 rfl
  strVerifier := runtimeAt h 20 rfl
  strCore := runtimeAt h 19 rfl
  string := runtimeAt h 21 rfl
  usize := runtimeAt h 23 rfl
  u32 := runtimeAt h 22 rfl

/-- **`layout_of`'s own callees** from the list and `LayoutMorePlaced`. -/
theorem placedL (h : ListPlacedBut) (e : LayoutMorePlaced) : PlacedL where
  grow := busAt h 44 rfl
  reserve := runtimeAt h 47 rfl
  finish := runtimeAt h 13 rfl
  reserveV := runtimeAt h 51 rfl
  finishV := isaAt h 38 rfl
  bytecode := witnessAt h 16 rfl
  offset := witnessAt h 17 rfl
  coordMap := busAt h 57 rfl
  extend := busAt h 45 rfl
  count1 := witnessAt h 29 rfl
  count2 := witnessAt h 25 rfl
  count3 := witnessAt h 26 rfl
  count4 := witnessAt h 27 rfl
  count5 := witnessAt h 28 rfl
  dropPairs := busAt h 60 rfl
  dropTable := verifierAt h 48 rfl
  dropForms := verifierAt h 43 rfl
  dropMap := e.dropMap
  driftMain := e.driftMain
  drift := e.drift
  dropTables := verifierAt h 49 rfl
  dropFlushes := verifierAt h 27 rfl
  dropForm2 := verifierAt h 31 rfl
  fromIter := busAt h 54 rfl
  coordVec := busAt h 61 rfl
  offsets := verifierAt h 55 rfl
  insertion := verifierAt h 59 rfl
  sortMain := verifierAt h 62 rfl
  quick := verifierAt h 61 rfl
  driftSort := verifierAt h 60 rfl
  sort0 := verifierAt h 56 rfl
  sort2 := verifierAt h 57 rfl
  sort3 := verifierAt h 58 rfl

/-- **`tables()` and its callees** from the list. -/
theorem placedT (h : ListPlacedBut) : PlacedT where
  tables := verifierAt h 52 rfl
  keccakF := verifierAt h 16 rfl
  arith := verifierAt h 26 rfl
  col := verifierAt h 21 rfl
  stateDerived := verifierAt h 14 rfl
  named := verifierAt h 63 rfl
  addScaled := verifierAt h 15 rfl
  formAdd := verifierAt h 0 rfl
  dyingNext := verifierAt h 5 rfl
  dropForms := verifierAt h 31 rfl
  mul := verifierAt h 54 rfl
  clmul := verifierAt h 3 rfl
  square := verifierAt h 2 rfl
  prod := verifierAt h 46 rfl
  pair := verifierAt h 13 rfl
  clone := verifierAt h 6 rfl
  concat := verifierAt h 28 rfl
  extend := verifierAt h 39 rfl
  cols9 := verifierAt h 25 rfl
  cols5 := verifierAt h 24 rfl
  cols4 := verifierAt h 23 rfl
  cols3 := verifierAt h 22 rfl
  slot := verifierAt h 9 rfl
  limb := verifierAt h 8 rfl
  layoutLimb := verifierAt h 45 rfl
  iterDrop := verifierAt h 34 rfl
  valueColumn := verifierAt h 53 rfl
  memory := verifierAt h 10 rfl
  memoryIfAny := verifierAt h 12 rfl
  bytecode := verifierAt h 7 rfl
  memoryCols := verifierAt h 11 rfl
  hint := verifierAt h 18 rfl
  hintInner := verifierAt h 19 rfl
  counted := verifierAt h 1 rfl
  reserve := runtimeAt h 51 rfl
  finish := isaAt h 38 rfl
  formsGrow := verifierAt h 32 rfl
  format := fmtPlaced h

/-- **The placed code of `layout_of`** (81 functions) from the list and `LayoutMorePlaced`. -/
theorem layoutCode (h : ListPlacedBut) (e : LayoutMorePlaced) : LayoutCode where
  code := witnessAt h 15 rfl
  callees := placedL h e
  tables := placedT h

/-- **`layout_of` meets `LayoutOfNamed` on a linked file**, its code at `k`: each stop is at a named failed allocation. The premises are those of
`layoutOf_linked_alloc`. -/
theorem layoutOf_linked_named {rt : Runtime} {S Sr k : Nat} {l : Sizes} {secs : List (FlatSec Instr ConstExpr)}
    {p q v : FlatSec Instr ConstExpr} (hp : Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k) (h : ListPlacedBut) (e : LayoutMorePlaced)
    (E : LayoutSecs l secs p q v) (L : LayoutLib rt Sr) (hr : 176 ≤ Sr) (h1 : 2 * Sr + 5616 ≤ S) (h2 : Sr + 23040 ≤ S) (h3 : 24320 ≤ S) :
    LayoutOfNamed k rt S := layoutOf_placed_named ⟨layoutCode h e, L, E, hr, h1, h2, h3⟩ hp

/-- **`layout_of` meets its contract on a linked file, with one kind of stop, the entry of a failed
allocation**: the functions of the first list and three of the second are
placed (`h`, `e`), the three sections of the file are checked (`E`), the library functions meet their contracts with
`Sr` bytes of stack (`L`), and there are `S` bytes of stack. For `1280 ≤ Sr ≤ 17424`, `S = Sr + 23040` is sufficient. -/
theorem layoutOf_linked_alloc {rt : Runtime} {S Sr : Nat} {l : Sizes} {secs : List (FlatSec Instr ConstExpr)}
    {p q v : FlatSec Instr ConstExpr} (h : ListPlacedBut) (e : LayoutMorePlaced) (E : LayoutSecs l secs p q v)
    (L : LayoutLib rt Sr) (hr : 176 ≤ Sr) (h1 : 2 * Sr + 5616 ≤ S) (h2 : Sr + 23040 ≤ S) (h3 : 24320 ≤ S) :
    LayoutOfAllocSpec rt S :=
  layoutOf_placed_alloc ⟨layoutCode h e, L, E, hr, h1, h2, h3⟩

/-- **`layout_of` meets its contract in a run on a linked file**, from the premises of `layoutOf_linked_alloc`. -/
theorem layoutOf_linked {rt : Runtime} {S Sr : Nat} {l : Sizes} {secs : List (FlatSec Instr ConstExpr)}
    {p q v : FlatSec Instr ConstExpr} (h : ListPlacedBut) (e : LayoutMorePlaced) (E : LayoutSecs l secs p q v)
    (L : LayoutLib rt Sr) (hr : 176 ≤ Sr) (h1 : 2 * Sr + 5616 ≤ S) (h2 : Sr + 23040 ≤ S) (h3 : 24320 ≤ S) :
    LayoutOfRun rt S :=
  (layoutOf_linked_alloc h e E L hr h1 h2 h3).run

end

#guard_axioms MorePlaced.layout
#guard_axioms layoutCode
#guard_axioms layoutOf_linked
#guard_axioms layoutOf_linked_alloc
#guard_axioms layoutOf_linked_named

end ProverAsm.Contract.Prove.PlacedCode
