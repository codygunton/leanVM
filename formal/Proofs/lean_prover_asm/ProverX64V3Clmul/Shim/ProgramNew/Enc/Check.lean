module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Flags
public import ProverX64V3Clmul.Shim.ProgramNew.Kit

/-!
# The checks of the encode loop's walks' leaves

Each walk's module checks, by one `decide +kernel` over its leaves, the `Bool` facts below: where
each leaf stops, the conditions that place it, and the checks of its edge (`edgeOk2`, `callOk2`,
`covered`) under the ghosts `σ` the edge gives. The proofs of the steps (`Arm.lean` and on) read the
facts of a generic leaf from them.

The ghosts an edge gives:

- `σArm j S`: at an arm's end, the arm's offsets (`100` on, `opnds`) and the tuple words known before
  any call (`known0`), as the arm reads them from the instruction (region `11`); a `KECCAK`'s flag
  word (ghost `91`) as the leaf `S` has it in R15;
- `σTab`: `TABLES`' first buffer (ghost `74`, region `12`'s base), at `TABLES + 8`;
- `σCall j`: the tuple's word `0`, the opcode's power, read from `TABLES`' first buffer;
- `σSt j`: at the stores, the tuple's words the arm leaves zero, and the stored words' addresses
  (`92` on, `stAddr`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew

@[expose] public section

/-! ## The conditions -/

/-- `TABLES`' `Once` word not `0` (`testl %eax, %eax; jne`). -/
def onceC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 8 48 4) (.load 8 48 4)) (.lit 0))

/-- `TABLES`' first table's length below `j + 1` (the bounds check of `TABLES[0][j]`). -/
def lenC (j : Nat) : SBool :=
  if j = 0 then .cmp .eq .W64 (.load 8 16 8) (.lit 0) else .cmp .ult .W64 (.load 8 16 8) (.lit (j + 1))

/-- The writes of a leaf of the loop: the frame, below the return address. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, fsz)]

/-- The ranges a call may write: `TABLES`. -/
def climT : List (Nat × Nat × Nat) := [(8, 0, 56)]

/-- A leaf's call returns where the cut's walk's calls return (`Stop.RetOk`). -/
def retOkB (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .call _ i => i == A.ret
  | .callAt _ i => i == A.ret
  | _ => true

/-! ## The ghosts the edges give -/

/-- A `u32` of the instruction at `o`. -/
def ld4 (o : Nat) : Sym := .load 11 o 4

/-- A `DEREF`'s flag `mode = k` as its arm computes it (`cmpb $k, %al; sete %cl`). -/
def derefSym (k : Nat) : Sym :=
  .bin .merge .W8 (.lit 0)
    (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 11 1 1)) (.lit k)) (.lit 1) (.lit 0))

/-- The ghosts an arm gives before its first call, from the leaf `S`. -/
def σArm (j : Nat) (S : SState) : List (Nat × Sym) :=
  match j with
  | 2 => [(100, ld4 4), (82, .load 11 8 8), (83, .load 11 16 8), (84, .load 11 24 8)]
  | 3 => [(100, ld4 4), (101, ld4 8), (102, ld4 12), (84, derefSym 1), (85, derefSym 2)]
  | 5 => (91, (S.reg .r15).getD (.lit 0)) :: (List.range 10).map fun s ↦ (100 + s, ld4 (8 + 4 * s))
  | _ => [(100, ld4 4), (101, ld4 8), (102, ld4 12)]

/-- `TABLES`' first buffer. -/
def σTab : List (Nat × Sym) := [(74, .load 8 8 8)]

/-- The tuple's word `0`: word `j` of `TABLES`' first buffer. -/
def σCall (j : Nat) : List (Nat × Sym) := [(80, .load 12 (8 * j) 8)]

/-- The tuple words known after `t` calls. -/
def knownAll (j : Nat) : List Nat := knownAt j (nCalls j)

/-- At the stores: the words the arm leaves zero, the stored words' addresses. -/
def σSt (j : Nat) : List (Nat × Sym) :=
  ((List.range 12).filter fun i ↦ !(knownAll j).contains i).map (fun i ↦ (80 + i, .lit 0)) ++
    (List.range 12).map fun k ↦ (92 + k, stAddr k)

/-! ## The leaves -/

/-- `σ` keeps the loop's ghosts `30` to `55`. -/
def keepsCore (σ : List (Nat × Sym)) : Bool := σ.all fun q ↦ q.1 < 30 || 56 ≤ q.1

/-- A leaf at cut `B` under `σ`, writing the frame only: the edge's checks. -/
def nextOk (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) : Bool :=
  edgeOk2 σ A B p S limF && (A.dirty ++ limF).all (covered σ [] A B) && keepsCore σ

/-- A call leaf of a callee writing `TABLES` only, RAX into ghost `x`: the edge's checks. -/
def callEdgeOk (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (A B : Cut2) (S : SState) :
    Bool :=
  callOk2 σ res [] A B 12 S limF climT [] &&
    (A.dirty ++ limF ++ climT).all (covered σ (exOf res []) A B) &&
    S.reg .rsp == some (.ptr 0 0) && B.rs.length ≤ 12 && B.aliases.isEmpty && B.bounds.isEmpty &&
    keepsCore σ

/-- RDI the `u32` of ghost `q`. -/
def rdiOk (q : Nat) (S : SState) : Bool :=
  S.reg .rdi == some (.un .trunc .W32 (.var q)) || S.reg .rdi == some (.un (.bytes 0 4) .W64 (.var q))

/-- A path refuted under every valid flag combination. -/
def flagsRefuted (cs : List (SBool × Bool)) : Bool :=
  validFlags.all fun f ↦ cs.any fun c ↦ cevB (vOf f) c.1 == some !c.2

/-- The flag word `s` a path computes, under every valid combination it may take. -/
def flagsWord (cs : List (SBool × Bool)) (s : Sym) : Bool :=
  validFlags.all fun f ↦ (cs.any fun c ↦ cevB (vOf f) c.1 == some !c.2) ||
    cev (vOf f) s == some (BitVec.ofNat 64 (ProverAsm.Model.Shim.flagNat f))

/-- **An arm's leaf**: to `ini j` (`TABLES` not built), to `tab j b` (built), or, a `KECCAK`'s
flags no word encodes, to `err87` (refuted); a `KECCAK`'s flag word that of its flags. -/
def armLeafOk (j : Nat) (lf : Leaf) : Bool :=
  let σ := σArm j lf.S
  ((lf.stop == .at (iniAt.getD j 0) && lf.conds.contains (onceC, true) &&
      nextOk σ (arm j) (ini j) 12 lf.S) ||
    (lf.stop == .at (tabAt.getD j 0) && lf.conds.contains (onceC, false) &&
      nextOk (σ ++ σTab) (arm j) (tab j false) 12 lf.S &&
      nextOk (σ ++ σTab) (arm j) (tab j true) 12 lf.S)) &&
    (j != 5 || flagsWord lf.conds ((lf.S.reg .r15).getD (.lit 0))) ||
  (j == 5 && lf.stop == .at label_87Offset && flagsRefuted lf.conds)

/-- `OnceLock<[Vec<K>; 2]>::initialize` for `g_pow`'s `TABLES`. -/
def gInitLabel : Label :=
  "_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockAINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCs2L9M1WNSt1a_8verifier5field1KEj2_E10initializeNCINvB2_11get_or_initNCNvNtCsd8h9mZOP97a_3isa7program5g_pow0E0zEB2I_"

/-- **The initializer's call**: `OnceLock::initialize`, back at `rin j`. -/
def iniLeafOk (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call gInitLabel (iniAt.getD j 0 + 2) &&
    callEdgeOk [] [] (ini j) (rin j) lf.S

/-- **Back from the initializer**: to `tab j b`. -/
def rinLeafOk (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at (tabAt.getD j 0) && nextOk σTab (rin j) (tab j false) 12 lf.S &&
    nextOk σTab (rin j) (tab j true) 12 lf.S

/-- **`TABLES` built**: the bounds check's panic, or the first call of `g_pow` on offset `0`. -/
def tabLeafOk (j : Nat) (lf : Leaf) : Bool :=
  (lf.stop == .at label_26Offset && lf.conds.contains (lenC j, true)) ||
  (lf.stop == .call gPowLabel (callRet j 1) && rdiOk 100 lf.S &&
    callEdgeOk (σCall j) [(.rax, 80 + resIdx j 1)] (tab j false) (aft j 1) lf.S &&
    callEdgeOk (σCall j) [(.rax, 80 + resIdx j 1)] (tab j true) (aft j 1) lf.S)

/-- **After call `t`**: the next call of `g_pow` on offset `t`, or, the last, to the stores. -/
def aftLeafOk (j t : Nat) (lf : Leaf) : Bool :=
  if t < nCalls j then
    lf.stop == .call gPowLabel (callRet j (t + 1)) && rdiOk (100 + t) lf.S &&
      callEdgeOk [] [(.rax, 80 + resIdx j (t + 1))] (aft j t) (aft j (t + 1)) lf.S
  else
    lf.stop == .at label_73Offset && edgeOk2 (σSt j) (aft j t) st 12 lf.S limF &&
      (aft j t).dirty.all (covered (σSt j) [] (aft j t) st) &&
      limF.all (covered (σSt j) [] (aft j t) st) && keepsCore (σSt j)

/-! ## The stores and the dispatch -/

/-- A sum of the loop's multiples of `n` (ghosts `40` to `55` but `48`) and of `pc` (ghost `32`):
its coefficients of `n` and `pc`. -/
def linN : Sym → Option (Nat × Nat)
  | .var q =>
    if q = 32 then some (0, 1)
    else if 40 ≤ q ∧ q < 56 ∧ q ≠ 48 then some (encMult.getD (q - 40) 0, 0) else none
  | .bin .add .W64 a b => match linN a, linN b with
    | some (a1, b1), some (a2, b2) => some (a1 + a2, b1 + b2)
    | _, _ => none
  | .bin .mul .W64 a (.lit c) => (linN a).map fun x ↦ (x.1 * c, x.2 * c)
  | _ => none

/-- A store's bounds check failed (`(3 + i) n + pc ≥ 16 n`), which `pc < n` refutes. -/
def boundFail (c : SBool × Bool) : Bool :=
  c.2 && match c.1 with
    | .not (.cmp .ult .W64 x (.var 40)) => match linN x with
      | some (a, 1) => a < 16
      | _ => false
    | _ => false

/-- The last instruction (`addq $-48, %r9; je .LBB188_90`). -/
def lastC : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551568) (.var 34)) (.lit 0)

/-- The stores' writes: the frame and the twelve words. -/
def limSt : List (Nat × Nat × Nat) := limF ++ (List.range 12).map fun k ↦ (12 + k, 0, 8)

/-- The next instruction, past the stored one; R9 the bytes left after it. -/
def σNx : List (Nat × Sym) := [(35, .ptr 11 48), (34, .bin .add .W64 (.lit 18446744073709551568) (.var 34))]

/-- The leaf's stores: word `k` of the tuple (ghost `80 + k`) at region `12 + k`. -/
def storesOk (S : SState) : Bool :=
  (List.range 12).all fun k ↦ (List.range 8).all fun i ↦
    findWrite (12 + k) i S.mem == some (.var (80 + k), i)

/-- A leaf of the stores to `B` (`valid0`, `nx`) under `σ`: the edge's checks, the frame's writes
covered, the stored words' regions dropped. -/
def stEdgeOk (σ : List (Nat × Sym)) (B : Cut2) (S : SState) : Bool :=
  edgeOk2 σ st B 11 S limSt && (st.dirty ++ limSt).all (fun q ↦ 12 ≤ q.1 || covered σ [] st B q) &&
    storesOk S

/-- **The stores' leaves**: a failed bounds check (refuted), the last instruction's to `valid0`, or
to the next instruction (`nx`). -/
def stLeafOk (lf : Leaf) : Bool :=
  (lf.stop == .at label_327Offset && lf.conds.any boundFail) ||
  (lf.stop == .at label_90Offset && lf.conds.contains (lastC, true) && stEdgeOk [] valid0 lf.S) ||
  (lf.stop == .at nxAt && lf.conds.contains (lastC, false) && stEdgeOk σNx nx lf.S)

/-- The jump through `.LJTI188_0` on the next instruction's tag. -/
def jtSym : Sym :=
  .bin .add .W64 (.label ".LJTI188_0")
    (.un (.sext .W32) .W64 (.loadx 9 0 (.bin .mul .W64 tagSym (.lit 4)) 4))

/-- The next instruction's `pc`. -/
def σInc : List (Nat × Sym) := [(32, .bin .add .W64 (.var 32) (.lit 1))]

/-- **The dispatch's leaf**: the jump through the table, to any arm under `σInc`. -/
def nxLeafOk (lf : Leaf) : Bool :=
  lf.stop == .jmpAt jtSym && (List.range 6).all fun t ↦
    edgeOk2 σInc nx (arm t) 12 lf.S limF && (nx.dirty ++ limF).all (covered σInc [] nx (arm t))

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
