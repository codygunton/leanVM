module

public import ProverX64V3Clmul.Whir.LigeroOpen.Facts
public import ProverAsm.Model.Merkle.Open.Cut
public import ProverAsm.Commit.X64.Finish.Nodes

/-!
# `LigeroWitness::open` after the opened rows: the cuts between its parts

Each part of the code goes from one of these cuts to the next: `c193` the groups of the queries are there, `c356` the local tree too, `c385` the queries sorted and each once, `c643` the rows' tokens, `c960` all tokens of the opening.

Ghosts that stay from their cut on: `33` the capacity of the groups' list, `34` its buffer, `35` its length; `36` the local tree's buffer, `37` its count of nodes, `44` the count of its leaves; `38` the sorted queries' buffer, `39` their
count; `40` the tokens' list, `41` its capacity, `42` its length; `45` the scalars of the result; `46` the tree's nodes, `47` their count.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Statement.Commit (cutOf)
open ProverAsm.Model.Merkle (CutTree Builder flatStart)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.CutTree

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

/-- The words that the end needs. -/
def WE : List Write := [fw 32 (.var 2), fw 216 (.var 30), fw 224 (.var 32), fw 232 (.var 45), fw 256 (.var 26), fw 280 (.var 23), fw 288 (.var 22)]

/-- The words that the levels need too. -/
def WM : List Write := [fw 8 (.lit 16), fw 48 (.var 25), fw 56 (.var 3), fw 72 (.var 24), fw 136 (.var 4), fw 152 (.var 28)] ++ WE

def c193 : Cut2 := L.cut 193 [] [] [] [(.rsp, .ptr 0 8), (.rbp, .var 22), (.rbx, .var 28), (.r15, .var 27)] ([fw 328 (.var 33), fw 336 (.var 34), fw 344 (.var 35)] ++ WM) (ret := 242)

/-- The words of the groups and of the local tree. -/
def WG : List Write := [fw 40 (.var 34), fw 248 (.var 33), fw 208 (.var 35), fw 88 (.var 36), fw 184 (.var 44)]

def c356 : Cut2 := L.cut 356 [(4, 176)] [] [] [(.rsp, .ptr 0 8), (.rbp, .var 22), (.r15, .var 37), (.r13, .lit 16)] (fw 80 (.var 27) :: (WG ++ WM)) (aliases := [(.var 4, 4, 0)]) (ret := 368)

def c385 : Cut2 := L.cut 385 [] [] [] [(.rsp, .ptr 0 8), (.rbp, .var 22), (.r15, .var 37), (.r13, .lit 16), (.rbx, .var 25), (.r14, .var 38), (.r8, .var 39)]
  (fw 80 (.var 27) :: fw 144 (.var 43) :: (WG ++ WM)) (ret := 405)

def c643 : Cut2 := L.cut 643 [(4, 176)] [] [] [(.rsp, .ptr 0 8), (.rbx, .var 25), (.r14, .var 38), (.r9, .var 42)]
  ([⟨4, 128, 8, .var 46⟩, ⟨4, 136, 8, .var 47⟩, fw 376 (.var 41), fw 384 (.var 40), fw 16 (.var 37), fw 160 (.var 39), fw 144 (.var 43), fw 40 (.var 34), fw 248 (.var 33), fw 208 (.var 35), fw 88 (.var 36), fw 184 (.var 44), fw 48 (.var 25), fw 136 (.var 4), fw 152 (.var 28)] ++ WE) (aliases := [(.var 4, 4, 0)])

def c960 : Cut2 := L.cut 960 [] [] [] [(.rsp, .ptr 0 8), (.rbx, .var 25), (.r14, .var 38), (.r15, .var 37)]
  ([fw 96 (.var 41), fw 104 (.var 40), fw 112 (.var 42), fw 40 (.var 34), fw 248 (.var 33), fw 88 (.var 36)] ++ WE) (ret := 975)

/-! ## What the blocks hold -/

/-- The cut tree of the commitment. -/
def Vw.tree (v : Vw) : CutTree := ⟨2 ^ v.a.N, cutOf v.a.N, fun j q ↦ ProverAsm.Statement.Commit.treeNode v.a.N v.a.word j q⟩
def Vw.gs (v : Vw) : List Nat := v.tree.groups v.a.qs
/-- The rows of the opened leaves, as bytes, and their local tree. -/
def Vw.rowsB (v : Vw) : List (List UInt8) := v.ps.map fun q ↦ (v.a.word q).flatMap LeanVM.Parameters.K.toBytes
def Vw.loc (v : Vw) : Builder := ProverAsm.Model.Merkle.openLocal keccakF1600 (cutOf v.a.N) 48 48 v.rowsB
/-- The nodes of the local tree below the cut. -/
def Vw.lc (v : Vw) : Nat := if cutOf v.a.N = 0 then 0 else flatStart v.ps.length (cutOf v.a.N)

def Vw.grp (v : Vw) (gp : BitVec 64) (gc : Nat) : Obj := .nums gp (8 * gc) v.gs.length fun i ↦ v.gs.getD i 0

/-- A block of bytes. -/
def Obj.bytes (p : BitVec 64) (c : Nat) (xs : List UInt8) : Obj where
  b := (p, c)
  P d := xs.length ≤ c ∧ BytesAt d p xs
  stay d d' h hP := ⟨hP.1, fun i hi ↦ (h _ (inRange_lt (a := p) (by show i < c; have := hP.1; omega))).trans (hP.2 i hi)⟩

/-- A block whose bytes say nothing. -/
def Obj.any (b : BitVec 64 × Nat) : Obj := ⟨b, fun _ ↦ True, fun _ _ _ _ ↦ trivial⟩

/-- **The local tree's nodes below the cut**, in the block of `c` nodes at `lp`. -/
def Vw.locO (v : Vw) (lp : BitVec 64) (c : Nat) : Obj where
  b := (lp, 32 * c)
  P d := ∀ l < cutOf v.a.N, ∀ i < v.ps.length / 2 ^ l, flatStart v.ps.length l + i < c ∧
    ∃ h, v.loc.nodes l i = some h ∧ BytesAt d (lp + BitVec.ofNat 64 (32 * (flatStart v.ps.length l + i))) (digestBytes h)
  stay d d' h hP l hl i hi := by
    obtain ⟨h1, n, h2, h3⟩ := hP l hl i hi
    refine ⟨h1, n, h2, fun t ht ↦ (h _ ?_).trans (h3 t ht)⟩
    have : t < 32 := by rwa [ProverAsm.Commit.X64.Finish.length_digestBytes] at ht
    rw [shift_add]
    exact inRange_lt (a := lp) (by show _ < 32 * c; omega)

/-- The local tree's block: there is none without a cut. -/
def Vw.locs (v : Vw) (lp : BitVec 64) : List Obj := if cutOf v.a.N = 0 then [] else [v.locO lp v.lc]

/-- The queries sorted, each once. -/
def Vw.once (v : Vw) : List Nat := dedupAdjacent (v.a.qs.mergeSort fun a b ↦ decide (a ≤ b))
def Vw.onceO (v : Vw) (qb : BitVec 64) : Obj := .nums qb (8 * v.nq) v.once.length fun i ↦ v.once.getD i 0

/-- The words of the tokens' list: capacity, buffer, length of each; the capacity is the length. -/
def hdW (ts : List (BitVec 64 × List UInt8)) (k : Nat) : Nat := let t := ts.getD (k / 3) (0, []); if k % 3 = 1 then t.1.toNat else t.2.length
def toksO (ts : List (BitVec 64 × List UInt8)) : List Obj := ts.map fun t ↦ .bytes t.1 t.2.length t.2
def listO (tp : BitVec 64) (c : Nat) (ts : List (BitVec 64 × List UInt8)) : Obj := .nums tp (24 * c) (3 * ts.length) (hdW ts)

/-- The blocks from the groups on. -/
def osG (v : Vw) (ob gp : BitVec 64) (gc : Nat) : List Obj := v.grp gp gc :: osL v ob (16 * v.nq)

/-! ## The facts -/

/-- **What the walk reads of the commitment's tree**: its kept nodes, in the caller's memory, and the count of its leaves. -/
structure Tr [Kraken.Labels] (x : Fx) (v : Vw) : Prop where
  ps : v.ps = v.tree.groupPositions v.a.qs
  rows : ∀ q ∈ v.a.qs, q < 2 ^ v.a.N
  len : ∀ q < 2 ^ v.a.N, (v.a.word q).length = 48
  size : WordAt x.m0.dmem (v.a.w + BitVec.ofNat 64 152) 8 (2 ^ v.a.N)
  ptr : WordAt x.m0.dmem (v.a.w + BitVec.ofNat 64 128) 8 v.a.b.nodes.toNat
  cnt : WordAt x.m0.dmem (v.a.w + BitVec.ofNat 64 136) 8 (ProverAsm.Statement.Commit.cutNodes v.a.N (cutOf v.a.N) v.a.word).length
  nodes : In x.Rd v.a.b.nodes (32 * (ProverAsm.Statement.Commit.cutNodes v.a.N (cutOf v.a.N) v.a.word).length)
  digests : ProverAsm.Statement.Commit.DigestsAt x.m0.dmem v.a.b.nodes (ProverAsm.Statement.Commit.cutNodes v.a.N (cutOf v.a.N) v.a.word)
  dim : 0 < v.a.N ∧ v.a.N ≤ 56

/-- The groups are there. -/
structure Gr [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (g : Nat → BitVec 64) : Prop extends Gh v g where
  g30 : g 30 = BitVec.ofNat 64 (16 * v.nq)
  g32 : g 32 = ob
  g33 : g 33 = BitVec.ofNat 64 gc
  g34 : g 34 = gp
  g35 : g 35 = BitVec.ofNat 64 v.gs.length
  g45 : g 45 = BitVec.ofNat 64 (16 * v.nq)

structure F193 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Gr v ob gp gc g where
  blk : Blk (osG v ob gp gc) d.dmem

/-- The local tree is there. -/
structure Lo [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (g : Nat → BitVec 64) : Prop extends Gr v ob gp gc g where
  g36 : g 36 = lp
  g37 : g 37 = BitVec.ofNat 64 v.lc
  g43 : g 43 = BitVec.ofNat 64 (2 ^ v.a.N)
  g44 : g 44 = BitVec.ofNat 64 v.ps.length

structure F356 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Gr v ob gp gc g where
  g36 : g 36 = lp
  g37 : g 37 = BitVec.ofNat 64 v.lc
  g44 : g 44 = BitVec.ofNat 64 v.ps.length
  blk : Blk (v.locs lp ++ osG v ob gp gc) d.dmem

structure F385 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Lo v ob gp gc lp g where
  blk : Blk (v.onceO qb :: (v.locs lp ++ osG v ob gp gc)) d.dmem
  g38 : g 38 = qb
  g39 : g 39 = BitVec.ofNat 64 v.once.length

/-- The tokens `ts` are in the list at `tp`, with room for `tc`; `qo` is the block of the known nodes. -/
structure Tk [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (qo : Obj) (tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Lo v ob gp gc lp g where
  blk : Blk (listO tp tc ts :: (toksO ts ++ qo :: (v.locs lp ++ osG v ob gp gc))) d.dmem
  g38 : g 38 = qo.b.1
  g40 : g 40 = tp
  g41 : g 41 = BitVec.ofNat 64 tc
  g42 : g 42 = BitVec.ofNat 64 ts.length

/-- **The rows' tokens**, one of each query, ascending. -/
structure F643 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Tk v ob gp gc lp (v.onceO qb) tp v.once.length ts g d where
  g39 : g 39 = BitVec.ofNat 64 v.once.length
  g46 : g 46 = v.a.b.nodes
  g47 : g 47 = BitVec.ofNat 64 (ProverAsm.Statement.Commit.cutNodes v.a.N (cutOf v.a.N) v.a.word).length
  toks : ts.map (·.2) = v.once.map fun q ↦ (v.a.word q).flatMap LeanVM.Parameters.K.toBytes

/-- **All tokens**: from the last to the first they are the canonical opening. -/
structure F960 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Tk v ob gp gc lp (.any (qb, 8 * v.nq)) tp tc ts g d where
  some : ts ≠ [] ∧ ∀ t ∈ ts, 0 < t.2.length
  few : (ts.flatMap (·.2)).length < 2 ^ 51
  opening : ts.reverse.flatMap (·.2) =
    (Id.run (buildTreeM (m := Id) keccakF1600 v.a.N v.a.word)).openingBytes ProverX64V3Clmul.Whir.Open.rowWords v.a.qs

end

end ProverX64V3Clmul.Whir.LigeroOpen
