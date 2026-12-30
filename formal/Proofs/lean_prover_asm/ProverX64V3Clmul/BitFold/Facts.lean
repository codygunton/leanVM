module

public import ProverX64V3Clmul.BitFold.Entry
public import ProverAsm.Runtime.X64.CallR

/-!
# `BitFold::new`, x86v3clmul: what each cut carries

The function as a table of cuts (`Cfg.spec2`): `node j` the cut, `fact c j` its facts, `μ c j` the
measure each edge lowers. The facts past the first `malloc`:

- `Pz`, after `memset`: chunk `j` (ghost 23) of `n_chunks`, tables `0` to `j - 1` in the tables'
  block (ghost 21), the stack table zero, region 5 the chunk's weights (base ghost 24);
- `Pt`, at the subset-sum loop's entry `v` (ghost 40): entries `k < v` of the stack table the subset
  sums of the chunk's weights, the others zero (`stabEntry`); region 6 table `j` in the block;
- `Pc`, after `memcpy`: tables `0` to `j` in the block;
- `Pd`, after the tables' loop: all `n_chunks` tables;
- `Pa2`, after the second `malloc`: the nibble block (ghost 26) or a null pointer;
- `Pn`, at the nibble loop's output byte `o` (ghost 30) of chunk `jj` (region 5): nibble entries
  `0` to `24 jj + o - 1` (ghost 28) in the nibble block.

The facts name the bytes `B` of blocks that the steps may touch. `Goal`: from cut `j` the run reaches `F` or a cut of lower measure, by the steps
of any `Conf` that has the function's bytes (`InK`): the machine's, or a claim's own. `MalAt`, `MalRet`: the two calls of `malloc`, which the
machine's run takes by its contract and a claim's leaves as the ends of its segments.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off UsizeAt)
open LeanVM.Parameters

@[expose] public section

/-- Chunk `j`'s eight weights, as the model reads them. -/
def wj (c : Call) (j : Nat) : Nat → E := fun t ↦ c.ws.toArray.getD (8 * j + t) 0

/-- Entry `k` of the stack table after the subset-sum loop's entries `1` to `v - 1`. -/
def stabEntry (c : Call) (j v k : Nat) : E := if k < v then subsetSum (wj c j) k else 0

/-- The tables' block's bytes. -/
abbrev tabsLen (c : Call) : Nat := tableBytes * c.nc

/-- The nibble block's bytes. -/
abbrev nibsLen (c : Call) : Nat := entryBytes * (24 * c.nc)

variable [Kraken.Labels]

/-- After `memset`: chunk `j` (ghost 23), tables `0` to `j - 1` in the block (ghost 21), the stack
table zero, region 5 the chunk's weights. -/
structure Pz (B : BitVec 64 → Prop) (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, tabsLen c)] d
  jlt : (g 23).toNat < c.nc
  tabs : TabsAt c (g 21) (g 23).toNat d.dmem
  g24 : g 24 = c.w + BitVec.ofNat 64 (192 * (g 23).toNat)
  zero : ∀ i < tableBytes, d.dmem.get? (c.base + BitVec.ofNat 64 (184 + i)) = some 0
  inT : ∀ q, InRange (g 21) (tabsLen c) q → B q

/-- At entry `v` (ghost 40) of the subset-sum loop of chunk `j`. -/
structure Pt (B : BitVec 64 → Prop) (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, tabsLen c)] d
  jlt : (g 23).toNat < c.nc
  tabs : TabsAt c (g 21) (g 23).toNat d.dmem
  g24 : g 24 = c.w + BitVec.ofNat 64 (192 * (g 23).toNat)
  g25 : g 25 = g 21 + BitVec.ofNat 64 (tableBytes * (g 23).toNat)
  vpos : 1 ≤ (g 40).toNat
  vlt : (g 40).toNat < 256
  stab : ∀ k < 259, BytesAt d.dmem (c.base + BitVec.ofNat 64 (184 + 24 * k))
    (E.toBytes (stabEntry c (g 23).toNat (g 40).toNat k))
  inT : ∀ q, InRange (g 21) (tabsLen c) q → B q

/-- After `memcpy`: tables `0` to `j` in the block. -/
structure Pc (B : BitVec 64 → Prop) (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, tabsLen c)] d
  jlt : (g 23).toNat < c.nc
  tabs : TabsAt c (g 21) ((g 23).toNat + 1) d.dmem
  inT : ∀ q, InRange (g 21) (tabsLen c) q → B q

/-- After the tables' loop: all the tables in the block. -/
structure Pd (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, tabsLen c)] d
  tabs : TabsAt c (g 21) c.nc d.dmem

/-- After the second `malloc`: the nibble block (ghost 26) handed out, or a null pointer. -/
structure Pa2 (B : BitVec 64 → Prop) (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  rt : ∃ σ', (g 26 = 0 ∧ RtNow c σ' [(g 21, tabsLen c)] d) ∨
    (g 26 ≠ 0 ∧ RtNow c σ' [(g 26, nibsLen c), (g 21, tabsLen c)] d)
  tabs : TabsAt c (g 21) c.nc d.dmem
  inB : g 26 ≠ 0 → ∀ q, InRange (g 26) (nibsLen c) q → B q

/-- At output byte `o` (ghost 30) of chunk `jj` of the nibble loop: entry `e = 24 jj + o` (ghost 28)
next, the earlier ones in the nibble block (ghost 26); region 5 the chunk's weights, R14 its end (ghost
32), the weights' end ghost 35, the vector's capacity ghost 34. -/
structure Pn (B : BitVec 64 → Prop) (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  n0 : g 26 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 26, nibsLen c), (g 21, tabsLen c)] d
  tabs : TabsAt c (g 21) c.nc d.dmem
  jlt : (g 28).toNat / 24 < c.nc
  o_eq : (g 30).toNat = (g 28).toNat % 24
  g24 : g 24 = c.w + BitVec.ofNat 64 (192 * ((g 28).toNat / 24))
  g32 : g 32 = c.w + BitVec.ofNat 64 (192 * ((g 28).toNat / 24 + 1))
  g34 : g 34 = BitVec.ofNat 64 (24 * c.nc)
  g35 : g 35 = c.w + BitVec.ofNat 64 (192 * c.nc)
  g29 : g 29 = g 26 + BitVec.ofNat 64 (64 * (g 28).toNat)
  nibs : NibsAt c (g 26) (g 28).toNat d.dmem
  inN : ∀ q, InRange (g 26) (nibsLen c) q → B q

/-! ## The table of cuts -/

/-- The cuts, by number. -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => alloc1
  | 2 => zeroed
  | 3 => tab
  | 4 => copied
  | 5 => tabDone
  | 6 => alloc2
  | _ => nib

/-- Each cut's facts. -/
def fact (B : BitVec 64 → Prop) (c : Call) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Pe c
  | 1 => Pa1 B c
  | 2 => Pz B c
  | 3 => Pt B c
  | 4 => Pc B c
  | 5 => Pd c
  | 6 => Pa2 B c
  | _ => Pn B c

/-- The nibble block, the heap the nibble loop writes. -/
def Hn (c : Call) (g : Nat → BitVec 64) (a : BitVec 64) : Prop := InRange (g 26) (nibsLen c) a

/-- Each cut's heap part: the nibble block at the nibble loop, none before. -/
def heap (c : Call) : Nat → (Nat → BitVec 64) → BitVec 64 → Prop
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => NoH
  | _ => Hn c

/-- The measure: the phases in order, the chunks left, the steps left in a chunk. -/
def μ (_ : Call) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => 4000000
  | 1, _, _ => 3000000
  | 2, g, _ => 1000000 + 1000 * ((g 22).toNat - (g 23).toNat) + 900
  | 3, g, _ => 1000000 + 1000 * ((g 22).toNat - (g 23).toNat) + 800 - (g 40).toNat
  | 4, g, _ => 1000000 + 1000 * ((g 22).toNat - (g 23).toNat)
  | 5, _, _ => 900000
  | 6, _, _ => 800000
  | _, g, _ => 24 * (g 22).toNat - (g 28).toNat

/-- **The return**: the two blocks `T` and `N`, the result's words, and what the run wrote, by the function's own facts; `Ret.post` is `NewPost`. -/
def Ret (c : Call) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ Rows c ∧ st.data.df = false ∧ ∃ σ' T N,
    SavedOff (fun p ↦ c.σ.own p ∨ False) c.m0 st.data ∧
    SameOutside c.m0.dmem st.data.dmem (fun q ↦ c.σ.own q ∨ scratch c.m0 c.n q ∨ InRange c.out outBytes q ∨ (c.m0.dmem.get? q).isNone) ∧
    RtNow c σ' [(N, nibsLen c), (T, tabsLen c)] st.data ∧
    UsizeAt st.data.dmem c.out c.nc ∧ UsizeAt st.data.dmem (off c.out 8) T.toNat ∧ UsizeAt st.data.dmem (off c.out 16) c.nc ∧
    UsizeAt st.data.dmem (off c.out 24) (24 * c.nc) ∧ UsizeAt st.data.dmem (off c.out 32) N.toNat ∧ UsizeAt st.data.dmem (off c.out 40) (24 * c.nc) ∧
    UsizeAt st.data.dmem (off c.out 48) c.nc ∧ TabsAt c T c.nc st.data.dmem ∧ NibsAt c N (24 * c.nc) st.data.dmem

/-- The return, or a stop. -/
def Q (c : Call) (st : MachineState) : Prop := Ret c st ∨ AtStop st

/-! ## The calls of `malloc` -/

/-- **At a call of `malloc`** for `n` bytes, the runtime at `σ'` and the function's blocks `bl`. -/
structure MalAt (c : Call) (σ' : RtState) (bl : List (BitVec 64 × Nat)) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "malloc"
  rsp : rspOf st.data = c.base
  rdi : (reg st.data .rdi).toNat = n
  pos : 0 < n
  df : st.data.df = false
  rt : RtNow c σ' bl st.data
  kept : KeptOff c.σ.own c.m0.dmem st.data.dmem

/-- **`malloc` has returned** from `st` to `st'`: RAX is `0`, or a new block of the function. -/
structure MalRet (c : Call) (σ' : RtState) (bl : List (BitVec 64 × Nat)) (n : Nat) (st st' : MachineState) : Prop where
  pc : st'.pc = retOf st.data
  rsp : rspOf st'.data = rspOf st.data + 8#64
  df : st'.data.df = false
  eff : RtEff c σ' st.data st'.data
  res : ∃ σ'', reg st'.data .rax = 0 ∧ RtNow c σ'' bl st'.data ∨ reg st'.data .rax ≠ 0 ∧ RtNow c σ'' ((reg st'.data .rax, n) :: bl) st'.data

end

@[expose] public section

variable [Host]

/-- **The bytes of a run in `K`**: the function's stack, its result and the block's bytes `B` to write, the weights and the GOT slots to read. -/
structure InK (K : ProverAsm.Runtime.X64.Conf) (B : BitVec 64 → Prop) (c : Call) : Prop where
  frame : ∀ q, scratchRet c.m0 c.n q → K.Rd q ∧ K.Wr q
  out : ∀ q, InRange c.out outBytes q → K.Rd q ∧ K.Wr q
  w : ∀ q, InRange c.w (24 * c.len) q → K.Rd q
  got : ∀ l ∈ gotSyms, ∀ i < 8, K.Rd (gotAddr l + BitVec.ofNat 64 i)
  blk : ∀ q, B q → K.Rd q ∧ K.Wr q

/-- From cut `j` at `st`, by `K`'s steps: `F`, or a cut of lower measure on the same side of the second `malloc`. -/
def Goal (K : ProverAsm.Runtime.X64.Conf) (B : BitVec 64 → Prop) (k : Nat) (F : MachineState → Prop) (c : Call) (j : Nat) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  Eventually K.tr (fun st' ↦ F st' ∨ ∃ j' g', (j' ≠ 0 ∧ (j' ≤ 5 ↔ j ≤ 5)) ∧
    At2 k c.m0 frameSize (Out c) (heap c j') (node j') (fact B c j') g' st' (rtRel c.σ.own) ∧
      μ c j' g' st'.data < μ c j g st.data) st

end

end ProverX64V3Clmul.BitFold
