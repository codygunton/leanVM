module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.SortEdge
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Tree
public import ProverAsm.Bus.X64.BTree.Descent

/-!
# `Program::new`'s collect: the state the loop carries

From `coll` the code moves the map's entries into the `Vec` through an inline
`IntoIter::dying_next`, whose model is `BTree`'s at `progGeom` (`Tree.lean`). Every cut of the
collect carries `CS`: the blocks' loop (`PhaseG`) with the function holding the live nodes `live`,
the entries' buffers and the `Vec`'s; the map `t` of height `h` as it was at `coll` in the memory `D`
(`PShape`), its `count` the `Vec`'s capacity `L` (ghost `77`); after `k` entries moved, `F` of the
front's path freed, the live nodes those of `restBlocks t k` not in `F`, as in `D`; the `Vec`'s
buffer (ghost `73`) holding the first `k` entries; the live nodes each once; the height below `2^64`.

- `phaseG_write`: the loop's facts across writes on the stack and in the blocks besides the loop's.
- `nb_facts`, `nb_apart`: a block the function holds is live, mapped, not at `0`; two are apart.
- `frontAt_all`: the live shape after any `k ≤ count` entries, in `D`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.FrontAt BTree.ShapeAt)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-! ## The blocks the function holds -/

/-- The collect's blocks besides the loop's: the live nodes, the entries' buffers, the `Vec`'s. -/
def collNb (live : List HeapBlock) (t : PNode) (L : Nat) (buf : BitVec 64) : List HeapBlock :=
  live ++ (t.entries.flatMap valBlock ++ vecBlock 32 L buf.toNat)

section
variable [Host] (rt : Runtime) (r : Run)

/-- **The collect's state** after `k` entries moved, `F` freed (see the module's docstring). -/
def CS (cj : Nat) (t : PNode) (h : Nat) (D : DataMem) (k : Nat) (F live : List HeapBlock)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PhaseG rt r cj (collNb live t t.count (g 73)) g d ∧ PShape D h none t ∧
    g 77 = BitVec.ofNat 64 t.count ∧ t.count ≤ 2 ^ 14 ∧ k ≤ t.count ∧
    (∀ b, b ∈ live ↔ BTree.Live (BTree.restBlocks progGeom t k) F b) ∧
    BTree.Agree live D d.dmem ∧ ElemsAt d.dmem (g 73).toNat (t.entries.take k) ∧
    Mapped d.dmem (g 73) (32 * t.count) ∧ NoWrap (g 73) (32 * t.count) ∧
    (BTree.restBlocks progGeom t k).Nodup ∧ h < 2 ^ 64

end

/-! ## The cuts' facts -/

section
variable [Host] (rt : Runtime) (r : Run) (cj : Nat)
open ProverAsm.Bus.X64 (BTree.Split BTree.stepAt BTree.freedTo BTree.NodeD BTree.SlotD
  BTree.frontEdge BTree.path BTree.Step BTree.Step.blk BTree.nodeBlocks)

/-- RBX's front tag (R15's low bit) set. -/
def Tag (g : Nat → BitVec 64) : Prop := (g 79).toNat % 2 = 1

/-- After the head's decrement, entry `k` next: R12 `k`, `32(%rsp)` the entries left after it. -/
def Hd1 (t : PNode) (k : Nat) (g : Nat → BitVec 64) : Prop :=
  k < t.count ∧ g 74 = BitVec.ofNat 64 k ∧ g 78 = BitVec.ofNat 64 (t.count - k - 1)

/-- **At `pa`**: the map `t` non-empty, its nodes and entries' buffers the function's; RDI
`32 L` (ghost `82`), RBX the root (`69`), `24(%rsp)` the height (`70`), `32(%rsp)` `L` (`71`). -/
def PPa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h D, PhaseG rt r cj (BTree.nodeBlocks progGeom t ++ t.entries.flatMap valBlock) g d ∧
    PShape D h none t ∧ BTree.Agree (BTree.nodeBlocks progGeom t) D d.dmem ∧
    g 77 = BitVec.ofNat 64 t.count ∧ 0 < t.count ∧ t.count ≤ 2 ^ 14 ∧
    g 82 = BitVec.ofNat 64 (32 * t.count) ∧ g 69 = t.addr ∧ (g 70).toNat = h ∧
    g 71 = BitVec.ofNat 64 t.count ∧ Tag g

/-- **At `hd0`, the first entry**: nothing moved, the lazy root. -/
def PHd0 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h D live, CS rt r cj t h D 0 [] live g d ∧ 0 < t.count ∧ g 69 = t.addr ∧
    (g 70).toNat = h ∧ g 78 = BitVec.ofNat 64 t.count ∧ Tag g

/-- **At `al`**: a failed allocation, or `hd0`'s facts but `32(%rsp)` (ghost `71`). -/
def PAl (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 73 = 0 ∧ Host.refuses) ∨ g 73 ≠ 0 ∧ ∃ t h D live, CS rt r cj t h D 0 [] live g d ∧ 0 < t.count ∧ g 69 = t.addr ∧
    (g 70).toNat = h ∧ g 71 = BitVec.ofNat 64 t.count ∧ Tag g

/-- **At `rd`**, the lazy root's descent a step at a time: the node (ghost `75`) leads to the first
leaf edge in `h - done` loads, `done` (`83`) below the height's low three bits (`82`). -/
def PRd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h D live, CS rt r cj t h D 0 [] live g d ∧ Hd1 t 0 g ∧ (g 70).toNat = h ∧
    (g 83).toNat < (g 82).toNat ∧ (g 82).toNat = h % 8 ∧
    BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t 0) [] (BTree.frontEdge t 0)
      (h - (g 83).toNat) (g 75)

/-- **At `rx j`**, the descent by eight: the node leads to the leaf edge in `left - j` loads, `left`
(`82`) a positive multiple of eight. -/
def PRx (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h D live, CS rt r cj t h D 0 [] live g d ∧ Hd1 t 0 g ∧ 8 ∣ (g 82).toNat ∧ 8 ≤ (g 82).toNat ∧
    BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t 0) [] (BTree.frontEdge t 0)
      ((g 82).toNat - j) (g 75)

/-- **At `rt`, the first leaf** (ghost `75`), the front at its first edge. -/
def PRt (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h D live, CS rt r cj t h D 0 [] live g d ∧ Hd1 t 0 g ∧ g 75 = (BTree.frontEdge t 0).1 ∧
    (BTree.frontEdge t 0).2 = 0

/-- **At `hd`, entry `k ≥ 1`**: the front the edge after `k` entries, its leaf (`75`) and index
(`76`); `32(%rsp)` the entries left. -/
def PHd (t : PNode) (h : Nat) (D : DataMem) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ live, CS rt r cj t h D k [] live g d ∧ 0 < k ∧ k < t.count ∧ g 74 = BitVec.ofNat 64 k ∧
    g 78 = BitVec.ofNat 64 (t.count - k) ∧ g 75 = (BTree.frontEdge t k).1 ∧
    g 76 = BitVec.ofNat 64 (BTree.frontEdge t k).2 ∧ Tag g

/-- **At `cl`, the climb** at the path's `j`th node (`75`), RBP `j` (`81`), the first `j` freed. -/
def PCl (t : PNode) (h : Nat) (D : DataMem) (k : Nat) (pre : List BTree.Step) (s : BTree.Step)
    (post : List BTree.Step) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ live, CS rt r cj t h D k (BTree.freedTo progGeom t k j) live g d ∧
    Hd1 t k g ∧ BTree.Split progGeom D t h k pre s post ∧ j < pre.length ∧
    g 75 = (BTree.stepAt progGeom t k j).addr ∧ g 81 = BitVec.ofNat 64 j

/-- **At `cc`, its `free`**: RDI the node (`89`), RBX its parent (`88`), R15 the parent's edge
(`79`), RBP `j + 1`. -/
def PCc (t : PNode) (h : Nat) (D : DataMem) (k : Nat) (pre : List BTree.Step) (s : BTree.Step)
    (post : List BTree.Step) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ live, CS rt r cj t h D k (BTree.freedTo progGeom t k j) live g d ∧
    Hd1 t k g ∧ BTree.Split progGeom D t h k pre s post ∧ j < pre.length ∧
    g 89 = (BTree.stepAt progGeom t k j).addr ∧ g 88 = (BTree.stepAt progGeom t k (j + 1)).addr ∧
    g 79 = BitVec.ofNat 64 (BTree.stepAt progGeom t k (j + 1)).idx ∧ g 81 = BitVec.ofNat 64 (j + 1)

/-- **At `ca`, after it**: the first `j + 1` freed. -/
def PCa (t : PNode) (h : Nat) (D : DataMem) (k : Nat) (pre : List BTree.Step) (s : BTree.Step)
    (post : List BTree.Step) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ live, CS rt r cj t h D k (BTree.freedTo progGeom t k (j + 1)) live g d ∧
    Hd1 t k g ∧ BTree.Split progGeom D t h k pre s post ∧ j < pre.length ∧
    g 88 = (BTree.stepAt progGeom t k (j + 1)).addr ∧
    g 79 = BitVec.ofNat 64 (BTree.stepAt progGeom t k (j + 1)).idx ∧ g 81 = BitVec.ofNat 64 (j + 1)

/-- What the descent to the next leaf edge keeps: the climbed nodes freed, the entry's node `s`
(`84`), its index (`79`), RBP the nodes climbed (`81`). -/
def BaseN (t : PNode) (h : Nat) (D : DataMem) (live : List HeapBlock) (k : Nat)
    (pre : List BTree.Step) (s : BTree.Step) (post : List BTree.Step) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  CS rt r cj t h D k (pre.map BTree.Step.blk) live g d ∧ Hd1 t k g ∧
    BTree.Split progGeom D t h k pre s post ∧ pre ≠ [] ∧ g 84 = s.addr ∧
    g 81 = BitVec.ofNat 64 pre.length ∧ g 79 = BitVec.ofNat 64 s.idx

/-- **At `nr`**: the edge word (`75`) `climbed - done` loads from the leaf edge. -/
def PNr (t : PNode) (h : Nat) (D : DataMem) (k : Nat) (pre : List BTree.Step) (s : BTree.Step)
    (post : List BTree.Step) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ live, BaseN rt r cj t h D live k pre s post g d ∧
    (g 83).toNat < (g 82).toNat ∧ (g 82).toNat = pre.length % 8 ∧
    BTree.SlotD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
      (BTree.frontEdge t (k + 1)) (pre.length - (g 83).toNat) (g 75)

/-- **At `nx j`**: the edge word (`j = 0`) or the node (`75`), `left - j` loads from the leaf edge. -/
def PNx (t : PNode) (h : Nat) (D : DataMem) (k : Nat) (pre : List BTree.Step) (s : BTree.Step)
    (post : List BTree.Step) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ live, BaseN rt r cj t h D live k pre s post g d ∧
    8 ∣ (g 82).toNat ∧ 8 ≤ (g 82).toNat ∧
    if j = 0 then BTree.SlotD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
      (BTree.frontEdge t (k + 1)) (g 82).toNat (g 75)
    else BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
      (BTree.frontEdge t (k + 1)) ((g 82).toNat - j) (g 75)

/-- **At `st`, entry `k`**: in the node `s` (`84`) at index `s.idx` (`79`), the climbed nodes freed;
the front the edge after it, its leaf (`75`) and index (`76`). -/
def PSt (t : PNode) (h : Nat) (D : DataMem) (k : Nat) (pre : List BTree.Step) (s : BTree.Step)
    (post : List BTree.Step) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ live, CS rt r cj t h D k (pre.map BTree.Step.blk) live g d ∧ Hd1 t k g ∧
    BTree.Split progGeom D t h k pre s post ∧ g 84 = s.addr ∧ g 79 = BitVec.ofNat 64 s.idx ∧
    g 75 = (BTree.frontEdge t (k + 1)).1 ∧ g 76 = BitVec.ofNat 64 (BTree.frontEdge t (k + 1)).2

/-- **At `st2`**: `st`'s facts, RAX the value's capacity (`86`), RCX the value (`87`), the `Vec`'s
slot `k` (`85`). -/
def PSt2 (t : PNode) (h : Nat) (D : DataMem) (k : Nat) (pre : List BTree.Step) (s : BTree.Step)
    (post : List BTree.Step) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ live, CS rt r cj t h D k (pre.map BTree.Step.blk) live g d ∧ Hd1 t k g ∧
    BTree.Split progGeom D t h k pre s post ∧ g 84 = s.addr ∧ g 79 = BitVec.ofNat 64 s.idx ∧
    g 75 = (BTree.frontEdge t (k + 1)).1 ∧ g 76 = BitVec.ofNat 64 (BTree.frontEdge t (k + 1)).2 ∧
    g 86 = BitVec.ofNat 64 (t.entries.getD k (0, 0, 0, 0)).2.1 ∧
    g 87 = s.addr + BitVec.ofNat 64 (96 + 24 * s.idx) ∧ g 85 = g 73 + BitVec.ofNat 64 (32 * k)

/-- **At `z`**, every entry moved: the path's `j`th node (`75`), the first `j` freed; the `Vec`'s
capacity (`106`) its length. -/
def PZ (t : PNode) (h : Nat) (D : DataMem) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ live, CS rt r cj t h D t.count (BTree.freedTo progGeom t t.count j) live g d ∧
    j < (BTree.path progGeom t t.count).length ∧ g 75 = (BTree.stepAt progGeom t t.count j).addr ∧
    g 106 = g 77

/-- **At `zl`**: the `free` of the path's `j`th node (`89`) below the root, RBX its parent (`88`). -/
def PZl (t : PNode) (h : Nat) (D : DataMem) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ live, CS rt r cj t h D t.count (BTree.freedTo progGeom t t.count j) live g d ∧
    j + 1 < (BTree.path progGeom t t.count).length ∧
    g 89 = (BTree.stepAt progGeom t t.count j).addr ∧
    g 88 = (BTree.stepAt progGeom t t.count (j + 1)).addr ∧ g 106 = g 77

/-- **At `za`**: after it, the parent (`88`). -/
def PZa (t : PNode) (h : Nat) (D : DataMem) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ live, CS rt r cj t h D t.count (BTree.freedTo progGeom t t.count (j + 1)) live g d ∧
    j + 1 < (BTree.path progGeom t t.count).length ∧
    g 88 = (BTree.stepAt progGeom t t.count (j + 1)).addr ∧ g 106 = g 77

/-- **At `zc`**: the `free` of the root (`89`). -/
def PZc (t : PNode) (h : Nat) (D : DataMem) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ live, CS rt r cj t h D t.count (BTree.freedTo progGeom t t.count j) live g d ∧
    j + 1 = (BTree.path progGeom t t.count).length ∧
    g 89 = (BTree.stepAt progGeom t t.count j).addr ∧ g 106 = g 77

/-- **At `zf0`**: the map freed, the `Vec` of its entries. -/
def PZf0 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ es, VecG rt r cj es g d) ∧ g 106 = g 77

/-- **At `zd`**, an empty map's descent from the root a step at a time. -/
def PZd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h D live, CS rt r cj t h D 0 [] live g d ∧ t.count = 0 ∧ (g 70).toNat = h ∧
    (g 83).toNat < (g 82).toNat ∧ (g 82).toNat = h % 8 ∧
    BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t 0) [] (BTree.frontEdge t 0)
      (h - (g 83).toNat) (g 75) ∧ g 106 = g 77

/-- **At `zx j`**, by eight. -/
def PZx (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h D live, CS rt r cj t h D 0 [] live g d ∧ t.count = 0 ∧ 8 ∣ (g 82).toNat ∧
    8 ≤ (g 82).toNat ∧ BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t 0) []
      (BTree.frontEdge t 0) ((g 82).toNat - j) (g 75) ∧ g 106 = g 77

end

/-! ## The loop's facts across writes -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A block the function holds**: live, data memory, not wrapping, not at `0`, nonempty. -/
theorem nb_facts {nb : List HeapBlock} {d : MachineData} (h : RtIn Tb rt r.σ0 r.m0 nb d)
    {x : HeapBlock} (hx : x ∈ nb) :
    ∃ σ : RtState, x ∈ σ.live ∧ Mapped d.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ x.1 ≠ 0 ∧ 0 < x.2 ∧
      x.1.toNat + x.2 < 2 ^ 64 := by
  obtain ⟨-, σ, hrt, -, -, -, ⟨-, how⟩, -, -⟩ := h
  have hl := (how x hx).2.1
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := hrt.2.1.1.2.2 x hl
  exact ⟨σ, hl, h1, h2, h3, h5, h6⟩

/-- **Two blocks the function holds**, at different places of its list, are apart. -/
theorem nb_apart {nb : List HeapBlock} {d : MachineData} (h : RtIn Tb rt r.σ0 r.m0 nb d)
    {x y : HeapBlock} (hx : x ∈ nb) (hy : y ∈ nb) (hne : x ≠ y) : Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨-, σ, hrt, -, -, -, ⟨-, how⟩, -, -⟩ := h
  exact pairwise_apart hrt.2.1.1.2.1 (how x hx).2.1 (how y hy).2.1 hne

/-- **The loop's facts across writes** on the stack and in blocks besides the loop's. -/
theorem phaseG_write (hr : r.Ok rt S) {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : PhaseG rt r cj ex g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a ∨ InRegions ex a) : PhaseG rt r cj ex g d' := by
  obtain ⟨hb, h2⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σ0, -, -, -, -, ⟨hnd, -⟩, -, -⟩ := hrt0
  set base := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj with hbase
  have hR' : ∀ a, R a → scratchRet r.m0 S a ∨ InRegions (base ++ ex) a := fun a ha =>
    (hR a ha).imp_right fun ⟨b, hb, hin⟩ => ⟨b, List.mem_append_right _ hb, hin⟩
  refine ⟨blkG_congr2 hb (fun b hb' i hi => hs _ fun ha => ?_) (RtIn.write hr.2 hrt hs hk hdf hR'),
    h2⟩
  have hbn : b ∈ base ++ ex := List.mem_append_left _ hb'
  obtain ⟨-, -, -, -, -, hlt⟩ := nb_facts hrt hbn
  rcases hR _ ha with hst | ⟨x, hx, hin⟩
  · obtain ⟨-, σ, -, -, -, -, ⟨-, how⟩, hnf, -⟩ := hrt
    exact live_off_stack hr.2 hnf (how b hbn).2.1 hi hst
  · have hxn : x ∈ base ++ ex := List.mem_append_right _ hx
    have hne : b ≠ x := fun he => (List.nodup_append.mp hnd).2.2 _ hb' _ hx he
    obtain ⟨-, -, -, hnwx, -, -, -⟩ := nb_facts hrt hxn
    exact not_inRange_of_apart (by unfold NoWrap; omega) hnwx (nb_apart hrt hbn hxn hne) hi hin

end

/-! ## The map's live shape -/

open ProverAsm.Bus.X64 in
/-- **The live shape after any `k ≤ count` entries**, in the memory of the map's shape. -/
theorem frontAt_all {D : DataMem} {h : Nat} {t : PNode} (hS : BTree.ShapeAt progGeom D h none t) :
    ∀ k ≤ t.count, BTree.FrontAt progGeom D h none t k
  | 0, _ => (BTree.frontAt_zero t h none).mpr hS
  | k + 1, hk => BTree.frontAt_succ t h k none (frontAt_all hS k (by omega)) (by simp; omega)

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
