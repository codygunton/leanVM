module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Place

/-!
# The descent's placement: its cuts, their facts and its steps

From `K` with a root node, the key's placement (`PlaceDescend`) runs through these cuts:

- `DC L` (`.LBB188_143`): the descent at a node of `L` entries (region `11`, its first `368` bytes,
  base ghost `80`), RAX the height left (`83`). Its calls return to `.LBB188_155 + 13` (a leaf's
  first `memmove`) when `L < 11`, to `.LBB188_163 + 4` (`malloc` for a split) when `L = 11`.
- `LM1 i`, `LM2 i` (`Ins.Cuts`): a non-full leaf's insert at `i`, after its keys', its values'
  `memmove`.
- `SA i` (`Ins.Cuts`): a full leaf's split for a key at `i`, `malloc(368)` returned (RAX `81`).
- `Cl` (`.LBB188_171`): the climb. A node (`left`, region `11`, base ghost `88`) was split at
  height `90` (R14 and R11 both); its right half (region `13`, base `95`) is detached (`parent`
  `0`); its middle entry (key `94` in R8, the `Vec`'s capacity `91` in RCX and `256(%rsp)`, its
  buffer `92` at `128(%rsp)`, its length `93` at `184(%rsp)`) goes into the left node's parent
  (region `12`, base `89`, R9). The key's entry: node `80` at `208(%rsp)`, index `79` at `72(%rsp)`
  and R10.
- `NR` (`.LBB188_218`): the split node was the root (RBX, region `11`, base `69`); the right half
  (region `12`, base `95`) at `80(%rsp)`, the middle entry at `168`, `56` (RCX), `176`, `240(%rsp)`.

The steps: `KStep` (`K` to `DC`), `DStep` (`DC` to a lower `DC`, the entry `PG`, `LM1 i`, `SA i`),
`LeafMove` (`LM1 i` to `PG`), `SplitLeaf` (`SA i` to `Cl` or `NR`), `ClimbStep` (`Cl` at height `h`
to `Cl` at `h + 1`, `PG` or `NR`), `NewRoot` (`NR` to `PG`). `place_descend_of` composes them, by
induction on the height left and on the climb's height.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Model.End
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

/-- The descent's calls' return: a leaf's `memmove` when the node is not full, else `malloc`. -/
def dret (L : Nat) : Nat := if L < 11 then label_155Offset + 13 else label_163Offset + 4

/-- **The descent** at a node of `L` entries (`.LBB188_143`): region `11` its first `368` bytes. -/
def DC (L : Nat) : Cut2 := D 368 (dret L)

/-- The climb's frame words: the insert's, R13's at `48`, the key's entry (`72`, `208`), the split's
height (`304`) and the middle entry's `Vec` (`256`, `128`, `184`). -/
def clW : List Write :=
  insW ++ [slotW 48 (.var 67), slotW 72 (.var 79), slotW 208 (.var 80), slotW 304 (.var 90),
    slotW 256 (.var 91), slotW 128 (.var 92), slotW 184 (.var 93)]

/-- **The climb** (`.LBB188_171`): the left node (region `11`), its parent (`12`), the right half
(`13`), the split's height in R14 and R11. -/
def Cl : Cut2 :=
  mk label_171Offset [(.rdi, .ptr 11 0), (.r9, .ptr 12 0), (.r12, .ptr 13 0), (.rcx, .var 91),
    (.r8, .var 94), (.r14, .var 90), (.r11, .var 90), (.r10, .var 79), (.r13, .var 67),
    (.rbx, .var 69), (.rbp, .var 74)] clW (extra := [(88, 368), (89, 464), (95, 368)])
    (born := [11, 12, 13])

/-- The new root's frame words: the insert's, R13's at `48`, the key's entry (`72`, `208`), the
split's height (`304`), the right half (`80`), the middle entry (`168`, `176`, `240`). -/
def nrW : List Write :=
  insW ++ [slotW 48 (.var 67), slotW 72 (.var 79), slotW 208 (.var 80), slotW 304 (.var 90),
    slotW 80 (.ptr 12 0), slotW 168 (.var 94), slotW 176 (.var 92), slotW 240 (.var 93)]

/-- **A new root** (`.LBB188_218`): the old root in RBX (region `11`), the right half (`12`). -/
def NR : Cut2 :=
  mk label_218Offset [(.rbx, .ptr 11 0), (.rcx, .var 91), (.r14, .var 90), (.r13, .var 67),
    (.rbp, .var 74)] nrW (extra := [(69, 368), (95, 368)]) (born := [11, 12])

/-! ## The facts -/

/-- **The nodes' links with one node detached** (at `x`): `Links`, but a node of `parent` `0` is the
root or the detached one. -/
structure LinksX (ns : List FNode) (root : BitVec 64) (H : Nat) (x : BitVec 64) : Prop where
  nodup : (ns.map (·.a)).Nodup
  hroot : ∃ r ∈ ns, r.a = root ∧ r.h = H ∧ r.p = 0
  ne0 : ∀ n ∈ ns, n.a ≠ 0
  top : ∀ n ∈ ns, n.p = 0 → n.a = root ∨ n.a = x
  up : ∀ n ∈ ns, n.p ≠ 0 → ∃ m ∈ ns, m.a = n.p ∧ m.h = n.h + 1 ∧ m.edges[n.pi]? = some n.a
  down : ∀ m ∈ ns, ∀ j (hj : j < m.edges.length), ∃ c ∈ ns, c.a = m.edges[j] ∧ c.p = m.a ∧
    c.pi = j ∧ c.h + 1 = m.h

/-- Entry `j`'s slot when the entries from `i` on moved up one (`b`). -/
def shf (b : Bool) (i j : Nat) : Nat := if b && decide (i ≤ j) then j + 1 else j

/-- **A leaf's memory mid-insert at `i`**: `FNode.At`, but the keys from `i` on one slot up (`k`),
the values from `i` on one slot up (`v`). -/
def _root_.ProverX64V3Clmul.Shim.ProgramNew.Chunk.FNode.AtIns (d : DataMem) (n : FNode) (i : Nat) (k v : Bool) : Prop :=
  n.vals.length < 11 ∧ WordAt d (off n.a 362) 2 n.vals.length ∧ UsizeAt d n.a n.p.toNat ∧
    (n.p ≠ 0 → WordAt d (off n.a 360) 2 n.pi) ∧
    (∀ j (hj : j < n.vals.length), UsizeAt d (off n.a (8 + 8 * shf k i j)) n.vals[j].1 ∧
      UsizeAt d (off n.a (96 + 24 * shf v i j)) n.vals[j].2.1 ∧
      UsizeAt d (off n.a (104 + 24 * shf v i j)) n.vals[j].2.2.1 ∧
      UsizeAt d (off n.a (112 + 24 * shf v i j)) n.vals[j].2.2.2 ∧
      n.vals[j].2.2.2 ≤ n.vals[j].2.1 ∧ n.vals[j].2.1 < 2 ^ 63) ∧
    n.h = 0 ∧ n.edges = []

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **The blocks loop's facts mid-insert**, block `cj`, the `w`th word the key: the function holds
the nodes' blocks `ns` and `ex`; each `Vec` at most `w - 1 - loW cj` long; room for one more entry. -/
def PBase (cj w : Nat) (ns : List FNode) (ex : List HeapBlock) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  BlkG rt r cj (flatBlocks ns ++ ex) g d ∧ cj < nBlk r.prog.length ∧
    g 67 = BitVec.ofNat 64 (16 * r.prog.length - 2 ^ 14 * (cj + 1)) ∧
    g 72 = g 31 + BitVec.ofNat 64 (8 * hiW r.prog.length cj) ∧
    loW cj < w ∧ w ≤ hiW r.prog.length cj ∧ g 74 = g 31 + BitVec.ofNat 64 (8 * w) ∧
    (g 71).toNat + 1 ≤ w - loW cj ∧ VecsOk ns (w - 1 - loW cj)

/-- **At the descent** (`DC L`): the map `ns` (root `69`, height `70`, length `71`) unchanged, the
node `n` at hand (`80`, `L` entries) at height `83`. -/
def PD (cj w L : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns n, PBase rt r cj w ns [] g d ∧ Links ns (g 69) (g 70).toNat ∧ entries ns = (g 71).toNat ∧
    (∀ m ∈ ns, m.At d.dmem) ∧ n ∈ ns ∧ n.a = g 80 ∧ n.h = (g 83).toNat ∧ n.vals.length = L

/-- **A leaf's insert at `i`, its keys moved** (`LM1 i`): the leaf `n` (`80`, `L` entries, `85`) holds
its keys from `i` on one slot up; R12 (`84`) the keys' bytes moved. -/
def PLM1 (cj w i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns n, PBase rt r cj w ns [] g d ∧ Links ns (g 69) (g 70).toNat ∧ entries ns = (g 71).toNat ∧
    (∀ m ∈ ns, m.a ≠ n.a → m.At d.dmem) ∧ n ∈ ns ∧ n.a = g 80 ∧ i < n.vals.length ∧
    n.AtIns d.dmem i true false ∧ (g 85).toNat = n.vals.length ∧
    (g 84).toNat = 8 * (n.vals.length - i)

/-- **A leaf's insert at `i`, its keys and values moved** (`LM2 i`). -/
def PLM2 (cj w i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns n, PBase rt r cj w ns [] g d ∧ Links ns (g 69) (g 70).toNat ∧ entries ns = (g 71).toNat ∧
    (∀ m ∈ ns, m.a ≠ n.a → m.At d.dmem) ∧ n ∈ ns ∧ n.a = g 80 ∧ i < n.vals.length ∧
    n.AtIns d.dmem i true true ∧ (g 85).toNat = n.vals.length ∧
    (g 84).toNat = 8 * (n.vals.length - i)

/-- **A full leaf's split for a key at `i`** (`SA i`): `malloc(368)` returned `81`; the function
holds its block when not `0`. -/
def PSA (cj w i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns n, PBase rt r cj w ns (if g 81 = 0 then [] else [(g 81, 368)]) g d ∧
    Links ns (g 69) (g 70).toNat ∧ entries ns = (g 71).toNat ∧ (∀ m ∈ ns, m.At d.dmem) ∧ n ∈ ns ∧
    n.a = g 80 ∧ n.h = 0 ∧ n.vals.length = 11 ∧ i ≤ 11

/-- The middle entry's `Vec` (`91` capacity, `92` buffer, `93` length): within its capacity, below
`2^63`, at most `w - 1 - loW cj` long, of capacity at most `2^15` (`VecsOk`'s). -/
def MidOk (cj w : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 93).toNat ≤ (g 91).toNat ∧ (g 91).toNat < 2 ^ 63 ∧ (g 93).toNat ≤ w - 1 - loW cj ∧
    (g 91).toNat ≤ 2 ^ 15

/-- **At the climb** (`Cl`): the nodes `ns`, the right half `nR` (`95`) detached; the left node
`nL` (`88`) at height `90`, below the root's, its parent `89`; the key's entry (`80`, `79`); the
middle entry out of the nodes, its `Vec`'s block the function's; the length `71` the nodes'
entries. -/
def PC (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns nL nR nT v, PBase rt r cj w ns (vecBlock 2 (g 91).toNat (g 92).toNat) g d ∧
    LinksX ns (g 69) (g 70).toNat (g 95) ∧ entries ns = (g 71).toNat ∧
    (∀ m ∈ ns, m.At d.dmem) ∧
    nT ∈ ns ∧ nT.a = g 80 ∧ nT.vals[(g 79).toNat]? = some v ∧ nT.h = 0 ∧
    nL ∈ ns ∧ nL.a = g 88 ∧ nL.h = (g 90).toNat ∧ nL.p = g 89 ∧ g 89 ≠ 0 ∧
    (g 90).toNat < (g 70).toNat ∧
    nR ∈ ns ∧ nR.a = g 95 ∧ nR.h = (g 90).toNat ∧ nR.p = 0 ∧ g 95 ≠ g 69 ∧ MidOk cj w g

/-- **At a new root** (`NR`): `PC`'s, the left node the root (`69`), the split at its height. -/
def PNR (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns nL nR nT v, PBase rt r cj w ns (vecBlock 2 (g 91).toNat (g 92).toNat) g d ∧
    LinksX ns (g 69) (g 70).toNat (g 95) ∧ entries ns = (g 71).toNat ∧
    (∀ m ∈ ns, m.At d.dmem) ∧
    nT ∈ ns ∧ nT.a = g 80 ∧ nT.vals[(g 79).toNat]? = some v ∧ nT.h = 0 ∧
    nL ∈ ns ∧ nL.a = g 69 ∧ nL.h = (g 90).toNat ∧ g 90 = g 70 ∧
    nR ∈ ns ∧ nR.a = g 95 ∧ nR.h = (g 90).toNat ∧ nR.p = 0 ∧ g 95 ≠ g 69 ∧ MidOk cj w g

end

/-! ## The steps -/

section
variable [Host] (rt : Runtime) (S : Nat)

/-- The placement's end: a stop entry or the key's entry. -/
abbrev PlaceEnd (r : Run) (cj w : Nat) (st : MachineState) : Prop :=
  AtAllocFailure st ∨ r.In S PG (PPG rt r cj w) st

/-- **`K` to the descent** at the root. -/
def KStep : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w, r.Reach S K (fun g d ↦ PK rt r cj w g d ∧ g 69 ≠ 0) fun st ↦
    AtAllocFailure st ∨ ∃ L, r.In S (DC L) (PD rt r cj w L) st

/-- **A level of the descent**: from a node at height `h`, the key found (`PG`), a child below,
a non-full leaf's insert at `i` (`PG`, or `LM1 i` after the keys' `memmove`), a full leaf's split
(`SA i`). -/
def DStep : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w L h,
    r.Reach S (DC L) (fun g d ↦ PD rt r cj w L g d ∧ (g 83).toNat = h) fun st ↦
      PlaceEnd rt S r cj w st ∨
      (∃ L', r.In S (DC L') (fun g d ↦ PD rt r cj w L' g d ∧ (g 83).toNat < h) st) ∨
      (∃ i, r.In S (LM1 i) (PLM1 rt r cj w i) st) ∨ ∃ i, r.In S (SA i) (PSA rt r cj w i) st

/-- **A leaf's insert at `i` after its keys' `memmove`**: the values', then the entry. -/
def LeafMove : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w i, r.Reach S (LM1 i) (PLM1 rt r cj w i) (PlaceEnd rt S r cj w)

/-- **A full leaf's split** for a key at `i`: to the climb, or to a new root. -/
def SplitLeaf : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w i, r.Reach S (SA i) (PSA rt r cj w i) fun st ↦ AtAllocFailure st ∨
    r.In S Cl (PC rt r cj w) st ∨ r.In S NR (PNR rt r cj w) st

/-- **A level of the climb**, from a split at height `h` (the root's `H`): the middle entry into a
non-full parent (`PG`), or the parent split (`Cl` at `h + 1`), or a new root. -/
def ClimbStep : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w h H,
    r.Reach S Cl (fun g d ↦ PC rt r cj w g d ∧ (g 90).toNat = h ∧ (g 70).toNat = H) fun st ↦
      PlaceEnd rt S r cj w st ∨ r.In S NR (PNR rt r cj w) st ∨
      r.In S Cl (fun g d ↦ PC rt r cj w g d ∧ (g 90).toNat = h + 1 ∧ (g 70).toNat = H) st

/-- **A new root**: the old root and the right half its children, the middle entry its own. -/
def NewRoot : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w, r.Reach S NR (PNR rt r cj w) (PlaceEnd rt S r cj w)

end

/-! ## The composition -/

section
variable [Host] {rt : Runtime} {S : Nat}

/-- At a cut with other facts that hold there. -/
theorem at_facts {r : Run} {c : Cut2} {P Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (h : r.At S c P g st) (hq : Q g st.data) :
    r.At S c Q g st :=
  { h with p := hq }

/-- **The climb** to its end, by induction on the levels left. -/
theorem climb_end (hc : ClimbStep rt S) (hn : NewRoot rt S) {r : Run} (hr : r.Ok rt S)
    {cj w : Nat} : ∀ m h H, H - h = m → r.Reach S Cl (fun g d ↦ PC rt r cj w g d ∧
      (g 90).toNat = h ∧ (g 70).toNat = H) (PlaceEnd rt S r cj w) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h H hm g st hA
    refine Eventually.bind (hc r hr cj w h H g st hA) fun st1 h1 => ?_
    rcases h1 with h1 | ⟨g1, hA1⟩ | ⟨g1, hA1⟩
    · exact .done _ h1
    · exact hn r hr cj w g1 st1 hA1
    · obtain ⟨hp, h90, h70⟩ := hA1.p
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, hlt, -⟩ := hp
      exact ih (H - (h + 1)) (by omega) (h + 1) H rfl g1 st1 hA1

/-- **The descent** to its end, by induction on the height left. -/
theorem descend_end (hd : DStep rt S) (hl : LeafMove rt S) (hs : SplitLeaf rt S)
    (hc : ClimbStep rt S) (hn : NewRoot rt S) {r : Run} (hr : r.Ok rt S) {cj w : Nat} :
    ∀ h L, r.Reach S (DC L) (fun g d ↦ PD rt r cj w L g d ∧ (g 83).toNat = h)
      (PlaceEnd rt S r cj w) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro L g st hA
    refine Eventually.bind (hd r hr cj w L h g st hA) fun st1 h1 => ?_
    rcases h1 with h1 | ⟨L', g1, hA1⟩ | ⟨i, g1, hA1⟩ | ⟨i, g1, hA1⟩
    · exact .done _ h1
    · exact ih (g1 83).toNat hA1.p.2 L' g1 st1 (at_facts hA1 ⟨hA1.p.1, rfl⟩)
    · exact hl r hr cj w i g1 st1 hA1
    · refine Eventually.bind (hs r hr cj w i g1 st1 hA1) fun st2 h2 => ?_
      rcases h2 with h2 | ⟨g2, hA2⟩ | ⟨g2, hA2⟩
      · exact .done _ (.inl h2)
      · exact climb_end hc hn hr _ (g2 90).toNat (g2 70).toNat rfl g2 st2 (at_facts hA2 ⟨hA2.p, rfl, rfl⟩)
      · exact hn r hr cj w g2 st2 hA2

/-- **The descent's placement** from its steps. -/
theorem place_descend_of (hk : KStep rt S) (hd : DStep rt S) (hl : LeafMove rt S)
    (hs : SplitLeaf rt S) (hc : ClimbStep rt S) (hn : NewRoot rt S) : PlaceDescend rt S := by
  intro r hr cj w g st hA
  refine Eventually.bind (hk r hr cj w g st hA) fun st1 h1 => ?_
  rcases h1 with h1 | ⟨L, g1, hA1⟩
  · exact .done _ (.inl h1)
  · exact descend_end hd hl hs hc hn hr (g1 83).toNat L g1 st1 (at_facts hA1 ⟨hA1.p, rfl⟩)

end

end

#guard_axioms place_descend_of

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
