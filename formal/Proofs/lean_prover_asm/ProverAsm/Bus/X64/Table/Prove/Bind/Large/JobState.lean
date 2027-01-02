module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Ready
public import ProverAsm.Bus.X64.Table.Jobs.Words
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Heavy

/-!
# The fold of a large table: the job's words in the frame

- `jobWs`, `laneWs`, `endWs`: the words that the code writes for the job before the pool has it: the four parts of the state, the closures' captures, the challenge in eight lanes.
- `JobAt`: the loop's state at the table with these words. `JobSet`: with the count of the tasks, where the slots are allocated (4109).
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The blocks of eight rows in a quarter of the state. -/
abbrev blocksOf (c : TCall) (r : Nat) : Nat := 2 ^ varAt c.a r / 16

/-- The width of the table's state. -/
abbrev widthOf (c : TCall) (r i : Nat) (d : Driver) : Nat := (tabOf c.a r i d).form.width

/-- Vectors in a quarter. -/
abbrev quarterOf (c : TCall) (r i : Nat) (d : Driver) : Nat := blocksOf c r * widthOf c r i d

/-- The offsets of `jobWs`. -/
def jobOs : List Nat := [160, 1152, 1160, 1168, 1176, 1184, 1192, 1200, 1208, 1216, 1224, 1232, 1240, 1488, 1496, 1504, 1512, 1520, 1528, 1792, 1808]

/-- **The job's words**: `v` is the state's address, `b` the blocks of a quarter, `w` the width. -/
def jobWs (c : TCall) (P : Ptrs) (v : BitVec 64) (b w l : Nat) : List (Nat × BitVec 64) :=
  [(160, BitVec.ofNat 64 (2 * (b * w))), (1152, v), (1160, BitVec.ofNat 64 (32 * w)), (1168, BitVec.ofNat 64 (b * w)), (1176, off v (192 * (1 * (b * w)))), (1184, BitVec.ofNat 64 (32 * w)),
    (1192, BitVec.ofNat 64 (b * w)), (1200, off v (192 * (2 * (b * w)))), (1208, BitVec.ofNat 64 (32 * w)), (1216, BitVec.ofNat 64 (b * w)), (1224, off v (192 * (3 * (b * w)))), (1232, BitVec.ofNat 64 (32 * w)),
    (1240, BitVec.ofNat 64 (b * w)), (1488, gf c.m0 1808), (1496, gf c.m0 1792), (1504, gf c.m0 704), (1512, P.eqr.1), (1520, BitVec.ofNat 64 l), (1528, gf c.m0 1016), (1792, BitVec.ofNat 64 b),
    (1808, BitVec.ofNat 64 w)]

/-- The offsets of `laneWs`. -/
def laneOs : List Nat := (List.range 24).map fun j ↦ 704 + 8 * j

/-- The challenge in eight lanes. -/
def laneWs (rk : E) : List (Nat × BitVec 64) := (List.range 24).map fun j ↦ (704 + 8 * j, limb (F192.ofE rk) (j / 4 % 3))

/-- The offsets of `endWs`. -/
def endOs : List Nat := [1080, 1472, 1480]

/-- The words that the code writes after the divisions. -/
def endWs (c : TCall) : List (Nat × BitVec 64) := [(1080, gf c.m0 1472), (1472, gf c.m0 1488), (1480, gf c.m0 1152)]

/-- The words `ws` are in the frame. -/
def WordsIn (c : TCall) (ws : List (Nat × BitVec 64)) (m : MachineData) : Prop := AllOf (fun p ↦ FW c m p.1 p.2.toNat) ws

/-- **The loop's state at the table, with the job's words.** `v` is the buffer of the state `X`. -/
structure JobAt [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  held : Held c r i (rowsAt c.a r) (weighted c r i d rk) σ' lines P d rk sp bytes pv m
  many : 4 ≤ varAt c.a r
  active : varAt c.a r < (tabOf c.a r i d).tau
  state : (tabOf c.a r i d).state = some X
  buf : (bufOf P i).state = some v
  job : WordsIn c (jobWs c P v.1 (blocksOf c r) (widthOf c r i d) (2 ^ varAt c.a r / 2)) m
  lanes : WordsIn c (laneWs rk) m
  byte : m.dmem.get? (gf c.m0 1016) = some (if oneOf c r then 1 else 0)

/-- The tasks. -/
abbrev tasksN (c : TCall) (r : Nat) : Nat := taskCount (blocksOf c r) foldBlocks

/-- **Before the slots are allocated** (4109). -/
structure JobSet [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  at_ : JobAt c r i X v σ' lines P d rk sp bytes pv m
  ends : WordsIn c (endWs c) m
  regs : Regs i P m
  r13 : reg m .r13 = BitVec.ofNat 64 (tasksN c r)

end

public section

theorem allOf_mk {α : Type} {Q : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, Q a) → AllOf Q l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (.head _), allOf_mk fun a ha ↦ h a (.tail _ ha)⟩

section
variable [Host] {c : TCall} {r i : Nat} {X : State} {v : BitVec 64 × Nat} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

omit [Host] in
theorem WordsIn.stay {ws : List (Nat × BitVec 64)} {os : List Nat} {W : List (BitVec 64 × Nat)} (h : WordsIn c ws m) (s : StayW c W L bs m m') (hc : clearAll L os = true) (ho : ws.map (·.1) = os) : WordsIn c ws m' :=
  allOf_mk fun _ hp ↦ s.word hc (ho ▸ List.mem_map_of_mem hp) (mem_of_allOf h hp)

/-- **The sizes**: a quarter has `b w` vectors, and the state four of them. -/
theorem JobAt.sizes (he : Entry c) (H : HomeC c) (h : JobAt c r i X v σ' lines P d rk sp bytes pv m) :
    2 ^ varAt c.a r = 16 * blocksOf c r ∧ 0 < blocksOf c r ∧ 0 < widthOf c r i d ∧ stateVecs (widthOf c r i d) (rowsAt c.a r) = 4 * quarterOf c r i d ∧ 4 * quarterOf c r i d ≤ v.2 ∧ v.1.toNat + 192 * v.2 ≤ 2 ^ 64 := by
  have hm4 := h.many
  have e16 : 2 ^ varAt c.a r = 16 * blocksOf c r := by
    obtain ⟨t, ht⟩ : 2 ^ 4 ∣ 2 ^ varAt c.a r := Nat.pow_dvd_pow 2 hm4
    show _ = 16 * (2 ^ varAt c.a r / 16)
    rw [ht]
    omega
  have hb0 : 0 < blocksOf c r := by have := Nat.pow_pos (n := varAt c.a r) (a := 2) (by decide); omega
  have hV : stateVecs (widthOf c r i d) (rowsAt c.a r) = 4 * quarterOf c r i d := by
    unfold stateVecs rowsAt
    rw [Nat.pow_succ, e16, show max 1 (16 * blocksOf c r * 2 / 8) = 4 * blocksOf c r by omega, Nat.mul_assoc]
  obtain ⟨⟨a1, -, a3, -⟩, -⟩ := h.held.vecs he H h.buf (X := X) h.state
  change stateVecs (widthOf c r i d) _ ≤ _ at a1
  rw [hV] at a1
  exact ⟨e16, hb0, by show 0 < 1 + 2 * _; omega, hV, a1, a3⟩

/-- **The state across a step** that writes none of the job's words. -/
theorem JobAt.stay (he : Entry c) (H : HomeC c) (h : JobAt c r i X v σ' lines P d rk sp bytes pv m) (s : Stay c L (P.blocks c.a.n ++ pv.block 1) m m')
    (k1 : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ pv.block 1) m') (hc : (heldClear L && clearAll L jobOs && clearAll L laneOs && clear L 1016 1) = true := by decide) :
    JobAt c r i X v σ'' lines' P d rk sp bytes pv m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have hT := h.held.table he
  refine ⟨h.held.touch he H (.of_stay s fun _ h ↦ h) k1 (h.held.keptC H) (hT.1.keep (Same.of_range fun q hq ↦ ?_) fun b hb ↦ s.blocks.same (bufs_mem (hT.2.symm ▸ h.held.lt) hb) le_rfl) c1,
    h.many, h.active, h.state, h.buf, h.job.stay s c2 rfl, h.lanes.stay s c3 (by simp only [laneWs, laneOs, List.map_map]; rfl), ?_⟩
  · obtain ⟨b, hb, hx⟩ := ((h.held.rec_seen H).2 q hq).2
    exact s.blocks b hb q hx
  · have h1 := s.frame.byte (o := 1016) (n := 1) (i := 0) c4 (by decide) Nat.one_pos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
    exact h1.trans h.byte

end

end

#guard_axioms JobAt.stay
#guard_axioms JobAt.sizes

end ProverAsm.Bus.X64.Table.Prove.Bind
