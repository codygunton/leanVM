import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Ready
import ProverX64V3Clmul.Runtime.Witness.Joint.WriterCut
import ProverAsm.Layout.X64.Build.S4.Run
import ProverAsm.Heavy

/-!
# The memory of the states at the build's cuts past 118, for a run with a row in each table

The states at the cuts 339, 1038, 1552 and at the six calls of the tables' fills have one heap: after the start of `Start.lean` the library hands out the blocks that the build has there (`blks`), and the
bytes of them, of the frame and of `IN_TASK` are given by functions. A cut's state differs from another's in the frame's words, in `IN_TASK` and in what the buffers and the windows hold (`Cont`).

- `gC`: the ghosts of the cuts. `dC`: the data memory. `chgC`: a byte that differs from the start's is the runtime's at the start, the frame's or `IN_TASK`.
- `alongC`, `pastC`: **the runtime and the pool of two threads, from the start**.
- `bufC`: **the model's buffers and windows are in memory**, for all contents of the right lengths.

**What it does not show**: that a run from the start comes to these states. One more block than the build's own is live, before the build's.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off σ0
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out w)
open ProverAsm.Witness.LayoutBuild (length_ws usz_ws wordAt_ws inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.ColdFill
open ProverAsm.Witness.WriterStart (task_at)
open ProverAsm.Witness.WarmState (Seed)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts)
open ProverX64V3Clmul.Pool.GPowers (gWord)
open ProverAsm.Model.Witness.Columns
open XmssAsm.Witness (HoldsAt)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S4

set_option maxRecDepth 100000

/-! ## The blocks that the build has -/

/-- The bump value before the build's blocks. -/
def hC : Nat := 0x10400100

/-- The bytes of the block before them. -/
def fil : Nat := hC - 16 - hE

/-- The words of table `t`'s padding row. -/
def rowN (t : Nat) : Nat := [15, 15, 8, 15, 14, 137].getD t 0

/-- The blocks' sizes in the order of their allocation: `g_powers`' `24` words, the arrays of the output and the input words' `Vec`s, the windows, the stack, the 36 output and 27 input words' buffers, a
padding row. -/
def sizesC (t : Nat) : List Nat := [192, 864, 648, 3360, 409600] ++ List.replicate 63 4096 ++ [8 * rowN t]

/-- The address of block `i`. -/
def adr : Nat → Nat
  | 0 => hC + 16
  | 1 => hC + 224
  | 2 => hC + 1104
  | 3 => hC + 1776
  | 4 => hC + 5152
  | i + 5 => hC + 414768 + 4112 * i

/-- The blocks. -/
def blks (t : Nat) : List (BitVec 64 × Nat) :=
  [(BitVec.ofNat 64 (adr 0), 192), (BitVec.ofNat 64 (adr 1), 864), (BitVec.ofNat 64 (adr 2), 648), (BitVec.ofNat 64 (adr 3), 3360), (BitVec.ofNat 64 (adr 4), 409600)] ++
    (List.range 36).map (fun i ↦ (BitVec.ofNat 64 (adr (5 + i)), 4096)) ++ (List.range 27).map (fun i ↦ (BitVec.ofNat 64 (adr (41 + i)), 4096)) ++ [(BitVec.ofNat 64 (adr 68), 8 * rowN t)]

theorem blks_granted : ∀ t < 6, blocksAt hC (sizesC t) = blks t ∧ nexts hC (sizesC t) ≤ 0x10500000 := by decide +kernel

theorem blks_at : ∀ t < 6, ∀ x ∈ blks t, 0x10400110 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ 0x10500000 ∧ 0 < x.2 := by decide +kernel

theorem blks_apart : ∀ t < 6, (blks t).Pairwise fun x y ↦ x.1.toNat + x.2 ≤ y.1.toNat := by decide +kernel

theorem fil_next : bumpNext hE fil = hC ∧ 0 < fil := by
  have := hE_le
  unfold bumpNext fil hC
  omega

theorem granted_cons (h n : Nat) (l : List Nat) : blocksAt h (n :: l) = (BitVec.ofNat 64 (h + 16), n) :: blocksAt (bumpNext h n) l ∧ nexts h (n :: l) = nexts (bumpNext h n) l := ⟨rfl, rfl⟩

/-- The model's buffers' addresses. -/
def baC : BufAddrs := ⟨BitVec.ofNat 64 (adr 4), fun i ↦ BitVec.ofNat 64 (adr (5 + i)), fun i ↦ BitVec.ofNat 64 (adr (41 + i))⟩

/-! ## The contents -/

/-- What a cut's state holds: the table whose padding row is there, the buffers' slots, the windows, `IN_TASK`, the slots that the columns take. -/
structure Cont where
  t : Nat
  B : Bufs
  W : Array Win
  tk : Nat
  placed : Nat

/-- A slot's word, `0` where none is written. -/
def slotN (B : Bufs) (b : ProverAsm.Model.Witness.Columns.Buf) (j : Nat) : Nat := ((B.get b j).map (·.lane.toNat)).getD 0

/-- A window's two words. -/
def winWs (W : Win) : List Nat := [(baC.at W.buf + BitVec.ofNat 64 (8 * W.off)).toNat, W.len]

/-- The words of `n` full `Vec`s of `512` words, the first buffer block `j`. -/
def vecsN (j n : Nat) : List Nat := (List.range n).flatMap fun i ↦ [512, adr (j + i), 512]

/-- What the blocks hold. -/
def contents (X : Cont) : List Ent :=
  [(BitVec.ofNat 64 (adr 0), 192, ((List.range 24).map fun i ↦ (gWord i).toNat).flatMap w), (BitVec.ofNat 64 (adr 1), 864, (vecsN 5 36).flatMap w),
      (BitVec.ofNat 64 (adr 2), 648, (vecsN 41 27).flatMap w), (BitVec.ofNat 64 (adr 3), 3360, (X.W.toList.flatMap winWs).flatMap w),
      (BitVec.ofNat 64 (adr 4), 409600, ((List.range 51200).map (slotN X.B .stack)).flatMap w)] ++
    (List.range 36).map (fun i ↦ (BitVec.ofNat 64 (adr (5 + i)), 4096, ((List.range 512).map (slotN X.B (.word i))).flatMap w)) ++
    (List.range 27).map (fun i ↦ (BitVec.ofNat 64 (adr (41 + i)), 4096, ((List.range 512).map (slotN X.B (.input i))).flatMap w)) ++
    [(BitVec.ofNat 64 (adr 68), 8 * rowN X.t, ((kindOf X.t).padding.toList.map (·.lane.toNat)).flatMap w)]

theorem contents_lay (X : Cont) : (contents X).map (fun e ↦ (e.1, e.2.1)) = blks X.t := by
  simp only [contents, blks, List.map_append, List.map_cons, List.map_map, List.map_nil]
  rfl

theorem padding_size : ∀ t < 6, (kindOf t).padding.size = rowN t := by
  intro t ht
  interval_cases t <;> rfl

theorem winWs_len (W : Array Win) : (W.toList.flatMap winWs).length = 2 * W.size := by
  rw [List.length_flatMap, show (fun W ↦ (winWs W).length) = fun _ ↦ 2 from rfl, List.map_const', List.sum_replicate, Array.length_toList]
  exact Nat.mul_comm _ _

theorem contents_len {X : Cont} (ht : X.t < 6) (hW : X.W.size = 210) : ∀ e ∈ contents X, e.2.2.length = e.2.1 := by
  intro e he
  simp only [contents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at he
  rcases he with (((rfl | rfl | rfl | rfl | rfl) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | rfl
  · simp only [length_ws, List.length_map, List.length_range]
  · simp only [length_ws]; rfl
  · simp only [length_ws]; rfl
  · simp only [length_ws, winWs_len, hW]
  · simp only [length_ws, List.length_map, List.length_range]
  · simp only [length_ws, List.length_map, List.length_range]
  · simp only [length_ws, List.length_map, List.length_range]
  · simp only [length_ws, List.length_map, Array.length_toList, padding_size _ ht]

/-! ## The ghosts and the frame -/

/-- `IN_TASK`'s byte. -/
abbrev itC [Host] : BitVec 64 := tbP + addrOf inTaskDtpoffLabel

section
variable [Host] [End] (s : Seed) (d : DataMem) (k : Nat) (X : Cont)

/-- The ghosts of the cuts. -/
noncomputable def gC (j : Nat) : BitVec 64 :=
  if j = 21 ∨ 24 ≤ j ∧ j < 56 then (sv ProverAsm.Layout.X64.Build.σ0 j).eval (c0.envAt k (startG itC (mS s d)) (mS s d))
  else if 101 ≤ j ∧ j < 137 then baC.words (j - 101)
  else if 137 ≤ j ∧ j < 164 then baC.inputs (j - 137)
  else match j with
  | 22 => BitVec.ofNat 64 (adr 0)
  | 23 => tbP
  | 84 => BitVec.ofNat 64 (wordOf (dE s d) (addrOf topologyLabel) 8)
  | 85 => BitVec.ofNat 64 (wordOf (dE s d) (addrOf topologyLabel + 8#64) 8)
  | 87 => addrOf ".LCPI325_0"
  | 91 => pubW (mS s d)
  | 93 => 9
  | 94 => 51200
  | 95 => baC.q
  | 96 => 512
  | 98 => BitVec.ofNat 64 (adr 1)
  | 99 => BitVec.ofNat 64 (adr 2)
  | 100 => NativeRustcX64.UnOp.apply .ctz .W64 ((sv ProverAsm.Layout.X64.Build.σ0 24).eval (c0.envAt k (startG itC (mS s d)) (mS s d)))
  | 165 => addrOf ".LCPI325_1"
  | 173 => BitVec.ofNat 64 (adr 3)
  | 182 => baC.q + BitVec.ofNat 64 (8 * X.placed)
  | 183 => BitVec.ofNat 64 (51200 - X.placed)
  | 204 => baC.q
  | 205 => 1
  | 212 => 512
  | 213 => 1
  | 214 => 9
  | 221 => progB (mS s d)
  | 222 => BitVec.ofNat 64 (rowN X.t)
  | 223 => BitVec.ofNat 64 (rowN X.t)
  | 224 => BitVec.ofNat 64 (adr 68)
  | 225 => BitVec.ofNat 64 (rowN X.t)
  | 264 => 1
  | 265 => pagesA
  | 266 => 1
  | 267 => 0
  | 268 => 4
  | 271 => 24
  | _ => startG itC (mS s d) j

variable (A : Cut2)

omit [Host] [End] in
/-- The places of the cut's words in the frame. -/
def frameLay : List (BitVec 64 × Nat) := (A.words.filter fun x ↦ x.r == 0).map fun x ↦ (BitVec.ofNat 64 (0xFFFF8 + x.off), 8)

/-- The frame's words at the cut. -/
noncomputable def frameE : List Ent := (A.words.filter fun x ↦ x.r == 0).map fun x ↦ (BitVec.ofNat 64 (0xFFFF8 + x.off), 8, [(x.v.eval (A.envAt k (gC s d k X) (mS s d))).toNat].flatMap w)

/-- What is stored over the heap. -/
noncomputable def entsC : List Ent := contents X ++ (frameE s d k X A ++ [(itC, 1, [UInt8.ofNat X.tk])])

/-- **The data memory at the cut** over the heap's `d2`. Irreducible, so that no check evaluates its bytes. -/
@[irreducible] noncomputable def dC (d2 : DataMem) : DataMem := storeAll d2 (entsC s d k X A)

end

/-- **What the cuts have in common**: their regions, their words, each of them one of the frame, of the start, of the statics, `IN_TASK`'s, or of the arrays of `Vec`s. -/
structure CutOk (A : Cut2) (tk : Nat) : Prop where
  rs : A.rs = rsE.take A.rs.length ∧ 20 ≤ A.rs.length
  labels : A.labels = labs1
  bounds : A.bounds = boundsD
  vregs : A.vregs = []
  aliases : ∀ q ∈ A.aliases, q ∈ aliasD ∨ q ∈ alC ∧ 23 ≤ A.rs.length
  ro : ∀ r < A.rs.length, r ∉ A.ro → r = 0 ∨ r = 4 ∨ 20 ≤ r ∧ r ≠ 22
  regs : ∀ p ∈ A.regs, ProverAsm.Witness.WriterCut.still p.2 = true ∧ A.regs.lookup p.1 = some p.2
  lay : LayOk (frameLay A)
  layAt : ∀ r ∈ frameLay A, 0xFFFF8 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x100B48
  words : ∀ x ∈ A.words, ProverAsm.Witness.WriterCut.still x.v = true ∧ (x.r = 0 ∧ x.n = 8 ∨ (x ∈ c0.words ∧ x.r < 19 ∧ x.r ≠ 0) ∨ x ∈ ProverAsm.Witness.WriterCut.staticW.take 6 ∨
    (x = ⟨4, 0, 1, .lit tk⟩ ∨ 23 ≤ A.rs.length ∧ (x ∈ ProverAsm.Witness.WriterCut.vecsW 20 101 36 ∨ x ∈ ProverAsm.Witness.WriterCut.vecsW 21 137 27)))

/-- The contents have the right lengths. -/
structure Cont.Ok (X : Cont) : Prop where
  t : X.t < 6
  W : X.W.size = 210
  lens : ∀ c (h : c < X.W.size), X.W[c].len < 2 ^ 64
  B : Back.SameLen (bufs0 51200 512) X.B
  tk : X.tk < 2
  placed : X.placed ≤ 51200

/-! ## The heap with the blocks -/

section
variable [Host] [End] {G C : Label → Nat} {S B : Nat} {q : BitVec 64} {σ σ2 : RtState} {d d2 : DataMem} {s : Seed} {k : Nat} {X : Cont} {A : Cut2}

/-- **The runtime's state after the build's blocks**, over the start's. -/
abbrev Grown2 (s : Seed) (d : DataMem) (σ σ2 : RtState) (d2 : DataMem) (t : Nat) : Prop := Granted σ σ2 (dE s d) d2 (nexts hE (fil :: sizesC t)) (blocksAt hE (fil :: sizesC t))

omit [Host] [End] in
theorem blocks2 {t : Nat} (ht : t < 6) : blocksAt hE (fil :: sizesC t) = (BitVec.ofNat 64 (hE + 16), fil) :: blks t ∧ nexts hE (fil :: sizesC t) ≤ 0x10500000 := by
  have h := blks_granted t ht
  rw [(granted_cons hE fil _).1, (granted_cons hE fil _).2, fil_next.1, h.1]
  exact ⟨rfl, h.2⟩

theorem grown2 (H : Grown G C σ d) (hF : HostFacts G C) (s : Seed) {t : Nat} (ht : t < 6) : ∃ σ2 d2, Grown2 s d σ σ2 d2 t := by
  obtain ⟨-, -, h2, -, h3, -⟩ := rtE (s := s) (B := 0) (S := 8) H hF (by decide)
  have h1 : HeapInv σ (dE s d) hE := nexts_eq ▸ H.inv.frame fun p hp ↦ ownE_same H hp
  refine granted _ σ (dE s d) hE h1 h2 h3 (fun n hn ↦ ?_) (Nat.le_trans (blocks2 ht).2 (by decide))
  rcases List.mem_cons.1 hn with rfl | hn
  · exact fil_next.2
  · exact (by decide : ∀ t < 6, ∀ n ∈ sizesC t, 0 < n) t ht n hn

section
variable (hX : X.Ok) (hA : CutOk A X.tk) (H : Grown G C σ d) (H2 : Grown2 s d σ σ2 d2 X.t) (hF : HostFacts G C)

omit [End] in
include hX H2 in
/-- A block of the build is live at the cut, of bytes that were the runtime's. -/
theorem blk2 {x : BitVec 64 × Nat} (hx : x ∈ blks X.t) : x ∈ σ2.live ∧ ∀ q, InRange x.1 x.2 q → σ.own q := by
  have hb : x ∈ blocksAt hE (fil :: sizesC X.t) := (blocks2 hX.t).1 ▸ List.mem_cons_of_mem _ hx
  refine ⟨(H2.live x).2 (.inl hb), fun q hq ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact H2.from' x hb i hi

omit [End] in
include hF in
theorem it_at (h : InRange itC 1 q) : 0x30000000 ≤ q.toNat := task_at hF h

omit [End] in
theorem it_eq (h : InRange itC 1 q) : q = itC := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
  obtain rfl : i = 0 := by omega
  exact BitVec.add_zero _

omit [End] in
theorem lay_eq : (entsC s d k X A).map (fun e ↦ (e.1, e.2.1)) = blks X.t ++ (frameLay A ++ [(itC, 1)]) := by
  rw [entsC, List.map_append, contents_lay, List.map_append]
  congr 2
  rw [frameE, frameLay, List.map_map]
  rfl

omit [End] in
include hX in
theorem entsC_len : ∀ e ∈ entsC s d k X A, e.2.2.length = e.2.1 := fun e he ↦ by
  rcases List.mem_append.1 he with he | he
  · exact contents_len hX.t hX.W e he
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
      simp only [length_ws]; rfl
    · obtain rfl := List.mem_singleton.1 he
      rfl

omit [End] in
include hX hA hF in
theorem layOkC : LayOk (blks X.t ++ (frameLay A ++ [(itC, 1)])) := by
  have hi : 0x30000000 ≤ (itC).toNat := task_at hF (ProverAsm.Runtime.inRange_self (by decide))
  have hl := (itC).isLt
  refine ⟨fun r hr ↦ ?_, List.pairwise_append.2 ⟨(blks_apart X.t hX.t).imp .inl, List.pairwise_append.2 ⟨hA.lay.2, List.pairwise_singleton .., fun r hr r' hr' ↦ ?_⟩, fun r hr r' hr' ↦ ?_⟩⟩
  · rcases List.mem_append.1 hr with hr | hr
    · have := blks_at X.t hX.t r hr
      omega
    · rcases List.mem_append.1 hr with hr | hr
      · exact hA.lay.1 r hr
      · obtain rfl := List.mem_singleton.1 hr
        dsimp only
        omega
  · obtain rfl := List.mem_singleton.1 hr'
    have := hA.layAt r hr
    dsimp only
    omega
  · have h1 := blks_at X.t hX.t r hr
    rcases List.mem_append.1 hr' with hr' | hr'
    · have := hA.layAt r' hr'
      omega
    · obtain rfl := List.mem_singleton.1 hr'
      dsimp only
      omega

omit [End] in
include hX hA hF in
theorem holdCut {e : Ent} (he : e ∈ entsC s d k X A) : HoldsAt (dC s d k X A d2) e.1 e.2.2 := by
  unfold dC
  exact holdsAt_storeAll _ _ (entsC_len hX) (lay_eq ▸ layOkC hX hA hF) e he

omit [End] in
include hX in
/-- Outside the stored bytes the memory is the heap's. -/
theorem outCut (h : ∀ r ∈ blks X.t ++ (frameLay A ++ [(itC, 1)]), ¬ InRange r.1 r.2 q) : (dC s d k X A d2).get? q = d2.get? q := by
  unfold dC
  refine get?_storeAll_out q _ _ fun e he i hi hq ↦ ?_
  rw [entsC_len hX e he] at hi
  exact h (e.1, e.2.1) (lay_eq (s := s) (d := d) (k := k) ▸ List.mem_map.2 ⟨e, he, rfl⟩) (hq ▸ ProverAsm.Runtime.inRange_add hi)

include hX hA hF in
omit [End] in
theorem someCut {r : BitVec 64 × Nat} (hr : r ∈ blks X.t ++ (frameLay A ++ [(itC, 1)])) (hq : InRange r.1 r.2 q) : ((dC s d k X A d2).get? q).isSome := by
  rw [← lay_eq (s := s) (d := d) (k := k)] at hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  rw [holdCut hX hA hF he i (by rw [entsC_len hX e he]; exact hi)]
  rfl

omit [End] in
include hX hA H2 in
/-- **A byte that the cut changed** is the runtime's at the start, one of the frame's words' or `IN_TASK`. -/
theorem chgC (h : (dC s d k X A d2).get? q ≠ (dE s d).get? q) : σ.own q ∨ (∃ r ∈ frameLay A, InRange r.1 r.2 q) ∧ 0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48 ∨ InRange itC 1 q := by
  by_cases ho : σ.own q
  · exact .inl ho
  by_cases hr : ∃ r ∈ blks X.t ++ (frameLay A ++ [(itC, 1)]), InRange r.1 r.2 q
  · obtain ⟨r, hr, hq⟩ := hr
    rcases List.mem_append.1 hr with hr | hr
    · exact .inl ((blk2 hX H2 hr).2 q hq)
    · rcases List.mem_append.1 hr with hr | hr
      · have h1 := hA.layAt r hr
        have := inRange_bound rfl hq (by omega)
        exact .inr (.inl ⟨⟨r, hr, hq⟩, by omega⟩)
      · obtain rfl := List.mem_singleton.1 hr
        exact .inr (.inr hq)
  · exact absurd ((outCut hX fun r hr' hq ↦ hr ⟨r, hr', hq⟩).trans (H2.same q ho)) h

omit [End] in
include hX hA hF H2 in
theorem keptC : Kept (dE s d) (dC s d k X A d2) := fun q hq ↦ by
  by_cases hr : ∃ r ∈ blks X.t ++ (frameLay A ++ [(itC, 1)]), InRange r.1 r.2 q
  · obtain ⟨r, hr, hq⟩ := hr
    exact someCut hX hA hF hr hq
  · rw [outCut hX fun r hr' hx ↦ hr ⟨r, hr', hx⟩]
    exact H2.kept q hq

omit [End] in
include hX hA hF in
theorem kept2 : Kept d2 (dC s d k X A d2) := fun q hq ↦ by
  by_cases hr : ∃ r ∈ blks X.t ++ (frameLay A ++ [(itC, 1)]), InRange r.1 r.2 q
  · obtain ⟨r, hr, hq⟩ := hr
    exact someCut hX hA hF hr hq
  · rw [outCut hX fun r hr' hx ↦ hr ⟨r, hr', hx⟩]
    exact hq

include hX hA hF H H2 in
theorem rtC : RtAt (wrt B) σ2 (dC s d k X A d2) := by
  refine ⟨⟨_, H2.inv.frame fun p hp ↦ outCut hX fun r hr hq ↦ ?_⟩, ⟨H2.apart.1, H2.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ kept2 hX hA hF _ ((H2.apart.2.2 b hb).1 i hi), (H2.apart.2.2 b hb).2⟩⟩,
    fun l hl ↦ ⟨(H2.got.1 l hl).1.of_agree fun i hi ↦ outCut hX fun r hr hq ↦ ?_, (H2.got.1 l hl).2⟩, H2.got.2⟩
  · have ho := ownE H (H2.own p hp)
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact H2.apart.1 r (blk2 hX H2 hr).1 i hi hp
    · rcases List.mem_append.1 hr with hr | hr
      · have h1 := hA.layAt r hr
        have := inRange_bound rfl hq (by omega)
        omega
      · obtain rfl := List.mem_singleton.1 hr
        have := it_at hF hq
        omega
  · obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    have hn : (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := by rw [e, nat_add (by omega)]; omega
    rcases List.mem_append.1 hr with hr | hr
    · have h1 := blks_at X.t hX.t r hr
      have := inRange_bound rfl hq (by omega)
      omega
    · rcases List.mem_append.1 hr with hr | hr
      · have h1 := hA.layAt r hr
        have := inRange_bound rfl hq (by omega)
        omega
      · obtain rfl := List.mem_singleton.1 hr
        have := it_at hF hq
        omega

/-! ## The state -/

/-- The value of a register at the cut. -/
noncomputable def look (s : Seed) (d : DataMem) (k : Nat) (X : Cont) (A : Cut2) (r : Reg64) : UInt64 :=
  match A.regs.lookup r with
  | some v => UInt64.ofBitVec (v.eval (A.envAt k (gC s d k X) (mS s d)))
  | none => 0

/-- **The machine at the cut.** -/
noncomputable def mC (s : Seed) (d : DataMem) (k : Nat) (X : Cont) (A : Cut2) (d2 : DataMem) : MachineData where
  regs := { rax := look s d k X A .rax, rbx := look s d k X A .rbx, rcx := look s d k X A .rcx, rdx := look s d k X A .rdx, rsi := look s d k X A .rsi, rdi := look s d k X A .rdi,
            rsp := look s d k X A .rsp, rbp := look s d k X A .rbp, r8 := look s d k X A .r8, r9 := look s d k X A .r9, r10 := look s d k X A .r10, r11 := look s d k X A .r11,
            r12 := look s d k X A .r12, r13 := look s d k X A .r13, r14 := look s d k X A .r14, r15 := look s d k X A .r15 }
  dmem := dC s d k X A d2
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

omit [End] in
theorem mC_reg (r : Reg64) : (mC s d k X A d2).regs.get64 r = (look s d k X A r).toBitVec := by cases r <;> rfl

theorem prem (H : Grown G C σ d) (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    BuildPreAt none (wrt B) S σ 2 pE wE cellW tbP (scW C) proveBuildLoc (argsF s d) (mS s d) := (pre_of_grown H hF hT h8 hS).held.1

include hX hA hF H H2 in
/-- **The runtime along the fragment.** -/
theorem alongC (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) : Along (wrt B) S σ itC (mS s d) σ2 (mC s d k X A d2) where
  rt := rtC hX hA H H2 hF
  own q h := .inl (H2.own q h)
  live b h := (H2.live b).2 (.inr h)
  new b hb hn q hq := by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact .inl (H2.from' b (((H2.live b).1 hb).resolve_right hn) i hi)
  threads := H2.threads
  hole q hq hn := by
    by_contra hc
    have hc : ((dC s d k X A d2).get? q).isNone ≠ true := hc
    have hn' : ((dE s d).get? q).isNone := hn
    rcases chgC hX hA H2 (q := q) fun e ↦ hc (e ▸ hn) with h | h | h
    · have := ownE H h
      unfold InHole at hq
      omega
    · unfold InHole at hq
      omega
    · have hk := (keep_off (prem (s := s) (B := B) H hF hT h8 hS) h8 ⟨(itC, 1), List.mem_append_left _ (by simp [buildRegions]), h⟩).2.1
      have hk : ((dE s d).get? q).isSome := hk
      rw [Option.isNone_iff_eq_none.1 hn'] at hk
      cases hk
  kept q _ h := keptC hX hA H2 hF q h
  fixed q _ ho _ hf hi := by
    by_contra hc
    rcases chgC hX hA H2 hc with h | h | h
    · exact ho h
    · refine hf ?_
      show InRange (rspOf (mS s d) - BitVec.ofNat 64 8) (2888 + 8) q
      rw [rspS, show 0x100000#64 - BitVec.ofNat 64 8 = BitVec.ofNat 64 0xFFFF8 by decide]
      exact rgN' (by omega) (by decide)
    · exact hi h

include hX hA hF H H2 in
/-- **The runtime and the pool of two threads at the cut, from the start.** -/
theorem pastC (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) : PastAt none (wrt B) S σ 2 pE wE cellW (scW C) (argsF s d) itC (mS s d) σ2 (mC s d k X A d2) :=
  (alongC hX hA H H2 hF hT h8 hS).past (prem (B := B) H hF hT h8 hS)

/-! ## The model's buffers -/

omit [Host] [End] in
theorem ln_tau : LN.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0 = 9 := by decide +kernel

omit [Host] [End] in
/-- The slots of an output or input word. -/
theorem steps_eq : stepsOf (argsF s d) = 512 := by
  show 2 ^ LN.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0 = 512
  rw [ln_tau]
  rfl

omit [Host] [End] in
/-- A buffer's length. -/
theorem lens0 (hB : Back.SameLen (bufs0 51200 512) X.B) : X.B.q.size = 51200 ∧ (∀ i < 36, (X.B.words.getD i #[]).size = 512) ∧ (∀ i < 27, (X.B.inputs.getD i #[]).size = 512) ∧ X.B.words.size = 36 ∧ X.B.inputs.size = 27 := by
  obtain ⟨h1, h2, h3⟩ := hB
  have e : ∀ n i, i < n → ((Array.replicate n (Array.replicate 512 (none : Option K))).getD i #[]).size = 512 := fun n i hi ↦ by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hi]
    exact Array.size_replicate ..
  exact ⟨(h1 .stack).trans (Array.size_replicate ..), fun i hi ↦ (h1 (.word i)).trans (e 36 i hi), fun i hi ↦ (h1 (.input i)).trans (e 27 i hi), h2.trans (Array.size_replicate ..), h3.trans (Array.size_replicate ..)⟩

include hX hA hF in
omit [End] in
theorem holdB {e : Ent} (he : e ∈ contents X) : HoldsAt (dC s d k X A d2) e.1 e.2.2 := holdCut hX hA hF (List.mem_append_left _ he)

include H hF in
theorem gC26 (hT : ThreadFacts C) : (gC s d k X 26).toNat = 24 := by
  have h := nS_span (prem (s := s) (B := 0) H hF hT (Nat.le_refl _) (by decide)) (cd := k) (it := itC)
  have e : gC s d k X 26 = (sv ProverAsm.Layout.X64.Build.σ0 26).eval (c0.envAt k (startG itC (mS s d)) (mS s d)) := ite_eq_left (by decide)
  rw [e]
  exact h.trans (span_run (P := placesN) (inputs := argsS.inputs))

include hX H hF in
theorem blocksC (hT : ThreadFacts C) : ProverAsm.Layout.X64.Build.blocksE (gC s d k X) baC X.B = (blks X.t).take 68 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lens0 hX.B
  have e : blks X.t = ([(BitVec.ofNat 64 (adr 0), 192), (BitVec.ofNat 64 (adr 1), 864), (BitVec.ofNat 64 (adr 2), 648), (BitVec.ofNat 64 (adr 3), 3360), (BitVec.ofNat 64 (adr 4), 409600)] ++
    (List.range 36).map (fun i ↦ (BitVec.ofNat 64 (adr (5 + i)), 4096)) ++ (List.range 27).map (fun i ↦ (BitVec.ofNat 64 (adr (41 + i)), 4096))) ++ [(BitVec.ofNat 64 (adr 68), 8 * rowN X.t)] := rfl
  rw [e, List.take_left' (by simp)]
  have e1 : (List.range 36).map (fun i ↦ (baC.words i, 8 * (X.B.words.getD i #[]).size)) = (List.range 36).map fun i ↦ (BitVec.ofNat 64 (adr (5 + i)), 4096) :=
    List.map_congr_left fun i hi ↦ by rw [h2 i (List.mem_range.1 hi)]; rfl
  have e2 : (List.range 27).map (fun i ↦ (baC.inputs i, 8 * (X.B.inputs.getD i #[]).size)) = (List.range 27).map fun i ↦ (BitVec.ofNat 64 (adr (41 + i)), 4096) :=
    List.map_congr_left fun i hi ↦ by rw [h3 i (List.mem_range.1 hi)]; rfl
  unfold ProverAsm.Layout.X64.Build.blocksE gbOf BufAddrs.blocks
  rw [gC26 H hF hT, h1, h4, h5, e1, e2]
  rfl

omit [Host] [End] in
theorem usz_at {d : DataMem} {a b : BitVec 64} {l : List Nat} (h : HoldsAt d a (l.flatMap w)) (i n : Nat) (hn : l[i]? = some n) (hb : b = a + BitVec.ofNat 64 (8 * i)) (hn' : n < 2 ^ 64) : UsizeAt d b n := by
  obtain ⟨hk, hn⟩ := List.getElem?_eq_some_iff.1 hn
  exact usz_ws h i n hk hb hn hn'

omit [Host] [End] in
/-- A written slot of a buffer is in memory. -/
theorem slot_at {a : BitVec 64} {n : Nat} {b : ProverAsm.Model.Witness.Columns.Buf} (h : HoldsAt d a (((List.range n).map (slotN X.B b)).flatMap w)) (ha : a.toNat + 8 * n ≤ 2 ^ 64) {j : Nat} (hj : j < n) {v : K} (hv : X.B.get b j = some v) :
    KsAt d (off a (8 * j)) [v] := by
  have hs : slotN X.B b j = v.lane.toNat := by unfold slotN; rw [hv]; rfl
  have u : UsizeAt d (off a (8 * j)) v.lane.toNat := usz_at h j _ (by simp [hj, hs]) rfl v.lane.toNat_lt
  refine ⟨?_, ?_⟩
  · unfold NoWrap off
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    show _ + 8 * 1 ≤ _
    omega
  · have h2 := u.2
    rw [show v.lane.toNat.toUInt64 = v.lane from UInt64.ofNat_toNat] at h2
    rw [List.flatMap_singleton]
    exact h2

omit [Host] [End] in
theorem winWs_at : ∀ (l : List Win) (c : Nat) (W : Win), l[c]? = some W →
    (l.flatMap winWs)[2 * c]? = some (baC.at W.buf + BitVec.ofNat 64 (8 * W.off)).toNat ∧ (l.flatMap winWs)[2 * c + 1]? = some W.len
  | [], c, W, h => by simp at h
  | V :: l, 0, W, h => by
    obtain rfl : V = W := by simpa using h
    exact ⟨rfl, rfl⟩
  | V :: l, c + 1, W, h => by
    have := winWs_at l c W (by simpa using h)
    rw [List.flatMap_cons, show 2 * (c + 1) = 2 * c + 2 by omega, show 2 * c + 2 + 1 = 2 * c + 1 + 2 by omega, List.getElem?_append_right (by show 2 ≤ _; omega),
      List.getElem?_append_right (by show 2 ≤ _; omega)]
    exact this

omit [Host] [End] in
theorem vecs_ok : (∀ i < 36, (vecsN 5 36)[3 * i]? = some 512 ∧ (vecsN 5 36)[3 * i + 1]? = some (baC.words i).toNat ∧ (vecsN 5 36)[3 * i + 2]? = some 512 ∧ baC.words i ≠ 0 ∧ (baC.words i).toNat % 8 = 0 ∧
      (baC.words i).toNat + 4096 ≤ 2 ^ 64) ∧
    ∀ i < 27, (vecsN 41 27)[3 * i]? = some 512 ∧ (vecsN 41 27)[3 * i + 1]? = some (baC.inputs i).toNat ∧ (vecsN 41 27)[3 * i + 2]? = some 512 ∧ baC.inputs i ≠ 0 ∧ (baC.inputs i).toNat % 8 = 0 ∧
      (baC.inputs i).toNat + 4096 ≤ 2 ^ 64 := by decide +kernel

omit [Host] [End] in
theorem vec_at {j n i A : Nat} {p : BitVec 64} (h : HoldsAt d (BitVec.ofNat 64 A) ((vecsN j n).flatMap w))
    (e : (vecsN j n)[3 * i]? = some 512 ∧ (vecsN j n)[3 * i + 1]? = some p.toNat ∧ (vecsN j n)[3 * i + 2]? = some 512 ∧ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + 4096 ≤ 2 ^ 64) :
    VecX d (off (BitVec.ofNat 64 A) (24 * i)) p 512 := by
  have h0 : UsizeAt d (off (BitVec.ofNat 64 A) (24 * i)) 512 := usz_at h (3 * i) 512 e.1 (by rw [← Nat.mul_assoc]) (by decide)
  refine ⟨⟨512, h0, usz_at h (3 * i + 1) _ e.2.1 ?_ (BitVec.isLt _), usz_at h (3 * i + 2) 512 e.2.2.1 ?_ (by decide), Nat.le_refl _, by decide, e.2.2.2.1, e.2.2.2.2.1⟩, h0⟩ <;>
  · show BitVec.ofNat 64 A + BitVec.ofNat 64 (24 * i) + _ = BitVec.ofNat 64 A + _
    rw [add_ofNat_add]
    congr 2
    omega

omit [Host] [End] in
theorem mem_word {i : Nat} (hi : i < 36) : (BitVec.ofNat 64 (adr (5 + i)), 4096, ((List.range 512).map (slotN X.B (.word i))).flatMap w) ∈ contents X :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))

omit [Host] [End] in
theorem mem_input {i : Nat} (hi : i < 27) : (BitVec.ofNat 64 (adr (41 + i)), 4096, ((List.range 512).map (slotN X.B (.input i))).flatMap w) ∈ contents X :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

include hX hA hF H H2 in
/-- **The model's buffers and windows are in memory.** -/
theorem bufC (hT : ThreadFacts C) : BufMem σ (mS s d) (argsF s d) (gC s d k X) baC X.B X.W σ2 (mC s d k X A d2) where
  q := rfl
  words i hi := steps_eq (s := s) (d := d) ▸ vec_at (holdB hX hA hF (List.mem_of_getElem? (i := 1) rfl)) (vecs_ok.1 i hi)
  inputs i hi := steps_eq (s := s) (d := d) ▸ vec_at (holdB hX hA hF (List.mem_of_getElem? (i := 2) rfl)) (vecs_ok.2 i hi)
  fresh x hx h0 := by
    rw [blocksC hX H hF hT] at hx
    have hx := List.mem_of_mem_take hx
    have hb := blks_at X.t hX.t x hx
    have h2 := blk2 hX H2 hx
    refine ⟨h2.1, fun hl ↦ ?_, fun i hi ↦ someCut hX hA hF (List.mem_append_left _ hx) (ProverAsm.Runtime.inRange_add hi), by unfold NoWrap; omega, fun i hi ↦ .inl (h2.2 _ (ProverAsm.Runtime.inRange_add hi))⟩
    exact H.apart.1 x hl 0 h0 (h2.2 _ (ProverAsm.Runtime.inRange_add h0))
  apart := by
    rw [blocksC hX H hF hT]
    refine ((blks_apart X.t hX.t).imp_of_mem fun {x y} hx hy h q h1 h2 ↦ ?_).sublist (List.take_sublist _ _)
    have h3 := blks_at X.t hX.t x hx
    have h4 := blks_at X.t hX.t y hy
    have h1 := inRange_bound rfl h1 (by omega)
    have h2 := inRange_bound rfl h2 (by omega)
    omega
  wins := by
    have h := holdB (s := s) (d := d) (k := k) (d2 := d2) hX hA hF (List.mem_of_getElem? (i := 3) rfl)
    refine ⟨hX.W, fun c hc ↦ ?_⟩
    have e := winWs_at X.W.toList c X.W[c] (by rw [Array.getElem?_toList, Array.getElem?_eq_getElem hc])
    exact ⟨usz_at h (2 * c + 1) _ e.2 (by show _ + BitVec.ofNat 64 (16 * c + 8) = _; congr 2; omega) (hX.lens c hc),
      fun _ ↦ usz_at h (2 * c) _ e.1 (by show _ + BitVec.ofNat 64 (16 * c) = _; congr 2; omega) (BitVec.isLt _)⟩
  bufs := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := lens0 hX.B
    have idx : ∀ {a : Array (Option K)} {j : Nat} {v : K}, a[j]? = some (some v) → j < a.size ∧ a.getD j none = some v := fun {a j v} h ↦
      ⟨(Array.getElem?_eq_some_iff.1 h).1, by rw [Array.getD_eq_getD_getElem?, h]; rfl⟩
    have out : ∀ {a : Array (Array (Option K))} {i j : Nat} {v : K}, (a.getD i #[])[j]? = some (some v) → i < a.size := fun {a i j v} h ↦ by
      by_contra hc
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show a.size ≤ i by omega)] at h
      simp at h
    refine ⟨fun j v h ↦ ?_, fun i j v h ↦ ?_, fun i j v h ↦ ?_⟩
    · have := idx h
      exact slot_at (b := .stack) (holdB hX hA hF (List.mem_of_getElem? (i := 4) rfl)) (by exact (by decide : (BitVec.ofNat 64 (adr 4)).toNat + 8 * 51200 ≤ 2 ^ 64)) (h1 ▸ this.1) this.2
    · have hi := h4 ▸ out h
      have := idx h
      exact slot_at (b := .word i) (holdB hX hA hF (mem_word hi)) (vecs_ok.1 i hi).2.2.2.2.2 (h2 i hi ▸ this.1) this.2
    · have hi := h5 ▸ out h
      have := idx h
      exact slot_at (b := .input i) (holdB hX hA hF (mem_input hi)) (vecs_ok.2 i hi).2.2.2.2.2 (h3 i hi ▸ this.1) this.2

end

end

#guard_axioms pastC
#guard_axioms bufC

end ProverX64V3Clmul.Runtime.Witness.BuildRun
