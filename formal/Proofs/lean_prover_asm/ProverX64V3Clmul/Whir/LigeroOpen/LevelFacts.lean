module

public import ProverX64V3Clmul.Whir.LigeroOpen.LevelCuts
public import ProverX64V3Clmul.Whir.LigeroOpen.LevelModel
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`, the loop over the tree's levels: what holds at its cuts

- `osLev`: the blocks that are held: the list, the tokens, the known nodes `qo`, and the rest. `osN`: the same with the new token's block `po` beside the list.
- `Lv`: the ghosts that stay over the levels. `Ld`: a state in the loop, at level `l`. `Tu`: the ghosts of a level. `FK` and `FLev`: the known nodes are the `K` numbers `G`.
- `HAt.perm`, `Blk.perm`: the blocks in another order. `gd0`: a cut without regions of its own.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Statement.Commit (cutOf cutNodes)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- The block of the known nodes: the `K` numbers `G`. -/
def Vw.kn (v : Vw) (qb : BitVec 64) (K : Nat) (G : Nat → Nat) : Obj := .nums qb (8 * v.nq) K G
/-- The numbers of a list. -/
def gd (ks : List Nat) (i : Nat) : Nat := ks.getD i 0

/-- The blocks besides the list. -/
def osR (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (qo : Obj) (ts : List (BitVec 64 × List UInt8)) : List Obj := toksO ts ++ qo :: (v.locs lp ++ osG v ob gp gc)
def osLev (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (qo : Obj) (tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) : List Obj := listO tp tc ts :: osR v ob gp gc lp qo ts
def osN (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (qo : Obj) (tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (po : Obj) : List Obj := listO tp tc ts :: po :: osR v ob gp gc lp qo ts

/-- The count of the tree's nodes. -/
def Vw.cnt (v : Vw) : Nat := (cutNodes v.a.N (cutOf v.a.N) v.a.word).length

/-- **The ghosts that stay over the levels.** -/
structure Lv [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb : BitVec 64) (g : Nat → BitVec 64) : Prop extends Lo v ob gp gc lp g where
  g38 : g 38 = qb
  g46 : g 46 = v.a.b.nodes
  g47 : g 47 = BitVec.ofNat 64 v.cnt
  g48 : g 48 = BitVec.ofNat 64 v.a.N
  g49 : g 49 = BitVec.ofNat 64 (2 ^ 64 - 8) - qb
  g50 : g 50 = BitVec.ofNat 64 (2 * 2 ^ v.a.N / 2 ^ cutOf v.a.N)
  g51 : g 51 = BitVec.ofNat 64 (2 * 2 ^ v.a.N)
  g52 : g 52 = BitVec.ofNat 64 (2 * v.ps.length)

/-- The ghosts of the list and of the level. -/
structure Li (tp : BitVec 64) (tc len l : Nat) (g : Nat → BitVec 64) : Prop where
  g40 : g 40 = tp
  g41 : g 41 = BitVec.ofNat 64 tc
  g42 : g 42 = BitVec.ofNat 64 len
  g53 : g 53 = BitVec.ofNat 64 l

/-- **A state in the loop over the levels**: the tokens `ts` are in the list at `tp`, with room for `tc`; the blocks are `os`. -/
structure Ld [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l : Nat) (os : List Obj) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Lv v ob gp gc lp qb g, Li tp tc ts.length l g where
  blk : Blk os d.dmem
  le : ts.length ≤ tc

/-- **The ghosts of level `l`** with `K` known nodes. -/
structure Tu (v : Vw) (qb : BitVec 64) (l K : Nat) (g : Nat → BitVec 64) : Prop where
  g54 : g 54 = BitVec.ofNat 64 K
  g55 : l < cutOf v.a.N → g 55 = BitVec.ofNat 64 (2 ^ 64 - 2 ^ (cutOf v.a.N - l))
  g56 : cutOf v.a.N ≤ l → g 56 = BitVec.ofNat 64 (2 * 2 ^ v.a.N / 2 ^ cutOf v.a.N - 2 * 2 ^ v.a.N / 2 ^ l)
  g57 : g 57 = BitVec.ofNat 64 (2 * v.ps.length - 2 * v.ps.length / 2 ^ l)
  g58 : g 58 = at8 qb K
  g59 : l < cutOf v.a.N → g 59 = BitVec.ofNat 64 (cutOf v.a.N - l)
  g68 : g 68 = BitVec.ofNat 64 (8 * K)

/-- The head of a level. -/
structure F683 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (G : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ld v ob gp gc lp qb tp tc ts l (osLev v ob gp gc lp (v.kn qb K G) tp tc ts) g d where
  g54 : g 54 = BitVec.ofNat 64 K

/-- In the turn of node `i`; `os` are the blocks. -/
structure FLev [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (os : List Obj) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ld v ob gp gc lp qb tp tc ts l os g d, Tu v qb l K g where
  hi : i < K
  g60 : g 60 = at8 qb i

/-- The search of the node `y` among the known ones: it is among the `z` from `b` on, if it is one. -/
structure F747 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (G : Nat → Nat) (i y b z : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends FLev v ob gp gc lp qb tp tc ts l K (osLev v ob gp gc lp (v.kn qb K G) tp tc ts) i g d where
  g61 : g 61 = BitVec.ofNat 64 y
  g62 : g 62 = BitVec.ofNat 64 b
  hb : b + z ≤ K
  win : ∀ j < K, G j = y → b ≤ j ∧ j < b + z
  g70 : g 70 = at8 qb (b + z / 2)
structure F737 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (G : Nat → Nat) (i y b z : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends F747 v ob gp gc lp qb tp tc ts l K G i y b z g d where
  hz : 2 ≤ z
  g63 : g 63 = BitVec.ofNat 64 z

/-- The search of the group of `y` among the groups. -/
structure F782 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (os : List Obj) (i y b z : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends FLev v ob gp gc lp qb tp tc ts l K os i g d where
  hl : l < cutOf v.a.N
  g61 : g 61 = BitVec.ofNat 64 y
  g62 : g 62 = BitVec.ofNat 64 b
  g64 : g 64 = BitVec.ofNat 64 (y / 2 ^ (cutOf v.a.N - l))
  hb : b + z ≤ v.gs.length
  win : ∀ j < v.gs.length, v.gs.getD j 0 = y / 2 ^ (cutOf v.a.N - l) → b ≤ j ∧ j < b + z
  g70 : g 70 = at8 gp (b + z / 2)
structure F761 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (os : List Obj) (i y b z : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends F782 v ob gp gc lp qb tp tc ts l K os i y b z g d where
  hz : 2 ≤ z
  g63 : g 63 = BitVec.ofNat 64 z

/-- The digest is at place `m` of the nodes at `bp`. -/
structure F793 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (os : List Obj) (i m : Nat) (bp : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends FLev v ob gp gc lp qb tp tc ts l K os i g d where
  g65 : g 65 = BitVec.ofNat 64 m
  g66 : g 66 = bp

/-- After `malloc`: the answer is in ghost 67. -/
structure F796 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (os : List Obj) (i m : Nat) (bp : BitVec 64) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends F793 v ob gp gc lp qb tp tc ts l K os i m bp g d where
  got : Got (blks os) new (g 67) 32

/-- The new block `p`, and the digest's place. -/
structure F798 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (qo : Obj) (i m : Nat) (bp p : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends F793 v ob gp gc lp qb tp tc ts l K (osN v ob gp gc lp qo tp tc ts (.any (p, 32))) i m bp g d where
  g67 : g 67 = p
  g70 : g 70 = bp + BitVec.ofNat 64 (32 * m)

/-- The digest is in the new block. -/
structure F808 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (qo : Obj) (i : Nat) (p : BitVec 64) (xs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends FLev v ob gp gc lp qb tp tc ts l K (osN v ob gp gc lp qo tp tc ts (.bytes p 32 xs)) i g d where
  g67 : g 67 = p
structure F709 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (qo : Obj) (i : Nat) (p : BitVec 64) (xs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends F808 v ob gp gc lp qb tp tc ts l K qo i p xs g d where
  lt : ts.length < tc
  g70 : g 70 = at8 tp (3 * ts.length)

/-- While the known nodes change: `K` were there at the level's start. -/
structure FD [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (os : List Obj) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ld v ob gp gc lp qb tp tc ts l os g d where
  g54 : g 54 = BitVec.ofNat 64 K
  g68 : g 68 = BitVec.ofNat 64 (8 * K)

end

public section

/-! ## Blocks in another order -/

theorem Blk.perm {os os' : List Obj} {d : DataMem} (h : Blk os d) (hp : os.Perm os') : Blk os' d :=
  ⟨(List.Perm.map Obj.b hp).nodup_iff.mp h.nd, fun o ho ↦ h.all o (hp.mem_iff.mpr ho)⟩

theorem Hp.perm [Kraken.Labels] {x : Fx} {new new' : List (BitVec 64 × Nat)} {d : MachineData} (h : Hp x new d) (hs : ∀ c, c ∈ new ↔ c ∈ new') : Hp x new' d := by
  obtain ⟨⟨σ, h⟩, hdf⟩ := h
  exact ⟨⟨σ, { h with
    live := fun b ↦ (h.live b).trans (or_congr Iff.rfl (hs b))
    base := fun b hb ↦ h.base b ((hs b).mpr hb)
    fresh := fun b hb ↦ h.fresh b ((hs b).mpr hb)
    txt := fun t ht ↦ absurd ht List.not_mem_nil }⟩, hdf⟩

/-- **The blocks in another order.** -/
theorem HAt.perm [Host] {x : Fx} {k : Nat} {A : Cut2} {new new' : List (BitVec 64 × Nat)} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (h : HAt x k A new P g st)
    (hs : ∀ c, c ∈ new ↔ c ∈ new') (hP : P g st.data → P' g st.data) : HAt x k A new' P' g st :=
  ⟨h.at2, Hp.perm h.hp hs, h.regs.more fun c hc ↦ (hs c).mp hc, hP h.p⟩

theorem blks_perm {os os' : List Obj} (hp : os.Perm os') (c : BitVec 64 × Nat) : c ∈ blks os ↔ c ∈ blks os' := (List.Perm.map Obj.b hp).mem_iff

/-- **A block changes**, which is at any place of the list. -/
theorem Blk.mid {x : Fx} {o o' : Obj} {as bs : List Obj} {d d' : DataMem} {W : BitVec 64 → Prop} (h : Blk (as ++ o :: bs) d) (hs : Same x (blks (as ++ o :: bs)) d d' W) (hb : o'.b = o.b)
    (hW : ∀ y ∈ as ++ bs, ∀ q, InRange y.b.1 y.b.2 q → ¬ W q) (ho : o'.P d') : Blk (as ++ o' :: bs) d' := by
  have h1 := h.perm List.perm_middle
  have h2 : Same x (blks (o :: (as ++ bs))) d d' W := fun q hq ↦ hs q (hq.imp_right (Or.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, (blks_perm List.perm_middle c).mpr hc, h⟩))
  exact (h1.head h2 hb hW ho).perm List.perm_middle.symm

theorem Blk.mid_ne {o : Obj} {as bs : List Obj} {d : DataMem} (h : Blk (as ++ o :: bs) d) {y : Obj} (hy : y ∈ as ++ bs) : y.b ≠ o.b := (h.perm List.perm_middle).ne hy

theorem osN_perm (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (qo : Obj) (tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (po : Obj) :
    (po :: osLev v ob gp gc lp qo tp tc ts).Perm (osN v ob gp gc lp qo tp tc ts po) := List.Perm.swap ..

section
variable [Kraken.Labels] {x : Fx} {v : Vw} {ob gp lp qb tp : BitVec 64} {gc tc l K : Nat} {ts : List (BitVec 64 × List UInt8)} {os : List Obj} {g g' : Nat → BitVec 64} {d d' : MachineData}

theorem Lv.keep (h : Lv v ob gp gc lp qb g) (hg : ∀ j < 53, j < 40 ∨ 42 < j → g' j = g j) : Lv v ob gp gc lp qb g' := by
  have hG : Gh v g' := h.toGh.keep fun j hj ↦ hg j (by omega) (by omega)
  obtain ⟨⟨⟨-, h30, h32, h33, h34, h35, h45⟩, h36, h37, h43, h44⟩, h38, h46, h47, h48, h49, h50, h51, h52⟩ := h
  refine ⟨⟨⟨hG, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hg _ (by decide) (by decide)] <;> assumption

theorem Li.keep {len : Nat} (h : Li tp tc len l g) (hg : ∀ j < 54, g' j = g j) : Li tp tc len l g' := by
  obtain ⟨h40, h41, h42, h53⟩ := h
  constructor <;> rw [hg _ (by decide)] <;> assumption

theorem Ld.keep (h : Ld v ob gp gc lp qb tp tc ts l os g d) (hg : ∀ j < 54, g' j = g j) (hb : Blk os d'.dmem) : Ld v ob gp gc lp qb tp tc ts l os g' d' :=
  { toLv := h.toLv.keep fun j hj _ ↦ hg j (by omega), toLi := h.toLi.keep hg, blk := hb, le := h.le }

theorem Tu.keep (h : Tu v qb l K g) (hg : ∀ j, 54 ≤ j → j < 60 ∨ j = 68 → g' j = g j) : Tu v qb l K g' := by
  obtain ⟨h54, h55, h56, h57, h58, h59, h68⟩ := h
  constructor <;> rw [hg _ (by decide) (by decide)] <;> assumption

/-- The same where the blocks hold other things. -/
theorem Ld.keep' {os' : List Obj} (h : Ld v ob gp gc lp qb tp tc ts l os g d) (hg : ∀ j < 54, g' j = g j) (hb : Blk os' d'.dmem) : Ld v ob gp gc lp qb tp tc ts l os' g' d' :=
  { toLv := h.toLv.keep fun j hj _ ↦ hg j (by omega), toLi := h.toLi.keep hg, blk := hb, le := h.le }

/-- A step that writes the frame only leaves the blocks. -/
theorem Blk.still {env : Env} (h : Blk os d.dmem) (hs : Same x (blks os) d.dmem d'.dmem (InLim env [])) : Blk os d'.dmem := h.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW

theorem Ld.still {env : Env} (h : Ld v ob gp gc lp qb tp tc ts l os g d) (hs : Same x (blks os) d.dmem d'.dmem (InLim env [])) (hg : ∀ j < 54, g' j = g j) : Ld v ob gp gc lp qb tp tc ts l os g' d' :=
  h.keep hg (h.blk.still hs)

theorem FLev.still {i : Nat} {env : Env} (h : FLev v ob gp gc lp qb tp tc ts l K os i g d) (hs : Same x (blks os) d.dmem d'.dmem (InLim env [])) (hg : ∀ j < 61, g' j = g j) (h68 : g' 68 = g 68) :
    FLev v ob gp gc lp qb tp tc ts l K os i g' d' :=
  { toLd := h.toLd.still hs fun j hj ↦ hg j (by omega), toTu := h.toTu.keep fun j _ hj ↦ hj.elim (fun hj ↦ hg j (by omega)) fun e ↦ e ▸ h68, hi := h.hi, g60 := (hg 60 (by decide)).trans h.g60 }

/-- A part of the known nodes' block. -/
theorem kn_bl {G : Nat → Nat} (h : Blk os d.dmem) (hm : v.kn qb K G ∈ os) {i n : Nat} (hi : i + n ≤ K) (hn : 0 < n) : Bl (blks os) (at8 qb i) (8 * n) :=
  bl8 (p := qb) (c := 8 * v.nq) (mem_blks hm) (by have := (h.all _ hm).1; omega) (by omega)

theorem grp_bl (h : Blk os d.dmem) (hm : v.grp gp gc ∈ os) {i : Nat} (hi : i < v.gs.length) : Bl (blks os) (at8 gp i) 8 :=
  bl8 (p := gp) (c := 8 * gc) (mem_blks hm) (by have := (h.all _ hm).1; omega) (by decide)

omit [Kraken.Labels] in
theorem kn_mem {G : Nat → Nat} : v.kn qb K G ∈ osLev v ob gp gc lp (v.kn qb K G) tp tc ts := by simp [osLev, osR]
omit [Kraken.Labels] in
theorem grp_mem {qo : Obj} : v.grp gp gc ∈ osLev v ob gp gc lp qo tp tc ts := by simp [osLev, osR, osG]
omit [Kraken.Labels] in
theorem loc_mem {qo : Obj} (hc : 0 < cutOf v.a.N) : v.locO lp v.lc ∈ osR v ob gp gc lp qo ts := by
  have : v.locs lp = [v.locO lp v.lc] := ite_eq_right (by omega)
  simp [osR, this]

end

/-! ## The cuts' regions -/

/-- The known nodes' block: its size, and its place. -/
theorem kn_size {x : Fx} {v : Vw} [Kraken.Labels] (hv : Ok' x v) {qb : BitVec 64} {K : Nat} {G : Nat → Nat} {os : List Obj} {d : MachineData} (hp : Hp x (blks os) d) (h : Blk os d.dmem) (hm : v.kn qb K G ∈ os) :
    K ≤ v.nq ∧ v.nq < 2 ^ 38 ∧ qb.toNat + 8 * v.nq < 2 ^ 64 ∧ ProverX64V3Clmul.Whir.Open.Has K G qb d :=
  ⟨by have : 8 * K ≤ 8 * v.nq := (h.all _ hm).1; omega, hv.nq38, (hp.size (mem_blks hm)).2.2.2, (h.all _ hm).2⟩

/-- A cut without regions of its own. -/
theorem gd0 [Host] {x : Fx} {v : Vw} (hv : Ok' x v) {k i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {new : List (BitVec 64 × Nat)} {F : (Nat → BitVec 64) → MachineData → Prop} (hF : ∀ g d, F g d → Gh v g) :
    Good x k (L.cut i [] [] [] regs words [] [] ret) new F :=
  fun g d h hp ↦ ⟨(hF g d h).regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb tp : BitVec 64} {gc tc l K : Nat} {ts : List (BitVec 64 × List UInt8)} {os : List Obj} {G : Nat → Nat} {k i : Nat} (hv : Ok' x v)
include hv

theorem F725.good : Good x k c725 (blks (osLev v ob gp gc lp (v.kn qb K G) tp tc ts)) (FLev v ob gp gc lp qb tp tc ts l K (osLev v ob gp gc lp (v.kn qb K G) tp tc ts) i) := fun g _ h hp ↦
  ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 60) 8; rw [h.g60]; exact kn_bl h.blk kn_mem (n := 1) h.hi (by decide), trivial⟩ trivial .nil trivial, aliasOk ⟨alias0 rfl, trivial⟩⟩

theorem F737.good {y b z : Nat} : Good x k c737 (blks (osLev v ob gp gc lp (v.kn qb K G) tp tc ts)) (F737 v ob gp gc lp qb tp tc ts l K G i y b z) := fun g d h hp ↦ by
  have hz := h.hz
  have hb := h.hb
  have hn := (h.blk.all _ kn_mem).1
  have := hv.nq38
  refine ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 70) 8; rw [h.g70]; exact kn_bl h.blk kn_mem (n := 1) (by omega) (by decide), trivial⟩ trivial .nil trivial, aliasOk ⟨aliasE rfl h.g70 ?_, trivial⟩⟩
  refine (gp8 h.g38 (nv_add (nv_shrv (gv h.g63) (nv_lit 1) (by omega) (by decide)) (gv h.g62))).trans ?_
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]

theorem F747.good {y b : Nat} : Good x k c747 (blks (osLev v ob gp gc lp (v.kn qb K G) tp tc ts)) (F747 v ob gp gc lp qb tp tc ts l K G i y b 1) := fun g d h hp ↦
  ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 70) 8; rw [h.g70]; exact kn_bl h.blk kn_mem (n := 1) h.hb (by decide), trivial⟩ trivial .nil trivial, aliasOk ⟨aliasE rfl h.g70 (gp8 h.g38 (gv h.g62)), trivial⟩⟩

theorem F761.good (hm : v.grp gp gc ∈ os) {y b z : Nat} : Good x k c761 (blks os) (F761 v ob gp gc lp qb tp tc ts l K os i y b z) := fun g d h hp ↦ by
  have hz := h.hz
  have hb := h.hb
  have hn := (h.blk.all _ hm).1
  have hsz := (hp.size (mem_blks hm)).2.1
  have hsz : 8 * gc < 2 ^ 63 := hsz
  refine ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 70) 8; rw [h.g70]; exact grp_bl h.blk hm (by omega), trivial⟩ trivial .nil trivial, aliasOk ⟨aliasE rfl h.g70 ?_, trivial⟩⟩
  refine (gp8 h.g34 (nv_add (nv_shrv (gv h.g63) (nv_lit 1) (by omega) (by decide)) (gv h.g62))).trans ?_
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]

theorem F782.good (hm : v.grp gp gc ∈ os) {y b : Nat} : Good x k c782 (blks os) (F782 v ob gp gc lp qb tp tc ts l K os i y b 1) := fun g d h hp ↦
  ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 70) 8; rw [h.g70]; exact grp_bl h.blk hm h.hb, trivial⟩ trivial .nil trivial, aliasOk ⟨aliasE rfl h.g70 (gp8 h.g34 (gv h.g62)), trivial⟩⟩

variable {qo : Obj} {m : Nat} {bp p : BitVec 64}

omit hv in
theorem ad_eval {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (h65 : g 65 = BitVec.ofNat 64 m) (h66 : g 66 = bp) : adS.eval (A.envAt k g d) = bp + BitVec.ofNat 64 (32 * m) :=
  (gp h66 (nv_shl (gv h65) (by decide))).trans (by rw [show m * 2 ^ 5 = 32 * m by omega])

theorem F798.goodT (hbp : In x.Rd (bp + BitVec.ofNat 64 (32 * m)) 32) : Good x k c798t (blks (osN v ob gp gc lp qo tp tc ts (.any (p, 32)))) (F798 v ob gp gc lp qb tp tc ts l K qo i m bp p) := fun g d h hp ↦
  ⟨h.toGh.regs hv hp ⟨by show In x.Rd (g 70) 32; rw [h.g70]; exact hbp, trivial⟩ trivial ⟨.inr ⟨(p, 32), by simp [osN, blks, Obj.any], by show Part _ (g 67) 32; rw [h.g67]; exact Part.whole (c := (p, 32)) (show 0 < 32 by decide)⟩, trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨aliasE rfl h.g70 (ad_eval h.g65 h.g66), alias0 rfl, trivial⟩⟩

theorem F798.goodL (hc : 0 < cutOf v.a.N) (hbp : bp = lp) (hm : m < v.lc) : Good x k c798l (blks (osN v ob gp gc lp qo tp tc ts (.any (p, 32)))) (F798 v ob gp gc lp qb tp tc ts l K qo i m bp p) := fun g d h hp ↦ by
  have m1 : (p, 32) ∈ blks (osN v ob gp gc lp qo tp tc ts (.any (p, 32))) := by simp [osN, blks, Obj.any]
  have m2 : (lp, 32 * v.lc) ∈ blks (osN v ob gp gc lp qo tp tc ts (.any (p, 32))) := mem_blks (o := v.locO lp v.lc) (by simp [osN, loc_mem hc])
  have p1 : Part (p, 32) (g 67) 32 := by rw [h.g67]; exact Part.whole (c := (p, 32)) (show 0 < 32 by decide)
  have p2 : Part (lp, 32 * v.lc) (g 70) 32 := ⟨32 * m, by rw [h.g70, hbp], by show _ ≤ 32 * v.lc; omega, by decide⟩
  have hne : (p, 32) ≠ (lp, 32 * v.lc) := fun e ↦ by
    have := (h.blk.perm (osN_perm ..).symm).ne (y := v.locO lp v.lc) (by simp [osLev, loc_mem hc])
    exact this e.symm
  exact ⟨h.toGh.regs hv hp trivial ⟨⟨_, m2, p2⟩, trivial⟩ ⟨.inr ⟨_, m1, p1⟩, trivial⟩ (List.pairwise_singleton _ _) ⟨⟨hp.apart m1 m2 hne p1 p2, trivial⟩, trivial⟩,
    aliasOk ⟨aliasE rfl h.g70 (ad_eval h.g65 h.g66), alias0 rfl, trivial⟩⟩

theorem F709.good {xs : List UInt8} : Good x k c709 (blks (osN v ob gp gc lp qo tp tc ts (.bytes p 32 xs))) (F709 v ob gp gc lp qb tp tc ts l K qo i p xs) := fun g d h hp ↦ by
  have := h.lt
  refine ⟨h.toGh.regs hv hp trivial trivial ⟨.inr ⟨(tp, 24 * tc), by simp [osN, blks, listO, Obj.nums], ⟨8 * (3 * ts.length), h.g70, by show _ ≤ 24 * tc; omega, by decide⟩⟩, trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩,
    aliasOk ⟨aliasE rfl h.g70 ?_, trivial⟩⟩
  refine (gp8 h.g40 (nv_add (gv h.g42) (nv_mul (gv h.g42) 2))).trans ?_
  rw [show ts.length + ts.length * 2 = 3 * ts.length by omega]

end

end

end ProverX64V3Clmul.Whir.LigeroOpen
