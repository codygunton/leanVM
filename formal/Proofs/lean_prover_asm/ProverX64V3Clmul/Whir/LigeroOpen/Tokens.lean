module

public import ProverX64V3Clmul.Whir.LigeroOpen.Once
public import ProverX64V3Clmul.Whir.LigeroOpen.TokEdges
import all ProverX64V3Clmul.Whir.LigeroOpen.TokCuts
import ProverAsm.Whir.Rec.OpenFirst.PathModel
import ProverAsm.Contract.Commit.Layout
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the rows' tokens

`tokens_done`: from `c385`, where the queries are sorted, to `c643`, where the list has a token of each, its leaf's row as bytes; or to a refused allocation.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has inLim_win)
open ProverAsm.Statement.Commit (cutOf)
open ProverAsm.Model.Merkle
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The row of a leaf, as bytes. -/
def Vw.rowT (v : Vw) (q : Nat) : List UInt8 := (v.a.word q).flatMap K.toBytes

/-- The blocks of the loop, with the tokens `ts` in the list. -/
def osK (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) : List Obj :=
  listO tp v.once.length ts :: (toksO ts ++ v.onceO qb :: osT v ob gp gc lp)

/-- **What stays over the loop**, with the tokens `ts` of the first queries. -/
structure FK [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) (g : Nat → BitVec 64) : Prop extends Lo v ob gp gc lp g where
  g38 : g 38 = qb
  g39 : g 39 = BitVec.ofNat 64 v.once.length
  g40 : g 40 = tp
  g41 : g 41 = BitVec.ofNat 64 v.once.length
  g51 : g 51 = BitVec.ofNat 64 ts.length
  toks : ts.map (·.2) = (v.once.take ts.length).map v.rowT
  lt : ts.length < v.once.length

/-- After the call for the list. -/
structure F405 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb : BitVec 64) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F385 v ob gp gc lp qb g d where
  g52 : g 52 = BitVec.ofNat 64 v.once.length
  got : Got (blks (v.onceO qb :: osT v ob gp gc lp)) new (g 40) (24 * v.once.length)

/-- Before the next query. -/
structure F455 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FK v ob gp gc lp qb tp ts g where
  blk : Blk (osK v ob gp gc lp qb tp ts) d.dmem
  g55 : g 55 = at8 qb ts.length

/-- The query that is next. -/
def Vw.nx (v : Vw) (ts : List (BitVec 64 × List UInt8)) : Nat := v.once.getD ts.length 0

/-- The search of its leaf, which is among the `z` from `b` on. -/
structure FS [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) (b z : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FK v ob gp gc lp qb tp ts g where
  blk : Blk (osK v ob gp gc lp qb tp ts) d.dmem
  g56 : g 56 = BitVec.ofNat 64 (v.nx ts)
  g58 : g 58 = BitVec.ofNat 64 b
  hb : b + z ≤ v.ps.length
  win : ∀ s < v.ps.length, v.p s = v.nx ts → b ≤ s ∧ s < b + z

structure F464 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) (b z : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FS v ob gp gc lp qb tp ts b z g d where
  hz : 2 ≤ z
  g57 : g 57 = BitVec.ofNat 64 z
  g55 : g 55 = at8 v.pb (b + z / 2)

structure F477 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) (b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FS v ob gp gc lp qb tp ts b 1 g d where
  g55 : g 55 = at8 v.pb b

/-- The leaf is number `s`, and the block for its row is asked for. -/
structure F494 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) (s : Nat) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends FK v ob gp gc lp qb tp ts g where
  blk : Blk (osK v ob gp gc lp qb tp ts) d.dmem
  g58 : g 58 = BitVec.ofNat 64 s
  hs : s < v.ps.length
  he : v.p s = v.nx ts
  got : Got (blks (osK v ob gp gc lp qb tp ts)) new (g 59) 384

structure F515 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) (s : Nat) (p : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends FK v ob gp gc lp qb tp ts g where
  blk : Blk (.any (p, 384) :: osK v ob gp gc lp qb tp ts) d.dmem
  g58 : g 58 = BitVec.ofNat 64 s
  hs : s < v.ps.length
  he : v.p s = v.nx ts
  g59 : g 59 = p
  g60 : g 60 = at8 v.rb (48 * s)

/-- The row is copied. -/
structure F447 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) (p : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FK v ob gp gc lp qb tp ts g where
  blk : Blk (.bytes p 384 (v.rowT (v.nx ts)) :: osK v ob gp gc lp qb tp ts) d.dmem
  g59 : g 59 = p
  g61 : g 61 = at8 tp (3 * ts.length)

/-- The tokens are there. -/
structure F643b [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (ts : List (BitVec 64 × List UInt8)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Tk v ob gp gc lp (v.onceO qb) tp v.once.length ts g d where
  g39 : g 39 = BitVec.ofNat 64 v.once.length
  toks : ts.map (·.2) = v.once.map v.rowT

end

public section

local notation "Ev" => Eventually (step1 Host.exe)

/-! ## The blocks in another order -/

theorem _root_.ProverX64V3Clmul.Whir.Open.HeapWalk.Hp.perm [Kraken.Labels] {x : Fx} {new new' : List (BitVec 64 × Nat)} {d : MachineData} (h : Hp x new d) (hm : ∀ c, c ∈ new ↔ c ∈ new') : Hp x new' d := by
  obtain ⟨⟨σ, hh⟩, hdf⟩ := h
  exact ⟨⟨σ, hh.rtAt, hh.thr, hh.kept, hh.same, hh.own, fun b ↦ (hh.live b).trans (or_congr_right (hm b)), fun b hb ↦ hh.base b ((hm b).mpr hb), fun b hb ↦ hh.fresh b ((hm b).mpr hb), fun _ ht ↦ by cases ht⟩, hdf⟩

theorem _root_.ProverX64V3Clmul.Whir.Open.HeapWalk.HAt.perm [Host] {x : Fx} {k : Nat} {A : Cut2} {new new' : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (h : HAt x k A new P g st) (hm : ∀ c, c ∈ new ↔ c ∈ new') : HAt x k A new' P g st := ⟨h.at2, h.hp.perm hm, h.regs.more fun c hc ↦ (hm c).mp hc, h.p⟩

section
variable {v : Vw} {ob gp lp qb tp p : BitVec 64} {gc : Nat} {ts : List (BitVec 64 × List UInt8)}

theorem mem_osK {o : Obj} (h : o ∈ v.onceO qb :: osT v ob gp gc lp) : o ∈ osK v ob gp gc lp qb tp ts := List.mem_cons_of_mem _ (List.mem_append_right _ h)

theorem rows_osK : v.rows ∈ osK v ob gp gc lp qb tp ts := mem_osK (List.mem_cons_of_mem _ (List.mem_append_right _ rows_osG))
theorem pos_osK : v.pos ∈ osK v ob gp gc lp qb tp ts := mem_osK (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [osG, osL])))

/-- **The blocks with one token more**, in the order of the loop. -/
theorem osK_perm (xs : List UInt8) (hx : xs.length = 384) : ∀ c, c ∈ blks (Obj.bytes p 384 xs :: osK v ob gp gc lp qb tp ts) ↔ c ∈ blks (osK v ob gp gc lp qb tp (ts ++ [(p, xs)])) := fun c ↦ by
  have e1 : (Obj.bytes p 384 xs).b = (p, 384) := rfl
  have e2 : ∀ ts', (listO tp v.once.length ts').b = (tp, 24 * v.once.length) := fun _ ↦ rfl
  simp only [blks, osK, toksO, List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, e1, e2, show (Obj.bytes p xs.length xs).b = (p, 384) from by rw [hx]; rfl]
  tauto

theorem nodup_osK (xs : List UInt8) (hx : xs.length = 384) (h : (blks (Obj.bytes p 384 xs :: osK v ob gp gc lp qb tp ts)).Nodup) : (blks (osK v ob gp gc lp qb tp (ts ++ [(p, xs)]))).Nodup := by
  refine (List.Perm.nodup_iff ?_).mp h
  have e3 : (Obj.bytes p xs.length xs).b = (p, 384) := by rw [hx]; rfl
  simp only [blks, osK, toksO, List.map_cons, List.map_append, List.map_nil, e3, List.append_assoc, List.cons_append, List.nil_append]
  refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_)
  exact (List.perm_middle (a := (p, 384))).symm

/-- A query of the sorted ones is a query. -/
theorem once_mem {q : Nat} : q ∈ v.once ↔ q ∈ v.a.qs := by unfold Vw.once; rw [mem_dedupAdjacent, List.mem_mergeSort]

/-- The row of a leaf from its words. -/
theorem row_of_has [Kraken.Labels] {x : Fx} (hT : Tr x v) {d : MachineData} {s : Nat} (hs : s < v.ps.length) (h : Has 48 (fun j ↦ v.rowW (48 * s + j)) p d) (hm : Mapped d.dmem p 384) : BytesAt d.dmem p (v.rowT (v.p s)) := by
  have hl : (v.a.word (v.p s)).length = 48 := row_length hT _ (by unfold Vw.p; rw [List.getD_eq_getElem _ _ hs]; exact List.getElem_mem _)
  refine ks_of_has (fun j hj ↦ ?_) (by rw [hl]; exact hm)
  rw [hl] at hj
  refine (h j hj).trans ?_
  show ((v.a.word (v.p ((48 * s + j) / 48))).getD ((48 * s + j) % 48) 0).lane.toNat = _
  rw [show (48 * s + j) / 48 = s by omega, show (48 * s + j) % 48 = j by omega]

end

section
variable [Kraken.Labels] {v : Vw} {ob gp lp qb tp : BitVec 64} {gc : Nat} {ts : List (BitVec 64 × List UInt8)} {g g' : Nat → BitVec 64}

theorem FK.keep (h : FK v ob gp gc lp qb tp ts g) (hg : ∀ j < 52, g' j = g j) : FK v ob gp gc lp qb tp ts g' where
  toLo := h.toLo.same fun j hj ↦ hg j (by omega)
  g38 := (hg _ (by decide)).trans h.g38
  g39 := (hg _ (by decide)).trans h.g39
  g40 := (hg _ (by decide)).trans h.g40
  g41 := (hg _ (by decide)).trans h.g41
  g51 := (hg _ (by decide)).trans h.g51
  toks := h.toks
  lt := h.lt

/-- The next query is one, and its leaf is opened. -/
theorem nx_leaf {x : Fx} (hv : Ok' x v) (h : ts.length < v.once.length) : v.nx ts ∈ v.a.qs ∧ v.nx ts < 2 ^ 64 ∧ ∃ s < v.ps.length, v.p s = v.nx ts := by
  have hm : v.nx ts ∈ v.a.qs := by unfold Vw.nx; rw [List.getD_eq_getElem _ _ h]; exact once_mem.mp (List.getElem_mem _)
  obtain ⟨t, ht, e⟩ := List.mem_iff_getElem.mp hm
  have e : v.q t = v.nx ts := by unfold Vw.q; rw [List.getD_eq_getElem _ _ ht]; exact e
  exact ⟨hm, by rw [← e, ← hv.qs t ht]; exact Open.word_lt _ _, by obtain ⟨s, hs, h2⟩ := hv.find t ht; exact ⟨s, hs, h2.trans e⟩⟩

end

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb tp p : BitVec 64} {gc k s b z : Nat} {ts : List (BitVec 64 × List UInt8)} {new : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hv : Ok' x v)
include hv

theorem F405.good : Good x k c405 new (F405 v ob gp gc lp qb new) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F1304.good : Good x k c1304 new (fun g _ ↦ Gh v g) := fun _ _ h hp ↦ ⟨h.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F1254.good : Good x k c1254 new (fun g _ ↦ Gh v g) := fun _ _ h hp ↦ ⟨h.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F494.good : Good x k c494 new (F494 v ob gp gc lp qb tp ts s new) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F643.good : Good x k c643 new (F643 v ob gp gc lp qb tp ts) := fun g _ h hp ↦
  ⟨h.toGh.regs hv hp ⟨by show In x.Rd (g 4) 176; rw [h.g4]; exact hv.w, trivial⟩ trivial trivial .nil trivial, aliasOk ⟨alias0 rfl, trivial⟩⟩

theorem F455.good (hn : ∀ c ∈ blks (osK v ob gp gc lp qb tp ts), c ∈ new) : Good x k c455 new (F455 v ob gp gc lp qb tp ts) := fun g d h hp ↦ by
  have hP := (h.blk.all (v.onceO qb) (mem_osK List.mem_cons_self)).1
  have hlt := h.lt
  exact ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 55) 8; rw [h.g55]; exact bl8 (c := 8 * v.nq) (hn _ (mem_blks (o := v.onceO qb) (mem_osK List.mem_cons_self))) (by omega) (by decide), trivial⟩ trivial .nil trivial,
    aliasOk ⟨aliasE rfl h.g55 (gp8 h.g38 (gv h.g51)), trivial⟩⟩

omit hv [Host] in
theorem pos_bl' {d : DataMem} (h : Blk (osK v ob gp gc lp qb tp ts) d) (hs : s < v.ps.length) : Bl (blks (osK v ob gp gc lp qb tp ts)) (at8 v.pb s) 8 :=
  bl8 (p := v.pb) (c := 8 * v.pc) (mem_blks pos_osK) (by have := (h.all v.pos pos_osK).1; omega) (by decide)

theorem F464.good : Good x k c464 (blks (osK v ob gp gc lp qb tp ts)) (F464 v ob gp gc lp qb tp ts b z) := fun g d h hp ↦ by
  have hz := h.hz
  have hb := h.hb
  have hn := (h.blk.all v.pos pos_osK).1
  have hsz := (hp.size (mem_blks (o := v.pos) (os := osK v ob gp gc lp qb tp ts) pos_osK)).2.1
  have hsz : 8 * v.pc < 2 ^ 63 := hsz
  refine ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 55) 8; rw [h.g55]; exact pos_bl' h.blk (by omega), trivial⟩ trivial .nil trivial, aliasOk ⟨aliasE rfl h.g55 ?_, trivial⟩⟩
  refine (gp8 h.g22 (nv_add (nv_shrv (gv h.g57) (nv_lit 1) (by omega) (by decide)) (gv h.g58))).trans ?_
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]

theorem F477.good : Good x k c477 (blks (osK v ob gp gc lp qb tp ts)) (F477 v ob gp gc lp qb tp ts b) := fun g d h hp ↦
  ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 55) 8; rw [h.g55]; exact pos_bl' h.blk (by have := h.hb; omega), trivial⟩ trivial .nil trivial, aliasOk ⟨aliasE rfl h.g55 (gp8 h.g22 (gv h.g58)), trivial⟩⟩

omit hv in
theorem F515.parts {d : MachineData} (h : F515 v ob gp gc lp qb tp ts s p g d) : Part v.rows.b (g 60) 384 ∧ Part (p, 384) (g 59) 384 := by
  have h1 : 8 * (48 * v.ps.length) ≤ 8 * v.rc := (h.blk.all v.rows (List.mem_cons_of_mem _ rows_osK)).1
  have hs := h.hs
  exact ⟨⟨8 * (48 * s), h.g60, by show _ ≤ 8 * v.rc; omega, by decide⟩, ⟨0, h.g59.trans (BitVec.add_zero _).symm, Nat.le_refl _, by decide⟩⟩

theorem F515.good : Good x k c515 (blks (.any (p, 384) :: osK v ob gp gc lp qb tp ts)) (F515 v ob gp gc lp qb tp ts s p) := fun g d h hp ↦ by
  obtain ⟨b1, b2⟩ := h.parts
  have m1 : v.rows.b ∈ blks (.any (p, 384) :: osK v ob gp gc lp qb tp ts) := mem_blks (List.mem_cons_of_mem _ rows_osK)
  have m2 : (p, 384) ∈ blks (.any (p, 384) :: osK v ob gp gc lp qb tp ts) := List.mem_cons_self
  refine ⟨h.toGh.regs hv hp trivial ⟨⟨_, m1, b1⟩, trivial⟩ ⟨.inr ⟨_, m2, b2⟩, trivial⟩ (List.pairwise_singleton _ _) ⟨⟨hp.apart m2 m1 (h.blk.ne rows_osK).symm b2 b1, trivial⟩, trivial⟩, aliasOk ⟨?_, alias0 rfl, trivial⟩⟩
  have e := pv_add (E := c515.envAt k g d) (ProverX64V3Clmul.Whir.Open.HeapWalk.gp h.g25 (nv_lit 96)) (nv_mul' 384 (gv h.g58))
  refine e.trans ?_
  show _ = g 60 + BitVec.ofInt 64 96
  rw [h.g60, show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, shift_add, show 96 + 384 * s = 8 * (48 * s) + 96 by omega]

theorem F447.good (xs : List UInt8) : Good x k c447 (blks (.bytes p 384 xs :: osK v ob gp gc lp qb tp ts)) (F447 v ob gp gc lp qb tp ts p) := fun g d h hp ↦ by
  have hlt := h.lt
  refine ⟨h.toGh.regs hv hp trivial trivial ⟨.inr (by show Bl _ (g 61) 24; rw [h.g61]; exact bl8 (p := tp) (c := 24 * v.once.length) (List.mem_cons_of_mem _ List.mem_cons_self) (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨aliasE rfl h.g61 ?_, trivial⟩⟩
  refine (gp8 h.g40 (nv_add (gv h.g51) (nv_mul (gv h.g51) 2))).trans ?_
  rw [show ts.length + ts.length * 2 = 3 * ts.length by omega]

/-- **The list is asked for.** -/
theorem t385 (hp : Placed code k) {Sm : Nat} (hmal : MallocSpec x.rt Sm) (hSm : Sm + 656 ≤ x.S) (h : HAt x k c385 (blks (v.onceO qb :: osT v ob gp gc lp)) (F385 v ob gp gc lp qb) g st) :
    Ev (fun st' ↦ ∃ new g', HAt x k c405 new (F405 v ob gp gc lp qb new) g' st') st := by
  have f := h.p
  have hnq := hv.sizes
  have hP := (f.blk.all (v.onceO qb) List.mem_cons_self).1
  have hn0 : 0 < v.once.length := by
    have h0 := hv.nq0
    exact List.length_pos_of_mem (once_mem.mpr (List.getElem_mem (l := v.a.qs) h0))
  have e8 : b8S.eval (c385.envAt k g st.data) = BitVec.ofNat 64 (8 * v.once.length) := by
    have e1 := gp8 (E := c385.envAt k g st.data) f.g38 (gv f.g39)
    show BinOp.apply .sub .W64 _ (g 38) = _
    rw [e1, ChunkWalk.sub64, f.g38, BitVec.add_comm, BitVec.add_sub_cancel]
  have e24 : b24S.eval (c385.envAt k g st.data) = BitVec.ofNat 64 (24 * v.once.length) := (nv_add e8 (nv_mul e8 2)).trans (num_eq (by omega))
  have q1 := nz e24 (by omega) (by omega)
  have q2 := nv_lt e8 (nv_lit 3074457345618258600) (by omega) (by decide)
  refine h.at2.walk hp w385 (by exact ⟨trivial, rfl, trivial, trivial⟩) ⟨fun st1 hl ↦ absurd (q1.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ ?_, fun st1 hl ↦ absurd (isF q2 (Bool.or_eq_false_iff.mp hl.2.1.1).1) (by omega), trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 24 * v.once.length := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r385.2, e24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine (h.malloc hv.ok hl.1 hl.2.2 (Stp := fun _ ↦ False) hmal (by rw [hv.F]; exact hSm) r385.1 hrdi (by omega) rfl (σ := s385) (res := [(.rax, 40)]) (lim := []) (P' := F405 v ob gp gc lp qb) (hv.F.symm ▸ e385) fun d2 new' hg hp2 hs ↦ ?_).mono
    fun st2 h2 ↦ ⟨_, _, (h2.resolve_right id).choose_spec⟩
  have hF : F405 v ob gp gc lp qb new' (gC s385 [(.rax, 40)] [] (c385.envAt k g st.data) d2) d2 :=
    { toLo := f.toLo.same fun j hj ↦ by
        rw [gC_gok s385 [(.rax, 40)] [] _ d2 j ((fun (h9 : (40 : Nat) ≠ j) ↦ by simp [exOf, h9.symm]) (by omega))]
        exact ChunkWalk.gOf_low (N := 52) (by decide) _ (by omega)
      g38 := f.g38, g39 := f.g39, g52 := (nv_shr e8 (by omega) (n := 3) (by decide)).trans (num_eq (by omega))
      blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW, got := hg }
  obtain ⟨r1, r2⟩ := F405.good (k := k) hv _ _ hF hp2
  exact ⟨r1, r2, hF⟩

/-- **The list's block**, or `malloc` was refused. -/
theorem t405 (hp : Placed code k) (h : HAt x k c405 new (F405 v ob gp gc lp qb new) g st) :
    Ev (fun st' ↦ (∃ tp g', HAt x k c455 (blks (osK v ob gp gc lp qb tp [])) (F455 v ob gp gc lp qb tp []) g' st') ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  have hnq := hv.sizes
  have hP := (f.blk.all (v.onceO qb) List.mem_cons_self).1
  have hn0 : 0 < v.once.length := by
    have h0 := hv.nq0
    exact List.length_pos_of_mem (once_mem.mpr (List.getElem_mem (l := v.a.qs) h0))
  have q := ev0 (E := c405.envAt k g st.data) (.var 40)
  have q0 := nv_eq (E := c405.envAt k g st.data) (gv f.g39) (nv_lit 0) (by omega) (by decide)
  refine h.at2.walk hp w405 (by exact ⟨trivial, trivial, trivial, trivial⟩) ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ absurd (isT q0 hl.2.1.1) (by omega), fun st1 hl ↦ .done _ (.inl ?_), trivial⟩
  · refine ((h.to hv.ok (F1304.good hv) hv.F hl e405r fun _ _ ↦ f.toGh.keep fun j hj ↦ rfl).at2.walk hp w1304 (by exact ⟨rfl, trivial⟩) ⟨fun st2 hl2 ↦ .done _ (.of_raw hl2.2.2.1 ?_), trivial⟩).mono fun _ h ↦ .inr h
    rw [show reg st2.data .rdi = _ from hl2.1.regs .rdi _ r1304]
    show BitVec.ofNat 64 8 ≠ 0
    decide
  obtain ⟨-, -, rfl, hne⟩ := f.got.resolve_left fun h' ↦ isF q hl.2.1.2.1 h'.1
  have h : HAt x k c405 (blks (osK v ob gp gc lp qb (g 40) [])) (F405 v ob gp gc lp qb _) g st := h
  refine ⟨g 40, _, h.to hv.ok (F455.good hv fun _ h ↦ h) hv.F hl e405 fun _ hs ↦ ?_⟩
  exact { toLo := f.toLo.same fun j hj ↦ hj.elim (fun h ↦ ChunkWalk.gOf_low (N := 41) (by decide) _ (by omega)) fun h ↦ by rcases h with rfl | rfl | rfl <;> rfl
          g38 := f.g38, g39 := f.g39, g40 := rfl, g41 := f.g52, g51 := rfl, toks := rfl, lt := hn0, g55 := gp8 f.g38 (nv_lit 0)
          blk := (f.blk.keep hs (fun _ ho ↦ List.mem_cons_of_mem _ (mem_blks ho)) fun _ _ _ _ ↦ noW).cons (o := listO (g 40) v.once.length []) hne ⟨Nat.zero_le _, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩ }

/-- Before the next query, or all are done. -/
theorem t455 (hp : Placed code k) (h : HAt x k c455 (blks (osK v ob gp gc lp qb tp ts)) (F455 v ob gp gc lp qb tp ts) g st) :
    Ev (fun st' ↦ (∃ g', HAt x k c477 (blks (osK v ob gp gc lp qb tp ts)) (F477 v ob gp gc lp qb tp ts 0) g' st') ∨
      ∃ g', HAt x k c464 (blks (osK v ob gp gc lp qb tp ts)) (F464 v ob gp gc lp qb tp ts 0 v.ps.length) g' st') st := by
  have f := h.p
  have hlt := f.lt
  obtain ⟨n0, n1⟩ := n_size hv h.hp f.blk rows_osK (mem_blks rows_osK)
  have g24 : (Sym.var 24).eval (c455.envAt k g st.data) = BitVec.ofNat 64 v.ps.length := gv f.g24
  have q1 := nv_eq g24 (nv_lit 1) (by omega) (by decide)
  have q0 := nz g24 n0 (by omega)
  have l4 : (Sym.load 4 0 8).eval (c455.envAt k g st.data) = BitVec.ofNat 64 (v.nx ts) := by
    refine (load_reg (A := c455) (b := g 55) (sz := 8) rfl).trans ?_
    rw [BitVec.add_zero, f.g55]
    exact congrArg _ ((f.blk.all _ (mem_osK List.mem_cons_self)).2 _ hlt)
  refine h.at2.walk hp w455 (by exact ⟨trivial, trivial, trivial, trivial⟩) ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ absurd (q0.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have e1 := isT q1 hl.2.1.1
    refine ⟨_, h.to hv.ok (F477.good hv) hv.F hl e455 fun _ hs ↦ ?_⟩
    exact { toFK := f.toFK.keep fun j hj ↦ ChunkWalk.gOf_low (N := 52) (by decide) _ hj
            blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW
            g56 := l4, g58 := rfl, hb := by omega, win := fun s hs _ ↦ by omega, g55 := gp8 f.g22 (nv_lit 0) }
  · have e1 := isF q1 hl.2.1.2.1
    refine ⟨_, h.to hv.ok (F464.good hv) hv.F hl e455s fun _ hs ↦ ?_⟩
    exact { toFK := f.toFK.keep fun j hj ↦ ChunkWalk.gOf_low (N := 52) (by decide) _ hj
            blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW
            g56 := l4, g58 := rfl, hb := by omega, win := fun s hs _ ↦ by omega, hz := by omega, g57 := f.g24
            g55 := (gp8 f.g22 (nv_add (nv_shrv g24 (nv_lit 1) (by omega) (by decide)) (nv_lit 0))).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]) }

/-- **A step of the search.** -/
theorem t464 (hp : Placed code k) (h : HAt x k c464 (blks (osK v ob gp gc lp qb tp ts)) (F464 v ob gp gc lp qb tp ts b z) g st) :
    Ev (fun st' ↦ (∃ b' z' g', z' < z ∧ HAt x k c464 (blks (osK v ob gp gc lp qb tp ts)) (F464 v ob gp gc lp qb tp ts b' z') g' st') ∨
      ∃ b' g', HAt x k c477 (blks (osK v ob gp gc lp qb tp ts)) (F477 v ob gp gc lp qb tp ts b') g' st') st := by
  have f := h.p
  obtain ⟨n0, n1⟩ := n_size hv h.hp f.blk rows_osK (mem_blks rows_osK)
  have hz := f.hz
  have hb := f.hb
  have hm : b + z / 2 < v.ps.length := by omega
  have l4 : (Sym.load 4 0 8).eval (c464.envAt k g st.data) = BitVec.ofNat 64 (v.p (b + z / 2)) := by
    refine (load_reg (A := c464) (b := g 55) (sz := 8) rfl).trans ?_
    rw [BitVec.add_zero, ← (f.blk.all v.pos pos_osK).2 _ hm, f.g55]
  have hqt : v.nx ts < 2 ^ 64 := (nx_leaf hv f.lt).2.1
  have hpm : v.p (b + z / 2) < 2 ^ 64 := by rw [← (f.blk.all v.pos pos_osK).2 _ hm]; exact Open.word_lt _ _
  have hh : (hfS (.var 57)).eval (c464.envAt k g st.data) = BitVec.ofNat 64 (z / 2) := (nv_shrv (gv f.g57) (nv_lit 1) (by omega) (by decide)).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one])
  have hl' : lfS.eval (c464.envAt k g st.data) = BitVec.ofNat 64 (z - z / 2) := nv_sub (gv f.g57) hh (by omega)
  have hbs : bsS.eval (c464.envAt k g st.data) = BitVec.ofNat 64 (if v.nx ts < v.p (b + z / 2) then b else b + z / 2) :=
    nv_ite (nv_ja l4 (gv f.g56) hpm hqt) (gv f.g58) ((nv_add hh (gv f.g58)).trans (by rw [Nat.add_comm]))
  obtain ⟨n1, n2⟩ := ProverAsm.Whir.Rec.OpenFirst.search_any (X := v.p) (x := v.nx ts) hv.mono hz hb f.win
  have q := nv_ja hl' (nv_lit 1) (by omega) (by decide)
  refine h.at2.walk hp w464 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have h1 := isT q hl.2.1.1
    refine ⟨if v.nx ts < v.p (b + z / 2) then b else b + z / 2, z - z / 2, _, by omega, h.to hv.ok (F464.good hv) hv.F hl e464 fun _ hs ↦ ?_⟩
    exact { toFK := f.toFK.keep fun j hj ↦ ChunkWalk.gOf_low (N := 52) (by decide) _ hj
            blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW
            g56 := f.g56, g58 := hbs, hb := n1, win := n2, hz := by omega, g57 := hl'
            g55 := (gp8 f.g22 (nv_add (nv_shrv hl' (nv_lit 1) (by omega) (by decide)) hbs)).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]) }
  · have h1 := isF q hl.2.1.1
    have e1 : z - z / 2 = 1 := by omega
    rw [e1] at n1 n2
    refine ⟨if v.nx ts < v.p (b + z / 2) then b else b + z / 2, _, h.to hv.ok (F477.good hv) hv.F hl e464e fun _ hs ↦ ?_⟩
    exact { toFK := f.toFK.keep fun j hj ↦ ChunkWalk.gOf_low (N := 52) (by decide) _ hj
            blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW
            g56 := f.g56, g58 := hbs, hb := n1, win := n2, g55 := gp8 f.g22 hbs }

theorem find (hp : Placed code k) : ∀ (n b z : Nat) (g : Nat → BitVec 64) (st : MachineState), z ≤ n → HAt x k c464 (blks (osK v ob gp gc lp qb tp ts)) (F464 v ob gp gc lp qb tp ts b z) g st →
    Ev (fun st' ↦ ∃ b g', HAt x k c477 (blks (osK v ob gp gc lp qb tp ts)) (F477 v ob gp gc lp qb tp ts b) g' st') st
  | 0, b, z, g, st, hn, h => by have := h.p.hz; omega
  | n + 1, b, z, g, st, hn, h => (t464 hv hp h).bind fun st1 h1 ↦ by
    rcases h1 with ⟨b', z', g1, hz, h1⟩ | h1
    · exact find hp n b' z' g1 st1 (by omega) h1
    · exact .done _ h1

/-- **The leaf is found**, and a block for its row is asked for. -/
theorem t477 (hp : Placed code k) {Sm : Nat} (hmal : MallocSpec x.rt Sm) (hSm : Sm + 656 ≤ x.S) (h : HAt x k c477 (blks (osK v ob gp gc lp qb tp ts)) (F477 v ob gp gc lp qb tp ts b) g st) :
    Ev (fun st' ↦ ∃ new g', HAt x k c494 new (F494 v ob gp gc lp qb tp ts b new) g' st') st := by
  have f := h.p
  obtain ⟨n0, n1⟩ := n_size hv h.hp f.blk rows_osK (mem_blks rows_osK)
  have hb : b < v.ps.length := by have := f.hb; omega
  obtain ⟨-, hqt, s, hs, e⟩ := nx_leaf hv f.lt
  have he : v.p b = v.nx ts := by
    have := f.win s hs e
    obtain rfl : s = b := by omega
    exact e
  have l4 : (Sym.load 4 0 8).eval (c477.envAt k g st.data) = BitVec.ofNat 64 (v.nx ts) := by
    refine (load_reg (A := c477) (b := g 55) (sz := 8) rfl).trans ?_
    rw [BitVec.add_zero, ← he, ← (f.blk.all v.pos pos_osK).2 _ hb, f.g55]
  have ql := nv_eq l4 (gv f.g56) hqt hqt
  have h48 : (Sym.bin .mul .W64 (.var 58) (.lit 48)).eval (c477.envAt k g st.data) = BitVec.ofNat 64 (b * 48) := nv_mul (gv f.g58) 48
  have qc := nv_lt (gv (E := c477.envAt k g st.data) f.g27) h48 (by omega) (by omega)
  have qA := nv_ja (nv_lit 48) (nv_sub (gv (E := c477.envAt k g st.data) f.g27) h48 (by omega)) (by decide) (by omega)
  refine h.at2.walk hp w477 (by exact ⟨trivial, trivial, trivial, rfl, trivial⟩) ⟨fun st1 hl ↦ absurd rfl (isT (nv_not ql) hl.2.1.1), fun st1 hl ↦ absurd (isT qc hl.2.1.1) (by omega), fun st1 hl ↦ absurd (isT qA hl.2.1.1) (by omega),
    fun st1 hl ↦ ?_, trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 384 := by rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r477.2]; rfl
  refine (h.malloc hv.ok hl.1 hl.2.2 (Stp := fun _ ↦ False) hmal (by rw [hv.F]; exact hSm) r477.1 hrdi (by decide) rfl (σ := []) (res := [(.rax, 59)]) (lim := []) (P' := F494 v ob gp gc lp qb tp ts b) (hv.F.symm ▸ e477) fun d2 new' hg hp2 hs ↦ ?_).mono
    fun st2 h2 ↦ ⟨_, _, (h2.resolve_right id).choose_spec⟩
  have hlo : ∀ j < 59, gC [] [(.rax, 59)] [] (c477.envAt k g st.data) d2 j = g j := fun j hj ↦ by
    rw [gC_gok [] [(.rax, 59)] [] _ d2 j ((fun (h9 : (59 : Nat) ≠ j) ↦ by simp [exOf, h9.symm]) (by omega))]
    rfl
  have hF : F494 v ob gp gc lp qb tp ts b new' (gC [] [(.rax, 59)] [] (c477.envAt k g st.data) d2) d2 :=
    { toFK := f.toFK.keep fun j hj ↦ hlo j (by omega)
      blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW, g58 := f.g58, hs := hb, he := he, got := hg }
  obtain ⟨r1, r2⟩ := F494.good (k := k) hv _ _ hF hp2
  exact ⟨r1, r2, hF⟩

/-- **`malloc`'s answer for the row.** -/
theorem t494 (hp : Placed code k) (h : HAt x k c494 new (F494 v ob gp gc lp qb tp ts s new) g st) :
    Ev (fun st' ↦ (∃ p g', HAt x k c515 (blks (.any (p, 384) :: osK v ob gp gc lp qb tp ts)) (F515 v ob gp gc lp qb tp ts s p) g' st') ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  have q := nv_not (ev0 (E := c494.envAt k g st.data) (.var 59))
  refine h.at2.walk hp w494 (by exact ⟨trivial, trivial, trivial⟩) ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨-, -, rfl, hne⟩ := f.got.resolve_left fun h' ↦ isT q hl.2.1.1 h'.1
    have h : HAt x k c494 (blks (.any (g 59, 384) :: osK v ob gp gc lp qb tp ts)) (F494 v ob gp gc lp qb tp ts s _) g st := h
    refine ⟨g 59, _, h.to hv.ok (F515.good hv) hv.F hl e494 fun _ hs ↦ ?_⟩
    exact { toFK := f.toFK.keep fun j hj ↦ ChunkWalk.gOf_low (N := 52) (by decide) _ hj
            blk := (f.blk.keep hs (fun _ ho ↦ List.mem_cons_of_mem _ (mem_blks ho)) fun _ _ _ _ ↦ noW).cons (o := .any (g 59, 384)) hne trivial
            g58 := f.g58, hs := f.hs, he := f.he, g59 := rfl, g60 := (gp8 f.g25 (nv_mul (gv f.g58) 48)).trans (by rw [Nat.mul_comm s]) }
  · refine ((h.to hv.ok (F1254.good hv) hv.F hl e494r fun _ _ ↦ f.toGh.keep fun j hj ↦ rfl).at2.walk hp w1254 (by exact ⟨rfl, trivial⟩) ⟨fun st2 hl2 ↦ .done _ (.of_raw hl2.2.2.1 ?_), trivial⟩).mono fun _ h ↦ .inr h
    rw [show reg st2.data .rdi = _ from hl2.1.regs .rdi _ r1254]
    show BitVec.ofNat 64 1 ≠ 0
    decide

/-- **The row is copied.** -/
theorem t515 (hp : Placed code k) (hT : Tr x v) (h : HAt x k c515 (blks (.any (p, 384) :: osK v ob gp gc lp qb tp ts)) (F515 v ob gp gc lp qb tp ts s p) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c447 (blks (.bytes p 384 (v.rowT (v.nx ts)) :: osK v ob gp gc lp qb tp ts)) (F447 v ob gp gc lp qb tp ts p) g' st') st := by
  have f := h.p
  have hs := f.hs
  obtain ⟨b1, b2⟩ := f.parts
  have m1 : v.rows.b ∈ blks (.any (p, 384) :: osK v ob gp gc lp qb tp ts) := mem_blks (List.mem_cons_of_mem _ rows_osK)
  have m2 : (p, 384) ∈ blks (.any (p, 384) :: osK v ob gp gc lp qb tp ts) := List.mem_cons_self
  have hap := h.hp.apart m2 m1 (f.blk.ne rows_osK).symm b2 b1
  have n1 := b1.noWrap (h.hp.noWrap m1)
  have n2 := h.hp.size m2
  have n2 : 0 < 384 ∧ 384 < 2 ^ 63 ∧ p ≠ 0 ∧ p.toNat + 384 < 2 ^ 64 := n2
  have q : (SBool.not (.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .mul .W64 (.lit 18446744073709551232) (.var 58)) (.bin .sub .W64 (.var 59) (.var 25))) (.lit 1)) (.lit 127))).eval (c515.envAt k g st.data) = true := by
    have e : (Sym.bin .sub .W64 (.bin .add .W64 (.bin .mul .W64 (.lit 18446744073709551232) (.var 58)) (.bin .sub .W64 (.var 59) (.var 25))) (.lit 1)).eval (c515.envAt k g st.data) = p - g 60 - 1#64 := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 18446744073709551232) (g 58)) (BinOp.apply .sub .W64 (g 59) (g 25))) (BitVec.ofNat 64 1) = _
      rw [ChunkWalk.sub64, ChunkWalk.add64, ChunkWalk.mul64, ChunkWalk.sub64, f.g58, f.g59, f.g25, f.g60]
      have e1 : BitVec.ofNat 64 18446744073709551232 * BitVec.ofNat 64 s = - BitVec.ofNat 64 (8 * (48 * s)) := by
        rw [show 8 * (48 * s) = 384 * s by omega, BitVec.ofNat_mul, show (BitVec.ofNat 64 18446744073709551232) = - BitVec.ofNat 64 384 from by decide, BitVec.neg_mul]
      rw [e1]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    rw [show ∀ c : SBool, (SBool.not c).eval (c515.envAt k g st.data) = !(c.eval (c515.envAt k g st.data)) from fun _ ↦ rfl, ChunkWalk.ev_ult, e]
    rw [f.g59] at hap
    unfold Apart at hap
    unfold NoWrap at n1
    have : ¬ (p - g 60 - 1#64).toNat < 127 := by
      generalize g 60 = r at hap n1
      bv_omega
    rw [show ((Sym.lit 127).eval (c515.envAt k g st.data)).toNat = 127 from rfl]
    simpa using this
  refine h.at2.walk hp w515 (by exact ⟨trivial, trivial, trivial⟩) ⟨fun st1 hl ↦ .done _ ?_, fun st1 hl ↦ absurd (q.symm.trans hl.2.1.1) (by decide), trivial⟩
  have hrc := (f.blk.all v.rows (List.mem_cons_of_mem _ rows_osK))
  have hb5 : ((c515.envAt k g st.data).regions)[5]? = some (g 59, 384) := rfl
  have hw : Has 48 (fun j ↦ v.rowW (48 * s + j)) p st1.data := fun j hj ↦ by
    have h1 := (HAt.wroteW (A := c515) hl.1 hb5 (o := 8 * j) (by omega) (v := .load 4 (8 * j) 8) fun t ht ↦ m515 j hj t ht).2
    have h2 : (Sym.load 4 (8 * j) 8).eval (c515.envAt k g st.data) = BitVec.ofNat 64 (v.rowW (48 * s + j)) := by
      refine (load_reg (A := c515) (b := g 60) (sz := 384) rfl).trans ?_
      rw [f.g60, shift_add, show 8 * (48 * s) + 8 * j = 8 * (48 * s + j) by omega]
      exact congrArg _ (hrc.2 _ (by omega))
    rw [h2, f.g59, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Vw.rowW; exact BitVec.isLt _)] at h1
    exact h1
  have h : HAt x k c515 (blks (.bytes p 384 (v.rowT (v.nx ts)) :: osK v ob gp gc lp qb tp ts)) (F515 v ob gp gc lp qb tp ts s p) g st := h
  have hlen : (v.rowT (v.nx ts)).length = 384 := by rw [← f.he]; exact rowB_length hT _ (by unfold Vw.p; rw [List.getD_eq_getElem _ _ hs]; exact List.getElem_mem _)
  refine ⟨_, h.to hv.ok (F447.good hv _) hv.F hl e515 fun hp1 hsm ↦ ?_⟩
  exact { toFK := f.toFK.keep fun j hj ↦ ChunkWalk.gOf_low (N := 52) (by decide) _ hj
          g59 := f.g59, g61 := (gp8 f.g40 (nv_add (gv f.g51) (nv_mul (gv f.g51) 2))).trans (by rw [show ts.length + ts.length * 2 = 3 * ts.length by omega])
          blk := f.blk.head (o' := .bytes p 384 (v.rowT (v.nx ts))) hsm rfl (fun y hy ↦ offW h.hp (mem_blks (List.mem_cons_of_mem _ hy)) m2 (f.blk.ne hy) hb5 b2 (Nat.le_refl _))
            ⟨by omega, f.he ▸ row_of_has hT hs hw fun i hi ↦ (hp1.byte m2 (inRange_lt hi)).1⟩ }

theorem F643b.good : Good x k c643b new (F643b v ob gp gc lp qb tp ts) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

omit hv in
/-- **The blocks after the token's header is written** to the list. -/
theorem header {S : SState} {st1 : MachineState} (hp : Hp x (blks (osK v ob gp gc lp qb tp (ts ++ [(p, v.rowT (v.nx ts))]))) st.data) (f : F447 v ob gp gc lp qb tp ts p g st.data) (hlen : (v.rowT (v.nx ts)).length = 384)
    (hm : Match (c447.envAt k g st.data) S st1.data)
    (hw : ∀ t < 8, findWrite 4 (0 + t) S.mem = some (.lit 384, t) ∧ findWrite 4 (8 + t) S.mem = some (.var 59, t) ∧ findWrite 4 (16 + t) S.mem = some (.lit 384, t))
    (hs : Same x (blks (osK v ob gp gc lp qb tp (ts ++ [(p, v.rowT (v.nx ts))]))) st.data.dmem st1.data.dmem (InLim (c447.envAt k g st.data) [(4, 0, 24)])) :
    Blk (osK v ob gp gc lp qb tp (ts ++ [(p, v.rowT (v.nx ts))])) st1.data.dmem := by
  have hlt := f.lt
  have hnd := nodup_osK _ hlen f.blk.nd
  have hb4 : ((c447.envAt k g st.data).regions)[4]? = some (g 61, 24) := rfl
  have ml : (tp, 24 * v.once.length) ∈ blks (osK v ob gp gc lp qb tp (ts ++ [(p, v.rowT (v.nx ts))])) := List.mem_cons_self
  have hpt : Part (tp, 24 * v.once.length) (g 61) 24 := ⟨8 * (3 * ts.length), f.g61, by show _ ≤ 24 * v.once.length; omega, by decide⟩
  have hsz := (hp.size ml).2.2.2
  have hsz : tp.toNat + 24 * v.once.length < 2 ^ 64 := hsz
  have stay : ∀ o ∈ Obj.bytes p 384 (v.rowT (v.nx ts)) :: osK v ob gp gc lp qb tp ts, o.b ≠ (tp, 24 * v.once.length) → o.P st1.data.dmem := fun o ho hne ↦ by
    have hmem : o.b ∈ blks (osK v ob gp gc lp qb tp (ts ++ [(p, v.rowT (v.nx ts))])) := (osK_perm _ hlen _).mp (mem_blks ho)
    exact o.stay _ _ (same_blk hs hmem (offW hp hmem ml hne hb4 hpt (Nat.le_refl _))) (f.blk.all o ho)
  have hne : ∀ o ∈ toksO (ts ++ [(p, v.rowT (v.nx ts))]) ++ v.onceO qb :: osT v ob gp gc lp, o.b ≠ (tp, 24 * v.once.length) := fun o ho e ↦ (List.nodup_cons.mp hnd).1 (show (tp, 24 * v.once.length) ∈ _ from e ▸ List.mem_map_of_mem ho)
  refine ⟨hnd, fun o ho ↦ ?_⟩
  rcases List.mem_cons.mp ho with rfl | ho
  · have hL := f.blk.all (listO tp v.once.length ts) (List.mem_cons_of_mem _ List.mem_cons_self)
    have el : (ts ++ [(p, v.rowT (v.nx ts))]).length = ts.length + 1 := by simp
    refine ⟨by rw [el]; omega, ?_⟩
    have old : ∀ j < 3 * ts.length, hdW (ts ++ [(p, v.rowT (v.nx ts))]) j = hdW ts j := fun j hj ↦ by
      unfold hdW
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    have nw : ∀ c < 3, hdW (ts ++ [(p, v.rowT (v.nx ts))]) (3 * ts.length + c) = if c = 1 then p.toNat else 384 := fun c hc ↦ by
      unfold hdW
      rw [show (3 * ts.length + c) / 3 = ts.length by omega, show (3 * ts.length + c) % 3 = c by omega, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some, hlen]
    rw [el]
    refine Has.upd (d := st.data) (d' := st1.data) (b := tp) (n := 3 * (ts.length + 1)) (w := 3 * ts.length) (k := 3) (W := InLim (c447.envAt k g st.data) [(4, 0, 24)]) (by unfold NoWrap; omega) (by omega)
      (fun i hi hn ↦ hs _ (.inr (.inr ⟨_, ml, inRange_lt (a := tp) (by show i < 24 * v.once.length; omega)⟩)) hn)
      (fun q hq ↦ by
        obtain ⟨i, -, h2, rfl⟩ := inLim_win hq hb4 (hpt.noWrap (hp.noWrap ml)) (Nat.le_refl _)
        exact ⟨i, by omega, by rw [f.g61, shift_add]⟩)
      (fun j hj hn ↦ by rw [old j (by omega)]; exact hL.2 j (by omega)) fun c hc ↦ ?_
    rw [nw c hc]
    have wr : ∀ {o : Nat} {y : Sym} {z : Nat}, o + 8 ≤ 24 → (∀ t < 8, findWrite 4 (o + t) S.mem = some (y, t)) → y.eval (c447.envAt k g st.data) = BitVec.ofNat 64 z → z < 2 ^ 64 →
        wordOf st1.data.dmem (tp + BitVec.ofNat 64 (8 * (3 * ts.length) + o)) 8 = z := fun {o y z} ho hf hy hz ↦ by
      have := (HAt.wroteW (A := c447) hm hb4 ho hf).2
      rwa [hy, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz, f.g61, shift_add] at this
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · exact wr (o := 0) (z := 384) (by decide) (fun t ht ↦ (hw t ht).1) rfl (by decide)
    · have := wr (o := 8) (z := p.toNat) (by decide) (fun t ht ↦ (hw t ht).2.1) (show g 59 = _ by rw [f.g59, BitVec.ofNat_toNat, BitVec.setWidth_eq]) p.isLt
      rwa [show 8 * (3 * ts.length) + 8 = 8 * (3 * ts.length + 1) by omega] at this
    · have := wr (o := 16) (z := 384) (by decide) (fun t ht ↦ (hw t ht).2.2) rfl (by decide)
      rwa [show 8 * (3 * ts.length) + 16 = 8 * (3 * ts.length + 2) by omega] at this
  · have hn := hne o ho
    rcases List.mem_append.mp ho with ho | ho
    · unfold toksO at ho
      rw [List.map_append] at ho
      rcases List.mem_append.mp ho with ho | ho
      · exact stay o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ho))) hn
      · obtain rfl := List.mem_singleton.mp ho
        have := stay _ List.mem_cons_self (by rwa [show (Obj.bytes p (v.rowT (v.nx ts)).length (v.rowT (v.nx ts))).b = (p, 384) by rw [hlen]; rfl] at hn)
        exact ⟨Nat.le_refl _, this.2⟩
    · exact stay o (List.mem_cons_of_mem _ (mem_osK ho)) hn

/-- **The token goes to the list.** -/
theorem t447 (hp : Placed code k) (hT : Tr x v) (h : HAt x k c447 (blks (.bytes p 384 (v.rowT (v.nx ts)) :: osK v ob gp gc lp qb tp ts)) (F447 v ob gp gc lp qb tp ts p) g st) :
    Ev (fun st' ↦ ∃ ts', ts'.length = ts.length + 1 ∧ ((∃ g', HAt x k c643b (blks (osK v ob gp gc lp qb tp ts')) (F643b v ob gp gc lp qb tp ts') g' st') ∨
      (ts'.length < v.once.length ∧ ∃ g', HAt x k c455 (blks (osK v ob gp gc lp qb tp ts')) (F455 v ob gp gc lp qb tp ts') g' st'))) st := by
  have f := h.p
  have hlt := f.lt
  have hnq := hv.sizes
  have hP := (f.blk.all (v.onceO qb) (List.mem_cons_of_mem _ (mem_osK List.mem_cons_self))).1
  obtain ⟨hm, -, s, hs, he⟩ := nx_leaf hv hlt
  have hlen : (v.rowT (v.nx ts)).length = 384 := by rw [← he]; exact rowB_length hT _ (by unfold Vw.p; rw [List.getD_eq_getElem _ _ hs]; exact List.getElem_mem _)
  have h2 := h.perm (osK_perm _ hlen)
  obtain ⟨ts', hts⟩ : ∃ ts', ts' = ts ++ [(p, v.rowT (v.nx ts))] := ⟨_, rfl⟩
  have el : ts'.length = ts.length + 1 := by rw [hts]; simp
  have ht : ts'.map (·.2) = (v.once.take ts'.length).map v.rowT := by
    rw [el, List.take_add_one, List.map_append, ← f.toks, hts, List.map_append, List.getElem?_eq_getElem hlt]
    unfold Vw.nx
    rw [List.getD_eq_getElem _ _ hlt]
    rfl
  have g51 : (Sym.bin .add .W64 (.var 51) (.lit 1)).eval (c447.envAt k g st.data) = BitVec.ofNat 64 (ts.length + 1) := nv_add (gv f.g51) (nv_lit 1)
  have q := nv_eq g51 (gv (E := c447.envAt k g st.data) f.g41) (by omega) (by omega)
  refine h.at2.walk hp w447 (by exact ⟨trivial, trivial, trivial⟩) ⟨fun st1 hl ↦ .done _ ⟨ts', el, .inl ?_⟩, fun st1 hl ↦ .done _ ⟨ts', el, .inr ?_⟩, trivial⟩
  · have e1 := isT q hl.2.1.1
    rw [← hts] at h2
    refine ⟨_, h2.to hv.ok (F643b.good hv) hv.F hl e447e fun _ hs ↦ ?_⟩
    have hlo : ∀ j, j ≠ 42 → gOf s447e (c447.envAt k g st.data) j = g j := fun j hj ↦ ChunkWalk.gOf_none (by have h9 : (j == 42) = false := (by rw [beq_eq_false_iff_ne]; omega); simp [s447e, List.lookup, h9])
    exact { toLo := f.toLo.same fun j hj ↦ hlo j (by omega)
            g38 := (hlo _ (by decide)).trans f.g38, g39 := (hlo _ (by decide)).trans f.g39, g40 := (hlo _ (by decide)).trans f.g40, g41 := (hlo _ (by decide)).trans f.g41
            g42 := (show g 41 = _ from f.g41).trans (by rw [el, e1])
            toks := by rw [ht, el, e1, List.take_length]
            blk := by rw [hts]; exact header (hts ▸ h2.hp) f hlen hl.1 m447 (hts ▸ hs) }
  · have e1 := isF q hl.2.1.1
    have hlt' : ts'.length < v.once.length := by omega
    rw [← hts] at h2
    refine ⟨hlt', _, h2.to hv.ok (F455.good hv fun _ h ↦ h) hv.F hl e447 fun _ hs ↦ ?_⟩
    have hlo : ∀ j < 51, gOf s447 (c447.envAt k g st.data) j = g j := fun j hj ↦ ChunkWalk.gOf_low (N := 51) (by decide) _ hj
    exact { toLo := f.toLo.same fun j hj ↦ hlo j (by omega)
            g38 := f.g38, g39 := f.g39, g40 := f.g40, g41 := f.g41, g51 := el ▸ g51, toks := ht, lt := hlt'
            g55 := el ▸ gp8 f.g38 g51
            blk := by rw [hts]; exact header (hts ▸ h2.hp) f hlen hl.1 m447' (hts ▸ hs) }

/-- **What is known of the witness** comes to the cut. -/
theorem t643 (hT : Tr x v) (h : HAt x k c643b (blks (osK v ob gp gc lp qb tp ts)) (F643b v ob gp gc lp qb tp ts) g st) : ∃ g', HAt x k c643 (blks (osK v ob gp gc lp qb tp ts)) (F643 v ob gp gc lp qb tp ts) g' st := by
  have f := h.p
  obtain ⟨N, hN⟩ : ∃ N, N = (ProverAsm.Statement.Commit.cutNodes v.a.N (cutOf v.a.N) v.a.word).length := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3 : Nat → BitVec 64, g3 = fun j ↦ if j = 46 then v.a.b.nodes else if j = 47 then BitVec.ofNat 64 N else g j := ⟨_, rfl⟩
  have g3l : ∀ j, j ∉ [46, 47] → g3 j = g j := fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rw [hg3]; simp only [hj.1, hj.2, ite_false]
  have lo : ∀ j < 46, g3 j = g j := fun j hj ↦ g3l j (by simp; omega)
  have hF : F643 v ob gp gc lp qb tp ts g3 st.data :=
    { toLo := f.toLo.same fun j hj ↦ lo j (by omega), blk := f.blk
      g38 := (lo _ (by decide)).trans f.g38, g39 := (lo _ (by decide)).trans f.g39, g40 := (lo _ (by decide)).trans f.g40, g41 := (lo _ (by decide)).trans f.g41, g42 := (lo _ (by decide)).trans f.g42
      g46 := by rw [hg3]; rfl, g47 := by rw [hg3, hN]; rfl, toks := f.toks }
  obtain ⟨hR, hal⟩ := F643.good (k := k) hv _ _ hF h.hp
  have wd : ∀ {o n : Nat} {y : Nat}, o + 8 ≤ 176 → WordAt x.m0.dmem (v.a.w + BitVec.ofNat 64 o) 8 n → g3 y = BitVec.ofNat 64 n → ∀ i < 8,
      st.data.dmem.get? ((c643.envAt k g3 st.data).base 4 + BitVec.ofNat 64 (o + i)) = some (NativeRustcX64.Sym.byteOf ((Sym.var y).eval (c643.envAt k g3 st.data)) i) := fun {o n y} ho hw hy i hi ↦ by
    have hlt : n < 2 ^ 64 := by rw [← hw.2]; exact Open.word_lt _ _
    show st.data.dmem.get? (g3 4 + BitVec.ofNat 64 (o + i)) = some (NativeRustcX64.Sym.byteOf (g3 y) i)
    rw [lo 4 (by decide), f.g4, h.hp.read hv.ok (hv.w.2.2 _ (by show _ < 176; omega)), ← shift_add]
    rw [hw.byte hi, hy]
    unfold NativeRustcX64.Sym.byteOf
    rw [Nat.pow_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  refine ⟨g3, h.again hv.ok h.hp (fun _ _ ↦ rfl) (fun j hj ↦ lo j (by omega)) hR h.at2.pc rfl (fun q hq ↦ ?_) (fun z hz ↦ ?_) (fun q hq ↦ ?_) hal hF⟩
  · have e := h.at2.m.regs
    have hq : q ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rbx, .var 25), (.r14, .var 38), (.r9, .var 42)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine (e .rsp _ (show c643b.S.reg .rsp = some (.ptr 0 8) from rfl)).trans ?_
      show g 17 + _ = g3 17 + _
      rw [lo 17 (by decide)]
    · exact (e .rbx _ (show c643b.S.reg .rbx = some (.var 25) from rfl)).trans (lo 25 (by decide)).symm
    · exact (e .r14 _ (show c643b.S.reg .r14 = some (.var 38) from rfl)).trans (lo 38 (by decide)).symm
    · exact (e .r9 _ (show c643b.S.reg .r9 = some (.var 42) from rfl)).trans (lo 42 (by decide)).symm
  · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp w643 z hz) with h1 | h1
    · refine .inr ?_
      have h1 : z ∈ W643 := by simpa using h1
      simp only [W643, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · exact wd (o := 128) (by decide) hT.ptr (by rw [hF.g46, BitVec.ofNat_toNat, BitVec.setWidth_eq])
      · exact wd (o := 136) (by decide) hT.cnt hF.g47
    · exact .inl (wOk_kept hv h f.toGh (fun g' d ret r hr ↦ by rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> rfl)
        (fun g' d ret r hr ↦ by rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> rfl) g3l (by decide) h1)
  · have hq : q ∈ L.labs := hq
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (lo 18 (by decide)).trans f.g18
    · exact (lo 19 (by decide)).trans f.g19
    · exact (lo 20 (by decide)).trans f.g20

/-- **The loop over the sorted queries.** -/
theorem tokens_loop (hp : Placed code k) (hT : Tr x v) {Sm : Nat} (hmal : MallocSpec x.rt Sm) (hSm : Sm + 656 ≤ x.S) : ∀ (n : Nat) (ts : List (BitVec 64 × List UInt8)) (g : Nat → BitVec 64) (st : MachineState),
    v.once.length - ts.length ≤ n → HAt x k c455 (blks (osK v ob gp gc lp qb tp ts)) (F455 v ob gp gc lp qb tp ts) g st →
      Ev (fun st' ↦ (∃ ts' g', HAt x k c643b (blks (osK v ob gp gc lp qb tp ts')) (F643b v ob gp gc lp qb tp ts') g' st') ∨ Runtime.AllocAbort st') st
  | 0, ts, g, st, hn, h => by have := h.p.lt; omega
  | n + 1, ts, g, st, hn, h => by
    have hlt := h.p.lt
    have go : ∀ {b g1 st1}, HAt x k c477 (blks (osK v ob gp gc lp qb tp ts)) (F477 v ob gp gc lp qb tp ts b) g1 st1 →
        Ev (fun st' ↦ (∃ ts' g', HAt x k c643b (blks (osK v ob gp gc lp qb tp ts')) (F643b v ob gp gc lp qb tp ts') g' st') ∨ Runtime.AllocAbort st') st1 := fun {b g1 st1} h1 ↦
      (t477 hv hp hmal hSm h1).bind fun st2 ⟨new, g2, h2⟩ ↦ (t494 hv hp h2).bind fun st3 h3 ↦ by
        rcases h3 with ⟨p, g3, h3⟩ | h3
        · refine (t515 hv hp hT h3).bind fun st4 ⟨g4, h4⟩ ↦ (t447 hv hp hT h4).bind fun st5 ⟨ts', el, h5⟩ ↦ ?_
          rcases h5 with ⟨g5, h5⟩ | ⟨-, g5, h5⟩
          · exact .done _ (.inl ⟨ts', g5, h5⟩)
          · exact tokens_loop hp hT hmal hSm n ts' g5 st5 (by omega) h5
        · exact .done _ (.inr h3)
    refine (t455 hv hp h).bind fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, h1⟩ | ⟨g1, h1⟩
    · exact go h1
    · exact (find hv hp _ 0 _ g1 st1 (Nat.le_refl _) h1).bind fun st2 ⟨b, g2, h2⟩ ↦ go h2

/-- **The rows' tokens**, from the sorted queries on, or a refused allocation. -/
theorem tokens_done (hp : Placed code k) (hT : Tr x v) {Sm : Nat} (hmal : MallocSpec x.rt Sm) (hSm : Sm + 656 ≤ x.S) (h : HAt x k c385 (blks (v.onceO qb :: (v.locs lp ++ osG v ob gp gc))) (F385 v ob gp gc lp qb) g st) :
    Ev (fun st' ↦ (∃ tp ts g', HAt x k c643 (blks (listO tp v.once.length ts :: (toksO ts ++ v.onceO qb :: (v.locs lp ++ osG v ob gp gc)))) (F643 v ob gp gc lp qb tp ts) g' st') ∨ Runtime.AllocAbort st') st :=
  (t385 hv hp hmal hSm h).bind fun st1 ⟨new, g1, h1⟩ ↦ (t405 hv hp h1).bind fun st2 h2 ↦ by
    rcases h2 with ⟨tp, g2, h2⟩ | h2
    · refine (tokens_loop hv hp hT hmal hSm _ [] g2 st2 (Nat.le_refl _) h2).mono fun st3 h3 ↦ ?_
      rcases h3 with ⟨ts, g3, h3⟩ | h3
      · exact .inl ⟨tp, ts, t643 hv hT h3⟩
      · exact .inr h3
    · exact .done _ (.inr h2)

end

end

#guard_axioms tokens_done

end ProverX64V3Clmul.Whir.LigeroOpen
