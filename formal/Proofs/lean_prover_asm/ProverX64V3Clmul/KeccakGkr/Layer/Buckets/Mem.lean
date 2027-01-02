module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Zx
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Ctx
public import ProverX64V3Clmul.Hints.Find.Steps
public import ProverAsm.Witness.X64.Transpose.Stage
public import ProverAsm.Runtime.X64.CallR
import ProverAsm.Heavy

/-!
# `pack_products_buckets`' claim closure: its memory, and its walks (x86-64)

The body works in four places (`Lay`): its frame, `10752` bytes from the 32-aligned RSP, and the slot's three blocks. `Geo` is where they lie, and that the claim may
access them. `Live`: the memory of the body, equal to the one at its start off the four places and the callees' stack (`Loc`). `Chg lim d d'`: between `d` and `d'` only
the ranges `lim` of the places changed.

A walk starts from a `Tp`: region `0` the frame from RSP, then regions `Rk` (a part of a place, or a fixed region that is only read), then constants `.LCPI231_<n>`.
`Tp.go` runs it. Of a leaf (`Lf`): `Lf.chg` is what it changed, `Lf.w` a word that it leaves.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Witness.X64.Lanes (Tpl align_bound)
open ProverAsm.Witness.X64.Transpose (tableWords mem_tableWords chunk_getElem chunk_length_le byteOf_ofBytes regionsOk_self)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (lim_at)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverX64V3Clmul.Hints.FindProof (load_eq_wordOf)
open ProverAsm.Runtime.X64 (Conf)

@[expose] public section

/-- **Where the body works**: its frame's base (RSP), the payloads', rows' and sums' blocks. -/
structure Lay where
  F : BitVec 64
  pl : BitVec 64
  rows : BitVec 64
  sums : BitVec 64

/-- The frame's bytes. -/
abbrev frB : Nat := 10752

/-- Place `i`'s address: the frame, the payloads, the rows, the sums. -/
def Lay.a (L : Lay) : Nat → BitVec 64
  | 0 => L.F
  | 1 => L.pl
  | 2 => L.rows
  | _ => L.sums

/-- Place `i`'s bytes. -/
def sz : Nat → Nat
  | 0 => frB
  | 1 => plBytes
  | 2 => rowsBytes
  | _ => sumsBytes

/-- Byte `q` is one of `[lo, hi)` of place `i`. -/
def Lay.In (L : Lay) (i lo hi : Nat) (q : BitVec 64) : Prop := (L.a i).toNat + lo ≤ q.toNat ∧ q.toNat < (L.a i).toNat + hi

/-- The callees' stack, `S'` bytes, and their return address, below the frame. -/
def Lay.Low (L : Lay) (S' : Nat) (q : BitVec 64) : Prop := L.F.toNat - 8 - S' ≤ q.toNat ∧ q.toNat < L.F.toNat

/-- The bytes that the body may change. -/
def Lay.Loc (L : Lay) (S' : Nat) (q : BitVec 64) : Prop := L.Low S' q ∨ ∃ i < 4, L.In i 0 (sz i) q

/-- The word at byte `o` of place `i`. -/
def Lay.w (L : Lay) (d : DataMem) (i o : Nat) : BitVec 64 := wordAt d (L.a i + BitVec.ofNat 64 o)

/-- **The places lie apart**, mapped addresses that the claim's steps `C` may read and write; the frame's base is `32`-aligned, the payloads' `16`-aligned. -/
structure Geo [Host] (L : Lay) (S' : Nat) (C : Conf) : Prop where
  al : L.F.toNat % 32 = 0
  lo : S' + 8 ≤ L.F.toNat
  nw : ∀ i < 4, (L.a i).toNat + sz i ≤ 2 ^ 64
  top : L.F.toNat + frB + 64 ≤ 2 ^ 64
  off : ∀ i, 0 < i → i < 4 → (L.a i).toNat + sz i ≤ L.F.toNat - 8 - S' ∨ L.F.toNat + frB ≤ (L.a i).toNat
  apart : ∀ i < 4, ∀ j < 4, i ≠ j → (L.a i).toNat + sz i ≤ (L.a j).toNat ∨ (L.a j).toNat + sz j ≤ (L.a i).toNat
  plAl : L.pl.toNat % 16 = 0
  acc : ∀ q, L.Loc S' q → C.Rd q ∧ C.Wr q

/-- A region that the body only reads, mapped in `d0`. -/
structure Rg [Host] (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (a : BitVec 64) (n : Nat) : Prop where
  pos : 0 < n
  nw : NoWrap a n
  rd : ∀ i < n, C.Rd (a + BitVec.ofNat 64 i) ∧ ¬ L.Loc S' (a + BitVec.ofNat 64 i) ∧ (d0.get? (a + BitVec.ofNat 64 i)).isSome

/-- **The body's memory**, from `d0`: its places are mapped, the rest as in `d0`. -/
structure Live (L : Lay) (S' : Nat) (d0 d : DataMem) : Prop where
  map : ∀ q, L.Loc S' q → (d.get? q).isSome
  fix : ∀ q, ¬ L.Loc S' q → d.get? q = d0.get? q

/-- **Only the ranges `lim` of the places, and the callees' stack, differ** between `d` and `d'`. -/
def Chg (L : Lay) (S' : Nat) (lim : List (Nat × Nat × Nat)) (d d' : DataMem) : Prop :=
  ∀ q, ¬ L.Low S' q → (∀ p ∈ lim, ¬ L.In p.1 p.2.1 p.2.2 q) → d'.get? q = d.get? q

/-- The ranges are within their places. -/
def LimOk (lim : List (Nat × Nat × Nat)) : Prop := ∀ p ∈ lim, p.1 < 4 ∧ p.2.2 ≤ sz p.1

/-- A walk's region: `n` bytes at `o` of place `i`, or a fixed region that it only reads. -/
inductive Rk
  | pl (i o n : Nat)
  | fx (a : BitVec 64) (n : Nat)

def Rk.reg (L : Lay) : Rk → BitVec 64 × Nat
  | .pl i o n => (L.a i + BitVec.ofNat 64 o, n)
  | .fx a n => (a, n)

def Rk.Ok [Host] (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) : Rk → Prop
  | .pl i o n => i < 4 ∧ 0 < n ∧ o + n ≤ sz i
  | .fx a n => Rg L S' C d0 a n

/-- Two regions of places do not meet. -/
def Rk.Off : Rk → Rk → Prop
  | .pl i o n, .pl i' o' n' => i ≠ i' ∨ o + n ≤ o' ∨ o' + n' ≤ o
  | _, _ => True

/-- The register `r` as the machine has it. -/
def vat (r : RegMm) : RegMm × List Sym := (r, (List.range 8).map (.vreg r))

/-- **A walk's start**: the frame's first `f0` bytes, regions of `sz` bytes, those of `ro` only read, the constants `ns`; the registers, aliases and bounds; the
known words `kw`, each by its region and offset; the vector registers `vr`, as they are. -/
structure Tp where
  f0 : Nat
  sz : List Nat := []
  ro : List Nat := []
  ns : List Nat := []
  regs : List (Reg64 × Sym) := []
  aliases : List (Sym × Nat × Int) := []
  bounds : List (Sym × Nat) := []
  kw : List (Nat × Nat × Nat) := []
  vr : List RegMm := []

/-- The constants with their regions. -/
def Tp.cs (T : Tp) : List (Nat × Nat) := T.ns.zipIdx (1 + T.sz.length)

def Tp.tpl (T : Tp) : Tpl where
  sizes := T.f0 :: (T.sz ++ T.ns.map fun n ↦ (lcpiBytes n).length)
  ro := T.ro ++ List.range' (1 + T.sz.length) T.ns.length
  regs := (.rsp, .ptr 0 0) :: T.regs
  labels := T.cs.map fun p ↦ (lcpi p.1, p.2)
  bounds := alignFact 0 32 :: alignFact 0 16 :: (T.bounds ++ T.cs.filterMap fun p ↦ if lcpiAl p.1 then some (alignFact p.2 (lcpiBytes p.1).length) else none)
  aliases := T.aliases
  known := (T.kw.map fun p ↦ ⟨p.1, p.2.1, 8, .lit p.2.2⟩) ++ T.cs.flatMap fun p ↦ tableWords p.2 (lcpiBytes p.1)
  vregs := T.vr.map vat

/-- The walk's regions. -/
def Tp.rks [Kraken.Labels] (T : Tp) (rs : List Rk) : List Rk := .pl 0 0 T.f0 :: (rs ++ T.ns.map fun n ↦ .fx (addrOf (lcpi n)) (lcpiBytes n).length)

def Tp.env [Kraken.Labels] (T : Tp) (L : Lay) (rs : List Rk) (m : MachineData) (ret : BitVec 64 := 0) : Env :=
  T.tpl.env m ((T.rks rs).map (Rk.reg L)) (fun _ ↦ 0) ret

/-- **A leaf of a walk** from `m`. -/
structure Lf [Host] (k : Nat) (T : Tp) (L : Lay) (rs : List Rk) (ret : BitVec 64) (m : MachineData) (lf : Leaf) (st : MachineState) : Prop where
  hm : Match (T.env L rs m ret) lf.S st.data
  conds : CondsOk (T.env L rs m ret) lf.conds
  ok : lf.stop.Ok (T.env L rs m ret) k st
  df : st.data.df = m.df
  wf : (T.env L rs m ret).WFRo
  lt : ∀ i o n, Rk.pl i o n ∈ T.rks rs → (L.a i).toNat + o < 2 ^ 64

/-- What a walk's start asks of its regions. -/
structure Tp.Ok [Host] (T : Tp) (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (rs : List Rk) : Prop where
  ok : ∀ r ∈ rs, r.Ok L S' C d0
  size : rs.map (fun r ↦ (r.reg L).2) = T.sz
  off : (.pl 0 0 T.f0 :: rs).Pairwise Rk.Off
  ro : ∀ i a n, rs[i]? = some (.fx a n) → i + 1 ∈ T.ro
  f0 : 0 < T.f0 ∧ T.f0 ≤ frB

/-- The constants in the body's memory. -/
def ConstsIn [Host] (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) : Prop :=
  PartConstsAt d0 ∧ ∀ n ∈ lcpiNs, Rg L S' C d0 (addrOf (lcpi n)) (lcpiBytes n).length

end

public section

/-! ## The places -/

section
variable {L : Lay} {S' : Nat} {d0 d d' d'' : DataMem} {lim lim' : List (Nat × Nat × Nat)}

theorem Chg.trans (h : Chg L S' lim d d') (h' : Chg L S' lim' d' d'') : Chg L S' (lim ++ lim') d d'' := fun q hq hl ↦
  (h' q hq fun p hp ↦ hl p (List.mem_append_right _ hp)).trans (h q hq fun p hp ↦ hl p (List.mem_append_left _ hp))

/-- Each range of `lim` is within one of `lim'`. -/
theorem Chg.mono (h : Chg L S' lim d d') (hl : ∀ p ∈ lim, ∃ p' ∈ lim', p'.1 = p.1 ∧ p'.2.1 ≤ p.2.1 ∧ p.2.2 ≤ p'.2.2) : Chg L S' lim' d d' := fun q hq hn ↦
  h q hq fun p hp hi ↦ by
    obtain ⟨p', hp', e, h1, h2⟩ := hl p hp
    refine hn p' hp' ?_
    unfold Lay.In at hi ⊢
    rw [e]
    omega

/-- Two changes in the same ranges. -/
theorem Chg.join (h : Chg L S' lim d d') (h' : Chg L S' lim d' d'') : Chg L S' lim d d'' := fun q hq hl ↦ (h' q hq hl).trans (h q hq hl)

theorem Chg.refl : Chg L S' [] d d := fun _ _ _ ↦ rfl

theorem Live.step (h : Live L S' d0 d) (hk : Kept d d') (hc : Chg L S' lim d d') (hl : LimOk lim) : Live L S' d0 d' :=
  ⟨fun q hq ↦ hk q (h.map q hq), fun q hq ↦ (hc q (fun h ↦ hq (.inl h)) fun p hp hi ↦ hq (.inr ⟨p.1, (hl p hp).1, by
    have := (hl p hp).2
    unfold Lay.In at hi ⊢
    omega⟩)).trans (h.fix q hq)⟩

theorem w_toNat {a : BitVec 64} {o n : Nat} (h : a.toNat + n ≤ 2 ^ 64) (ho : o < n) : (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
  Sym.toNat_add_ofNat _ _ (by omega)

end

section
variable [Host] {C : Conf} {L : Lay} {S' : Nat} {d0 d d' : DataMem} {lim : List (Nat × Nat × Nat)}

theorem Geo.addr (hg : Geo L S' C) {i o : Nat} (hi : i < 4) (ho : o < sz i) : (L.a i + BitVec.ofNat 64 o).toNat = (L.a i).toNat + o :=
  w_toNat (hg.nw i hi) ho

/-- **A byte of a place outside the ranges is kept.** -/
theorem Geo.byte (hg : Geo L S' C) (h : Chg L S' lim d d') {i o : Nat} (hi : i < 4) (ho : o < sz i)
    (hl : ∀ p ∈ lim, p.1 < 4 ∧ p.2.2 ≤ sz p.1 ∧ (p.1 = i → p.2.2 ≤ o ∨ o < p.2.1)) :
    d'.get? (L.a i + BitVec.ofNat 64 o) = d.get? (L.a i + BitVec.ofNat 64 o) := by
  have e := hg.addr hi ho
  refine h _ (fun hlow ↦ ?_) fun p hp hin ↦ ?_
  · unfold Lay.Low at hlow
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · change _ ∧ _ < (L.a 0).toNat at hlow
      omega
    · have := hg.off i h0 hi
      omega
  · obtain ⟨h1, h2, h3⟩ := hl p hp
    unfold Lay.In at hin
    by_cases hpi : p.1 = i
    · rw [hpi] at hin
      have := h3 hpi
      omega
    · have := hg.apart p.1 h1 i hi hpi
      omega

/-- **A word of a place outside the ranges is kept.** -/
theorem Geo.w (hg : Geo L S' C) (h : Chg L S' lim d d') {i o : Nat} (hi : i < 4) (ho : o + 8 ≤ sz i)
    (hl : ∀ p ∈ lim, p.1 < 4 ∧ p.2.2 ≤ sz p.1 ∧ (p.1 = i → p.2.2 ≤ o ∨ o + 8 ≤ p.2.1)) : L.w d' i o = L.w d i o := by
  unfold Lay.w wordAt
  rw [wordOf_congr fun j hj ↦ ?_]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine hg.byte h hi (by omega) fun p hp ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hl p hp
  exact ⟨h1, h2, fun e ↦ by have := h3 e; omega⟩

theorem Geo.loc (hg : Geo L S' C) {i o : Nat} (hi : i < 4) (ho : o < sz i) : L.Loc S' (L.a i + BitVec.ofNat 64 o) :=
  .inr ⟨i, hi, by unfold Lay.In; rw [hg.addr hi ho]; omega⟩

theorem Rg.fix {a : BitVec 64} {n : Nat} (h : Rg L S' C d0 a n) (hl : Live L S' d0 d) {i : Nat} (hi : i < n) :
    d.get? (a + BitVec.ofNat 64 i) = d0.get? (a + BitVec.ofNat 64 i) := hl.fix _ (h.rd i hi).2.1

/-- A number that a fixed region holds. -/
theorem Rg.num {a : BitVec 64} {n o s v : Nat} (h : Rg L S' C d0 a n) (hl : Live L S' d0 d) (ho : o + s ≤ n) (hw : WordAt d0 (a + BitVec.ofNat 64 o) s v) :
    wordOf d (a + BitVec.ofNat 64 o) s = v := by
  rw [wordOf_congr (d' := d0) fun j hj ↦ ?_]
  · exact hw.2
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.fix hl (by omega)

/-- A number that a fixed region holds, as at the start. -/
theorem Rg.wo {a : BitVec 64} {n o s : Nat} (h : Rg L S' C d0 a n) (hl : Live L S' d0 d) (ho : o + s ≤ n) :
    wordOf d (a + BitVec.ofNat 64 o) s = wordOf d0 (a + BitVec.ofNat 64 o) s :=
  wordOf_congr fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.fix hl (by omega)

/-- A word that a fixed region holds. -/
theorem Rg.wd {a : BitVec 64} {n o : Nat} (h : Rg L S' C d0 a n) (hl : Live L S' d0 d) (ho : o + 8 ≤ n) :
    wordAt d (a + BitVec.ofNat 64 o) = wordAt d0 (a + BitVec.ofNat 64 o) := by
  unfold wordAt
  rw [wordOf_congr (d' := d0) fun j hj ↦ ?_]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.fix hl (by omega)

/-- A part of a fixed region. -/
theorem Rg.sub {a : BitVec 64} {n o m : Nat} (h : Rg L S' C d0 a n) (hm : 0 < m) (ho : o + m ≤ n) : Rg L S' C d0 (a + BitVec.ofNat 64 o) m where
  pos := hm
  nw := by
    have := h.nw
    show _ + m ≤ _
    unfold NoWrap at this
    rw [w_toNat this (by omega)]
    omega
  rd i hi := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.rd _ (by omega)

/-! ## A walk's regions -/

theorem Rk.Ok.wf (hg : Geo L S' C) (hl : Live L S' d0 d) {r : Rk} (h : r.Ok L S' C d0) :
    Mapped d (r.reg L).1 (r.reg L).2 ∧ NoWrap (r.reg L).1 (r.reg L).2 ∧ ∀ i < (r.reg L).2, C.Rd ((r.reg L).1 + BitVec.ofNat 64 i) := by
  cases r with
  | pl i o n =>
    obtain ⟨h1, h2, h3⟩ := h
    have hloc : ∀ j < n, L.Loc S' (L.a i + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hg.loc h1 (by omega)
    refine ⟨fun j hj ↦ hl.map _ (hloc j hj), ?_, fun j hj ↦ (hg.acc _ (hloc j hj)).1⟩
    show (L.a i + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    have := hg.nw i h1
    rw [hg.addr h1 (by omega)]
    omega
  | fx a n => exact ⟨fun j hj ↦ by show (d.get? (a + _)).isSome; rw [h.fix hl hj]; exact (h.rd j hj).2.2, h.nw, fun j hj ↦ (h.rd j hj).1⟩

theorem Rk.apart (hg : Geo L S' C) {i o n : Nat} (h : (Rk.pl i o n).Ok L S' C d0) {r : Rk} (hr : r.Ok L S' C d0) (ho : (Rk.pl i o n).Off r) :
    Apart (L.a i + BitVec.ofNat 64 o) n (r.reg L).1 (r.reg L).2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e := hg.addr h1 (o := o) (by omega)
  cases r with
  | pl i' o' n' =>
    obtain ⟨h1', h2', h3'⟩ := hr
    show _ ∨ _
    rw [show (Rk.reg L (.pl i' o' n')).1 = L.a i' + BitVec.ofNat 64 o' from rfl, e, hg.addr h1' (o := o') (by omega)]
    show _ + n ≤ _ ∨ _ + n' ≤ _
    by_cases hii : i = i'
    · subst hii
      have := ho.resolve_left (fun h ↦ h rfl)
      omega
    · have := hg.apart i h1 i' h1' hii
      omega
  | fx a m =>
    refine Classical.byContradiction fun hn ↦ ?_
    have hnw := hg.nw i h1
    have hrnw : a.toNat + m ≤ 2 ^ 64 := hr.nw
    have hpos : 0 < m := hr.pos
    unfold Apart at hn
    rw [e] at hn
    change ¬ (_ ∨ a.toNat + m ≤ _) at hn
    change ¬ (_ + n ≤ a.toNat ∨ _) at hn
    let x : Nat := max ((L.a i).toNat + o) a.toNat
    have hx : a.toNat ≤ x ∧ x < a.toNat + m ∧ (L.a i).toNat + o ≤ x ∧ x < (L.a i).toNat + o + n := by omega
    refine (hr.rd (x - a.toNat) (by omega)).2.1 (.inr ⟨i, h1, ?_⟩)
    unfold Lay.In
    rw [w_toNat hrnw (by omega)]
    omega

omit [Host] in
theorem off_symm {r r' : Rk} (h : r.Off r') : r'.Off r := by
  cases r <;> cases r' <;> simp only [Rk.Off] at h ⊢
  omega

variable {T : Tp} {rs : List Rk}

theorem Tp.Ok.rksOk (hT : T.Ok L S' C d0 rs) (hc : ConstsIn L S' C d0) (hns : ∀ n ∈ T.ns, n ∈ lcpiNs) : ∀ r ∈ T.rks rs, r.Ok L S' C d0 := fun r hr ↦ by
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨by decide, hT.f0.1, by show 0 + T.f0 ≤ frB; have := hT.f0.2; omega⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact hT.ok r hr
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hr
      exact hc.2 n (hns n hn)

theorem Tp.Ok.pl_off (hT : T.Ok L S' C d0 rs) {r r' : Nat} (hne : r ≠ r') {x y : Rk} (h1 : (T.rks rs)[r]? = some x) (h2 : (T.rks rs)[r']? = some y) : x.Off y := by
  have hp : (T.rks rs).Pairwise Rk.Off := by
    show ((Rk.pl 0 0 T.f0 :: rs) ++ _).Pairwise _
    refine List.pairwise_append.2 ⟨hT.off, ?_, fun a _ b hb ↦ ?_⟩
    · refine List.pairwise_map.2 (List.pairwise_of_forall fun _ _ ↦ trivial)
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hb
      cases a <;> trivial
  obtain ⟨g1, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨g2, rfl⟩ := List.getElem?_eq_some_iff.1 h2
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact List.pairwise_iff_getElem.1 hp r r' g1 g2 h
  · exact off_symm (List.pairwise_iff_getElem.1 hp r' r g2 g1 h)

/-- A region that is not only read is a part of a place. -/
theorem Tp.Ok.isPl (hT : T.Ok L S' C d0 rs) {r : Nat} (hr : r ∉ T.tpl.ro) {x : Rk} (h : (T.rks rs)[r]? = some x) : ∃ i o n, x = .pl i o n := by
  cases x with
  | pl i o n => exact ⟨i, o, n, rfl⟩
  | fx a n =>
    refine absurd ?_ hr
    cases r with
    | zero => cases h
    | succ r =>
      have h : (rs ++ _)[r]? = _ := h
      have hlen : T.sz.length = rs.length := by rw [← hT.size, List.length_map]
      show _ ∈ T.ro ++ _
      by_cases hlt : r < rs.length
      · rw [List.getElem?_append_left hlt] at h
        exact List.mem_append_left _ (hT.ro r a n h)
      · rw [List.getElem?_append_right (by omega)] at h
        have := (List.getElem?_eq_some_iff.1 h).1
        rw [List.length_map] at this
        refine List.mem_append_right _ (List.mem_range'_1.2 ?_)
        omega

theorem Tp.Ok.wf (hg : Geo L S' C) {m : MachineData} (hl : Live L S' d0 m.dmem) (hc : ConstsIn L S' C d0) (hns : ∀ n ∈ T.ns, n ∈ lcpiNs) (hT : T.Ok L S' C d0 rs)
    {ret : BitVec 64} : (T.env L rs m ret).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) fun r r' b b' n n' hro hne hb hb' ↦ ?_
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
    have := (hT.rksOk hc hns r hr).wf hg hl
    exact ⟨this.1, this.2.1⟩
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hb hb'
    obtain ⟨x, hx, ex⟩ := hb
    obtain ⟨y, hy, ey⟩ := hb'
    obtain ⟨i, o, s, rfl⟩ := hT.isPl hro hx
    have := Rk.apart hg (hT.rksOk hc hns _ (List.mem_of_getElem? hx)) (hT.rksOk hc hns _ (List.mem_of_getElem? hy)) (hT.pl_off hne hx hy)
    rw [ey] at this
    cases ex
    exact this

theorem Tp.Ok.envIn (hg : Geo L S' C) {m : MachineData} (hl : Live L S' d0 m.dmem) (hc : ConstsIn L S' C d0) (hns : ∀ n ∈ T.ns, n ∈ lcpiNs)
    (hT : T.Ok L S' C d0 rs) {ret : BitVec 64} : EnvIn C.Rd C.Wr (T.env L rs m ret) := fun r b n hb i hi ↦ by
  replace hb : ((T.rks rs).map (Rk.reg L))[r]? = some (b, n) := hb
  rw [List.getElem?_map, Option.map_eq_some_iff] at hb
  obtain ⟨x, hx, ex⟩ := hb
  have hok := hT.rksOk hc hns _ (List.mem_of_getElem? hx)
  have h1 := (hok.wf hg hl).2.2
  rw [ex] at h1
  refine ⟨h1 i hi, fun hro ↦ ?_⟩
  obtain ⟨j, o, s, rfl⟩ := hT.isPl hro hx
  obtain rfl : L.a j + BitVec.ofNat 64 o = b := congrArg Prod.fst ex
  obtain rfl : s = n := congrArg Prod.snd ex
  obtain ⟨g1, g2, g3⟩ := hok
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hg.acc _ (hg.loc (o := o + i) g1 (by omega))).2

end

/-! ## A walk -/

section
variable [Host] {code : List Directive} {C : Conf} {L : Lay} {S' k : Nat} {d0 : DataMem} {T : Tp} {rs : List Rk} {ret : BitVec 64}

omit [Host] in
theorem env_base [Kraken.Labels] {m : MachineData} {r : Nat} {x : Rk} (h : (T.rks rs)[r]? = some x) : (T.env L rs m ret).base r = (x.reg L).1 :=
  Env.base_eq (n := (x.reg L).2) (by show ((T.rks rs).map (Rk.reg L))[r]? = _; rw [List.getElem?_map, h]; rfl)

omit [Host] in
/-- A load of a walk, as the number in memory. -/
theorem env_load [Kraken.Labels] {m : MachineData} {r o n : Nat} {x : Rk} (h : (T.rks rs)[r]? = some x) :
    (Sym.load r o n).eval (T.env L rs m ret) = BitVec.ofNat 64 (wordOf m.dmem ((x.reg L).1 + BitVec.ofNat 64 o) n) := by
  rw [Sym.eval, load_eq_wordOf, env_base h]
  rfl

omit [Host] in
/-- A load from a place. -/
theorem env_w [Kraken.Labels] {m : MachineData} {r o i u n : Nat} (h : (T.rks rs)[r]? = some (.pl i o n)) :
    (Sym.load r u 8).eval (T.env L rs m ret) = L.w m.dmem i (o + u) := by
  rw [env_load h, Lay.w, wordAt, Rk.reg, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- A mapped word, as `word` and as `wordAt`. -/
theorem word_eq {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : word d a = wordAt d a := by
  unfold word wordAt
  rw [loadInt_of_get? d a 8 (fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun u hu ↦ ?_, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast,
    ProverX64V3Clmul.Pool.natOfBytes_map_range]
  · rfl
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h u hu)
    rw [hb, Option.getD_some]

/-- **A walk of the body.** -/
theorem Tp.go (hg : Geo L S' C) (hc : ConstsIn L S' C d0) (hp : Placed code k) {st : MachineState} (hl : Live L S' d0 st.data.dmem) (hT : T.Ok L S' C d0 rs)
    (hns : ∀ n ∈ T.ns, n ∈ lcpiNs) (hrsp : rspOf st.data = L.F) (hregs : ∀ p ∈ T.regs, reg st.data p.1 = p.2.eval (T.env L rs st.data ret))
    (hal : ∀ p ∈ T.aliases, p.1.eval (T.env L rs st.data ret) = (T.env L rs st.data ret).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hb : ∀ p ∈ T.bounds, (p.1.eval (T.env L rs st.data ret)).toNat < p.2)
    (hkw : ∀ p ∈ T.kw, ∃ i o n, (T.rks rs)[p.1]? = some (.pl i o n) ∧ p.2.1 + 8 ≤ n ∧ L.w st.data.dmem i (o + p.2.1) = BitVec.ofNat 64 p.2.2) {jt : List (Nat × Nat)} {cuts : List Nat} {n i : Nat} {lv : List Leaf}
    (hw : runZ code jt cuts n i T.tpl.S = some lv) (hret : ∀ lf ∈ lv, lf.stop.RetOk (T.env L rs st.data ret) k) (hpc : st.pc = Host.addrOf (k + i))
    {P : MachineState → Prop} (cont : ∀ lf ∈ lv, ∀ st', Lf k T L rs ret st.data lf st' → Eventually C.tr P st') : Eventually C.tr P st := by
  have hwf := hT.wf hg hl hc hns (ret := ret)
  have hlen : T.sz.length = rs.length := by rw [← hT.size, List.length_map]
  have hcs : ∀ p ∈ T.cs, p.1 ∈ lcpiNs ∧ (T.rks rs)[p.2]? = some (.fx (addrOf (lcpi p.1)) (lcpiBytes p.1).length) := fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hp
    refine ⟨hns _ (h3 ▸ List.getElem_mem _), ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, p.2 = j + 1 := ⟨p.2 - 1, by omega⟩
    rw [hj]
    show (rs ++ _)[j]? = _
    rw [List.getElem?_append_right (by omega), List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    have e : j - rs.length = p.2 - (1 + T.sz.length) := by omega
    have e' : T.ns[j - rs.length]'(by omega) = p.1 := by rw [h3]; congr 1
    rw [e']
  have hmatch : Match (T.env L rs st.data ret) T.tpl.S st.data := by
    refine Tpl.match_of ?_ (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) hal (fun w hw j hj ↦ ?_) fun p hp j hj ↦ ?_
    · have := regionsOk_self ((T.rks rs).map (Rk.reg L))
      refine Eq.mp (congrArg (RegionsOk · _) ?_) this
      rw [List.map_map]
      show _ :: List.map _ (rs ++ _) = _
      rw [List.map_append]
      show _ = T.f0 :: (T.sz ++ _)
      rw [← hT.size, List.map_map]
      rfl
    · rcases List.mem_cons.1 hp with rfl | hp
      · show rspOf st.data = (T.env L rs st.data ret).base 0 + BitVec.ofInt 64 0
        rw [env_base (x := .pl 0 0 T.f0) rfl, hrsp]
        show L.F = L.F + 0#64 + 0#64
        simp
      · exact hregs p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact env_base (hcs q hq).2
    · have h0 : (T.env L rs st.data ret).base 0 = L.F := by rw [env_base (x := .pl 0 0 T.f0) rfl]; show L.F + 0#64 = _; simp
      have hal := hg.al
      rcases List.mem_cons.1 hp with rfl | hp
      · exact align_bound (r := 0) (k := 5) (by decide) (by show ((T.env L rs st.data ret).base 0).toNat % _ = 0; rw [h0]; exact hal)
      rcases List.mem_cons.1 hp with rfl | hp
      · exact align_bound (r := 0) (k := 4) (by decide) (by show ((T.env L rs st.data ret).base 0).toNat % _ = 0; rw [h0]; show _ % 16 = 0; omega)
      rcases List.mem_append.1 hp with hp | hp
      · exact hb p hp
      · obtain ⟨q, hq, he⟩ := List.mem_filterMap.1 hp
        split at he
        · rename_i hal
          cases he
          obtain ⟨h1, h2⟩ := hcs q hq
          have h3 := (hc.1 q.1 h1).2.2 hal
          have h4 : (lcpiBytes q.1).length = 16 ∨ (lcpiBytes q.1).length = 32 := by
            unfold lcpiAl at hal
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hal
            exact hal.2
          rcases h4 with h4 | h4 <;> rw [h4] at h3 ⊢
          · refine align_bound (r := q.2) (k := 4) (by decide) ?_
            show ((T.env L rs st.data ret).base q.2).toNat % _ = 0
            rw [env_base h2]
            exact h3
          · refine align_bound (r := q.2) (k := 5) (by decide) ?_
            show ((T.env L rs st.data ret).base q.2).toNat % _ = 0
            rw [env_base h2]
            exact h3
        · cases he
    · rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
        obtain ⟨i, o, n, h0, h1, h2⟩ := hkw p hp
        obtain ⟨g1, g2, g3⟩ := hT.rksOk hc hns _ (List.mem_of_getElem? h0)
        show st.data.dmem.get? ((T.env L rs st.data ret).base p.1 + BitVec.ofNat 64 (p.2.1 + j)) = some (byteOf (BitVec.ofNat 64 p.2.2) j)
        have hj : j < 8 := hj
        have hmap : Mapped st.data.dmem (L.a i + BitVec.ofNat 64 (o + p.2.1)) 8 := fun u hu ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hl.map _ (hg.loc g1 (by omega))
        rw [env_base h0, ← h2]
        show st.data.dmem.get? (L.a i + BitVec.ofNat 64 o + _) = _
        rw [show L.a i + BitVec.ofNat 64 o + BitVec.ofNat 64 (p.2.1 + j) = L.a i + BitVec.ofNat 64 (o + p.2.1) + BitVec.ofNat 64 j by
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
        rw [get?_of_word hmap hj, word_eq hmap]
        rfl
      · obtain ⟨q, hq, hw⟩ := List.mem_flatMap.1 hw
        obtain ⟨u, rfl⟩ := mem_tableWords hw
        obtain ⟨h1, h2⟩ := hcs q hq
        show st.data.dmem.get? ((T.env L rs st.data ret).base q.2 + BitVec.ofNat 64 (8 * u + j)) = some (byteOf (BitVec.ofNat 64 (Nat.ofBytes _)) j)
        have hj : j < (ProverAsm.Witness.X64.Transpose.chunk (lcpiBytes q.1) u).length := hj
        have hlt : 8 * u + j < (lcpiBytes q.1).length := by
          simp only [ProverAsm.Witness.X64.Transpose.chunk, List.length_take, List.length_drop] at hj
          omega
        rw [env_base h2, byteOf_ofBytes (chunk_length_le _ _) hj, chunk_getElem hj]
        show st.data.dmem.get? (addrOf (lcpi q.1) + _) = _
        rw [(hc.2 q.1 h1).fix hl hlt]
        exact (hc.1 q.1 h1).1 _ hlt
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      have h8 : j < 8 := by
        have : 64 * j < 512 := hj
        omega
      show _ = (vlaneAt ((List.range 8).map (.vreg r)) j).eval _
      unfold vlaneAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h8]
      rfl
  refine eventually_trans _ _ _ _ (runZ_dfR hp C.lift hwf (hT.envIn hg hl hc hns) n hw hret hpc hmatch) fun st' ⟨lf, hlf, ⟨h1, h2, h3⟩, h4⟩ ↦
    cont lf hlf st' ⟨h1, h2, h3, h4, hwf, fun i o n hin ↦ by
      obtain ⟨g1, g2, g3⟩ := hT.rksOk hc hns _ hin
      have := hg.nw i g1
      omega⟩

variable {m : MachineData} {lf : Leaf} {st : MachineState} (h : Lf k T L rs ret m lf st)
include h

theorem Lf.reg {r : Reg64} {v : Sym} (hr : lf.S.reg r = some v) : reg st.data r = v.eval (T.env L rs m ret) := h.hm.regs r v hr

theorem Lf.rsp (hr : lf.S.reg .rsp = some (.ptr 0 0)) : rspOf st.data = L.F := by
  refine (h.reg hr).trans ?_
  show (T.env L rs m ret).base 0 + BitVec.ofInt 64 0 = _
  rw [env_base (x := .pl 0 0 T.f0) rfl]
  show L.F + 0#64 + 0#64 = L.F
  simp

theorem Lf.lane {r : RegMm} {ls : List Sym} (hr : lf.S.vreg r = some ls) {j : Nat} (hj : j < 8) :
    lane64 (st.data.zmms.get512 r) j = (vlaneAt ls j).eval (T.env L rs m ret) := h.hm.vregs r ls hr j (show 64 * j < 512 by omega)

/-- **What a walk changed.** -/
theorem Lf.chg {lim lim' : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hl : ∀ p ∈ lim, ∃ i o n, (T.rks rs)[p.1]? = some (.pl i o n) ∧ ∃ p' ∈ lim', p'.1 = i ∧ p'.2.1 ≤ o + p.2.1 ∧ o + p.2.2 ≤ p'.2.2) :
    Chg L S' lim' m.dmem st.data.dmem :=
  fun q _ hq ↦ h.hm.sameOutside_within h.wf hw q fun ⟨p, hp, b, s, hb, h1, h2⟩ ↦ by
    obtain ⟨i, o, n, hr, p', hin, e1, e2, e3⟩ := hl p hp
    have ho := h.lt i o n (List.mem_of_getElem? hr)
    have hb : ((T.rks rs).map (Rk.reg L))[p.1]? = some (b, s) := hb
    rw [List.getElem?_map, hr] at hb
    cases hb
    refine hq p' hin ?_
    rw [w_toNat (n := 2 ^ 64 - (L.a i).toNat) (by have := (L.a i).isLt; omega) (by omega)] at h1 h2
    unfold Lay.In
    rw [e1]
    omega

theorem Lf.kept : Kept m.dmem st.data.dmem := h.hm.kept_ro h.wf

/-- **A number that a walk leaves** in region `r`. -/
theorem Lf.num {r u n : Nat} {x : Rk} (hr : (T.rks rs)[r]? = some x) (hu : u + n ≤ (x.reg L).2) (hn : n ≤ 8) :
    wordOf st.data.dmem ((x.reg L).1 + BitVec.ofNat 64 u) n = ((loadSym lf.S.mem r u n).eval (T.env L rs m ret)).toNat := by
  rcases hx : x.reg L with ⟨b, s⟩
  rw [hx] at hu
  have hb : (T.env L rs m ret).regions[r]? = some (b, s) := by
    show ((T.rks rs).map (Rk.reg L))[r]? = _
    rw [List.getElem?_map, hr, ← hx]
    rfl
  have h1 := (h.hm.loadSym_ro h.wf hb hu hn).1
  have h2 : Mapped st.data.dmem (b + BitVec.ofNat 64 u) n := fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.kept _ (h.wf.mapped r _ _ hb (u + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj u) hu))
  rw [loadInt_of_get? st.data.dmem _ n (fun i ↦ (st.data.dmem.get? (b + BitVec.ofNat 64 u + BitVec.ofNat 64 i)).getD 0) fun j hj ↦ ?_, ofBytes_natCast] at h1
  · rw [wordOf, ← ProverX64V3Clmul.Pool.natOfBytes_map_range]
    exact Int.ofNat.inj (Option.some.inj h1)
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h2 j hj)
    rw [hy, Option.getD_some]

/-- **A word that a walk leaves** in a part of a place. -/
theorem Lf.w {r u i o n : Nat} (hr : (T.rks rs)[r]? = some (.pl i o n)) (hu : u + 8 ≤ n) :
    L.w st.data.dmem i (o + u) = (loadSym lf.S.mem r u 8).eval (T.env L rs m ret) := by
  have := h.num hr hu (Nat.le_refl 8)
  unfold Lay.w wordAt
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  show BitVec.ofNat 64 (wordOf st.data.dmem ((Rk.reg L (.pl i o n)).1 + _) 8) = _
  rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
