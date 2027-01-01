module

public import ProverAsm.Bus.X64.Table.Jobs.Words
public import ProverX64V3Clmul.Whir.Slots.SegKit
import ProverX64V3Clmul.KeccakGkr.SlotSlices.Task

/-!
# Vectors of eight lanes as tables of terms

`vecTab r o nm` says that the 192 bytes at `o` in region `r` are the limbs of the elements `nm 0` to `nm 7`, and `vec_tab` and `vecW_of_tab` go between it
and `VecW`. `prodTab` is the same of a `Prod8` whose lanes are given as terms. `tblWords` is the reduction's table as the executor's words.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Bus (reduceNibbles)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT redT coefT limb limbN sumE coef half den_cons den_addT)
open ProverAsm.Field.Lanes (tab0 tab1)

@[expose] public section

/-- One named word. -/
def nmT (i : Nat) : List Term := [(0, .v i)]

/-- The limbs of eight named elements. -/
def vecTab (r o : Nat) (nm : Nat → Nat) : Tab := (List.range 8).flatMap fun l ↦ (List.range 3).map fun c ↦ (.mem r (o + vecO l c), nmT (3 * nm l + c))

/-- The limbs of eight elements, lane `l`'s limb `c` the terms `t l c`. -/
def vecTabT (r o : Nat) (t : Nat → Nat → List Term) : Tab := (List.range 8).flatMap fun l ↦ (List.range 3).map fun c ↦ (.mem r (o + vecO l c), t l c)

/-- The words of a `Prod8`, lane `l`'s words of coefficient `c` the terms `t l c`. -/
def prodTab (r o : Nat) (t : Nat → Nat → Bool → List Term) : Tab :=
  (List.range 8).flatMap fun l ↦ (List.range 3).flatMap fun c ↦ [false, true].map fun h ↦ (.mem r (o + prodO l c h), t l c h)

/-- The reduction's table, in region `1`. -/
def tblWords : List Write := [⟨1, 0, 8, .lit tab0⟩, ⟨1, 8, 8, .lit tab1⟩, ⟨1, 16, 8, .lit tab0⟩, ⟨1, 24, 8, .lit tab1⟩]

def tblL : Label := ".LCPI358_0"

/-- **The reduction's table**, at the label `l`, is among the bytes that the code reads. -/
structure TblAt [Kraken.Labels] (l : Label) (x : Cx) : Prop where
  obj : Obj x (Kraken.label! l).toBitVec 32
  al : (Kraken.label! l).toBitVec.toNat % 32 = 0
  bytes : BytesAt x.m0.dmem (Kraken.label! l).toBitVec (reduceNibbles ++ reduceNibbles)

abbrev TblIn [Kraken.Labels] (x : Cx) : Prop := TblAt tblL x

end

public section

theorem den_nmT (b : Nat → BitVec 64) (i : Nat) : den b (nmT i) = b i := by
  show den b [(0, .v i)] = _
  rw [den_cons]
  show (b i <<< 0) ^^^ 0#64 = b i
  simp

theorem mem_vecTabT {r o : Nat} {t : Nat → Nat → List Term} {l c : Nat} (hl : l < 8) (hc : c < 3) : (Loc.mem r (o + vecO l c), t l c) ∈ vecTabT r o t :=
  List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩⟩

theorem mem_prodTab {r o : Nat} {t : Nat → Nat → Bool → List Term} {l c : Nat} (hl : l < 8) (hc : c < 3) (h : Bool) :
    (Loc.mem r (o + prodO l c h), t l c h) ∈ prodTab r o t :=
  List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_map.2 ⟨h, by cases h <;> simp, rfl⟩⟩⟩

theorem vecO_le {l c : Nat} (hl : l < 8) (hc : c < 3) : vecO l c + 8 ≤ 192 := by unfold vecO; omega

theorem prodO_le {l c : Nat} (hl : l < 8) (hc : c < 3) (h : Bool) : prodO l c h + 8 ≤ 384 := by
  unfold prodO
  have : h.toNat ≤ 1 := by cases h <;> decide
  omega

variable [Host] {p : Ph} {bs : List (BitVec 64 × Nat)} {d : MachineData} {r o n : Nat} {a : BitVec 64}

/-- A word of a region as a place. -/
theorem at_of_wAt (hwf : (p.env bs d).WFRo) (hb : bs[r]? = some (a, n)) {o' : Nat} {w : BitVec 64} (h : WAt d.dmem (off a o) o' w) (hle : o + o' + 8 ≤ n) :
    p.at bs d (.mem r (o + o')) = w := by
  rw [Ph.at_mem hwf hb hle]
  exact (WAt.off.1 h).word

theorem wAt_of_at (hwf : (p.env bs d).WFRo) (hb : bs[r]? = some (a, n)) {o' : Nat} {w : BitVec 64} (h : p.at bs d (.mem r (o + o')) = w) (hle : o + o' + 8 ≤ n) :
    WAt d.dmem (off a o) o' w := by
  rw [Ph.at_mem hwf hb hle] at h
  exact WAt.off.2 (WAt.of (fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hwf.mapped r a n hb _ (by omega)) h)

theorem vec_tab (hwf : (p.env bs d).WFRo) (hb : bs[r]? = some (a, n)) (hn : o + 192 ≤ n) {f : Nat → F192} (h : VecW d.dmem (off a o) f) {el : Nat → F192} {nm : Nat → Nat}
    (hel : ∀ l < 8, el (nm l) = f l) : ∀ e ∈ vecTab r o nm, p.at bs d e.1 = den (limbN el) e.2 := by
  intro e he
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  have hl := List.mem_range.1 hl
  have hc := List.mem_range.1 hc
  have h1 := vecO_le hl hc
  rw [den_nmT, at_of_wAt hwf hb (h l hl c hc) (by omega)]
  unfold limbN
  rw [show (3 * nm l + c) / 3 = nm l by omega, show (3 * nm l + c) % 3 = c by omega, hel l hl]

theorem vecW_of_tab (hwf : (p.env bs d).WFRo) (hb : bs[r]? = some (a, n)) (hn : o + 192 ≤ n) {t : Nat → Nat → List Term} {b : Nat → BitVec 64}
    (h : ∀ e ∈ vecTabT r o t, p.at bs d e.1 = den b e.2) {f : Nat → F192} (hf : ∀ l < 8, ∀ c < 3, den b (t l c) = limb (f l) c) : VecW d.dmem (off a o) f :=
  fun l hl c hc ↦ wAt_of_at hwf hb ((h _ (mem_vecTabT hl hc)).trans (hf l hl c hc)) (by have := vecO_le hl hc; omega)

theorem prod_tab (hwf : (p.env bs d).WFRo) (hb : bs[r]? = some (a, n)) (hn : o + 384 ≤ n) {u : Nat → F192Unreduced} (h : ProdW d.dmem (off a o) u)
    {t : Nat → Nat → Bool → List Term} {b : Nat → BitVec 64} (hu : ∀ l < 8, ∀ c < 3, ∀ h, half h (coef (u l) c) = den b (t l c h)) :
    ∀ e ∈ prodTab r o t, p.at bs d e.1 = den b e.2 := by
  intro e he
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 he
  have hl := List.mem_range.1 hl
  have hc := List.mem_range.1 hc
  have h1 := prodO_le hl hc g
  exact (at_of_wAt hwf hb (h l hl c hc g) (by omega)).trans (hu l hl c hc g)

theorem prodW_of_tab (hwf : (p.env bs d).WFRo) (hb : bs[r]? = some (a, n)) (hn : o + 384 ≤ n) {t : Nat → Nat → Bool → List Term} {b : Nat → BitVec 64}
    (h : ∀ e ∈ prodTab r o t, p.at bs d e.1 = den b e.2) {u : Nat → F192Unreduced} (hf : ∀ l < 8, ∀ c < 3, ∀ h, den b (t l c h) = half h (coef (u l) c)) :
    ProdW d.dmem (off a o) u :=
  fun l hl c hc g ↦ wAt_of_at hwf hb ((h _ (mem_prodTab hl hc g)).trans (hf l hl c hc g)) (by have := prodO_le hl hc g; omega)

/-- An aligned region. -/
theorem align32 (hb : bs[r]? = some (a, n)) (h : a.toNat % 32 = 0) : ((alignFact r 32).1.eval (p.env bs d)).toNat < (alignFact r 32).2 :=
  ProverX64V3Clmul.KeccakGkr.SlotSlices.align_ok (by rw [Env.base_eq (env := p.env bs d) hb]; exact h)

omit [Host] in
private theorem tbl_bytes : ∀ w ∈ tblWords, ∀ i < w.n, (reduceNibbles ++ reduceNibbles)[w.off + i]? = some (Sym.byteOf (match w.v with | .lit v => BitVec.ofNat 64 v | _ => 0) i) := by
  decide +kernel

/-- The table's words, in region `1`. -/
theorem TblAt.words {x : Cx} {lb : Label} (h : TblAt lb x) (hb : bs[1]? = some ((Kraken.label! lb).toBitVec, 32)) (hd : ∀ q, x.R q → d.dmem.get? q = x.m0.dmem.get? q) :
    ∀ w ∈ tblWords, ∀ i < w.n, d.dmem.get? ((p.env bs d).base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (p.env bs d)) i) := by
  intro w hw i hi
  have h1 := tbl_bytes w hw i hi
  have h2 := (List.getElem?_eq_some_iff.1 h1).1
  have h3 : w.r = 1 ∧ ∃ v, w.v = .lit v := by
    simp only [tblWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨rfl, _, rfl⟩
  obtain ⟨h3, v, hv⟩ := h3
  rw [h3, Env.base_eq (env := p.env bs d) hb, hd _ (h.obj.2.2 _ (by simpa [reduceNibbles] using h2)), h.bytes _ h2, ← List.getElem?_eq_getElem h2, h1, hv]
  rfl

end

end ProverAsm.Bus.X64.Table
