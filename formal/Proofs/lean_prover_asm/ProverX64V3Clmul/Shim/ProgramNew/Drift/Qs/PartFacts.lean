module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.PartLeaf
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.PartArith

/-!
# `quicksort`'s partitions: their facts

The slice holds `A ++ cur ++ B`, a permutation of `xs`; `cur` is the loop's entries (`LoopC`). A scan
reads `cur`'s entries in order, `i` of them so far, and stores each to one of two parts of the scratch:
the left one `X` from its start, the right one `Y` reversed below the entry `n` (`Scr`). The order is not
tracked: the two parts are a permutation of the entries read, whatever the comparisons said. The pivot
itself is read out of turn, between two segments (`Scan.ph`), and goes right in the first partition and
left in the equal one (`side`): so that part is not empty at the end, and the next `cur`, the other
part, is shorter. That is all the loop's end needs.

The copies back put `X` at `cur`'s start, then `Y` reversed after it, `x` entries of it so far (`Back`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart InVS)

set_option Elab.async false

@[expose] public section

/-! ## The loop -/

/-- **The loop's ghosts**: `cur` (20), its length `n ≥ 33` (21), `cur + 32` (24), the limit (22), at most
`L`, the ancestor pivot's address (23), none or one of the ranges `rm`. -/
structure LoopC (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat)
    (A cur B : List Ent) (g : Nat → BitVec 64) : Prop where
  perm : (A ++ cur ++ B).Perm xs
  adr : g 20 = Vo m0 (32 * A.length)
  len : (g 21).toNat = cur.length
  adr1 : g 24 = Vo m0 (32 * (A.length + 1))
  big : 33 ≤ cur.length
  lim : (g 22).toNat ≤ L
  l32 : (g 22).toNat < 2 ^ 32
  anc : g 23 = 0 ∨ g 23 ≠ 0 ∧ (g 23, 32) ∈ rm

/-- **The pivot**: entry `pp` of `cur`, its address (27) and index (28). -/
structure Piv (m0 : MachineData) (A cur : List Ent) (pp : Nat) (g : Nat → BitVec 64) : Prop where
  lt : pp < cur.length
  adr : g 27 = Vo m0 (32 * (A.length + pp))
  idx : (g 28).toNat = pp

section
variable {m0 : MachineData} {xs : List Ent} {rm : List (BitVec 64 × Nat)} {L : Nat} {A cur B : List Ent}
  {g g' : Nat → BitVec 64}

theorem LoopC.size (h : LoopC m0 xs rm L A cur B g) : A.length + cur.length + B.length = xs.length := by
  have := h.perm.length_eq
  simpa only [List.length_append] using this

/-- The loop's facts read five ghosts. -/
theorem LoopC.ghost (h : LoopC m0 xs rm L A cur B g) (e20 : g' 20 = g 20) (e21 : g' 21 = g 21)
    (e22 : g' 22 = g 22) (e23 : g' 23 = g 23) (e24 : g' 24 = g 24) : LoopC m0 xs rm L A cur B g' where
  perm := h.perm
  adr := by rw [e20]; exact h.adr
  len := by rw [e21]; exact h.len
  adr1 := by rw [e24]; exact h.adr1
  big := h.big
  lim := by rw [e22]; exact h.lim
  l32 := by rw [e22]; exact h.l32
  anc := by rw [e23]; exact h.anc

theorem Piv.ghost {pp : Nat} (h : Piv m0 A cur pp g) (e27 : g' 27 = g 27) (e28 : g' 28 = g 28) :
    Piv m0 A cur pp g' :=
  ⟨h.lt, by rw [e27]; exact h.adr, by rw [e28]; exact h.idx⟩

end

/-! ## The scan -/

/-- The scratch's two parts: `X` from its start, `Y` below its entry `n`. -/
def Scr (m0 : MachineData) (d : DataMem) (n : Nat) (X Y : List Ent) : Prop :=
  ElemsAt EntAt 32 d (To m0 0) X ∧ ElemsAt EntAt 32 d (To m0 (32 * (n - Y.length))) Y

/-- The part the pivot goes to. -/
def pside (side : Bool) (X Y : List Ent) : List Ent := if side then X else Y

/-- **A scan's ghosts** after `i` entries, in the segment to entry `t`: the entry's address (30), the
scratch's entry `n - b` (31), the left count (32), `32 n` (34). The segment ends at the pivot, or at `n`
with the pivot stored. -/
structure Scan (side : Bool) (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat)
    (A cur B : List Ent) (pp i b t : Nat) (X Y : List Ent) (g : Nat → BitVec 64) : Prop where
  loop : LoopC m0 xs rm L A cur B g
  piv : Piv m0 A cur pp g
  bytes : g 34 = BitVec.ofNat 64 (32 * cur.length)
  adr : g 30 = Vo m0 (32 * (A.length + i))
  back : g 31 = To m0 (32 * (cur.length - b))
  cnt : (g 32).toNat = X.length
  tgt : (g 29).toNat = t
  le : i ≤ t
  ph : t = pp ∨ t = cur.length ∧ pp < i ∧ 1 ≤ (pside side X Y).length
  sum : X.length + Y.length = i
  perm : (X ++ Y).Perm (cur.take i)

/-- The memory at a scan: the slice, the scratch's two parts. -/
def ScanM (m0 : MachineData) (d : DataMem) (A cur B X Y : List Ent) : Prop :=
  Sl m0 d A cur B ∧ Scr m0 d cur.length X Y

/-- The slot of an entry that goes left (`b`) or right. -/
def slot (b : Bool) (n : Nat) (X Y : List Ent) : Nat := if b then X.length else n - 1 - Y.length

/-- The left and right parts after an entry `z` that goes left (`b`) or right. -/
def addX (b : Bool) (z : Ent) (X : List Ent) : List Ent := if b then X ++ [z] else X
def addY (b : Bool) (z : Ent) (Y : List Ent) : List Ent := if b then Y else z :: Y

theorem addX_len {b : Bool} {z : Ent} {X : List Ent} : (addX b z X).length = X.length + if b = true then 1 else 0 := by
  cases b <;> simp [addX]

theorem add_sum {b : Bool} {z : Ent} {X Y : List Ent} :
    (addX b z X).length + (addY b z Y).length = X.length + Y.length + 1 := by
  cases b <;> simp [addX, addY] <;> omega

/-- The two parts after one more entry are a permutation of the entries read. -/
theorem add_perm {b : Bool} {cur X Y : List Ent} {i : Nat} (hi : i < cur.length)
    (h : (X ++ Y).Perm (cur.take i)) : (addX b cur[i] X ++ addY b cur[i] Y).Perm (cur.take (i + 1)) := by
  have hz : (X ++ ([cur[i]] ++ Y)).Perm (cur.take i ++ [cur[i]]) := by
    refine (List.perm_append_comm.append_left X).trans ?_
    rw [← List.append_assoc]
    exact h.append_right _
  rw [List.take_succ_eq_append_getElem hi]
  cases b
  · exact hz
  · simpa only [addX, addY, ↓reduceIte, List.append_assoc] using hz

/-! ## The copies -/

/-- **The partition's ghosts** after its scan: the left count (32), its bytes (38); the pivot's part not
empty. -/
structure Two (side : Bool) (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat)
    (A cur B : List Ent) (pp : Nat) (X Y : List Ent) (g : Nat → BitVec 64) : Prop where
  loop : LoopC m0 xs rm L A cur B g
  piv : Piv m0 A cur pp g
  bytes : g 34 = BitVec.ofNat 64 (32 * cur.length)
  cnt : (g 32).toNat = X.length
  cntB : g 38 = BitVec.ofNat 64 (32 * X.length)
  sum : X.length + Y.length = cur.length
  perm : (X ++ Y).Perm cur
  pos : 1 ≤ (pside side X Y).length

theorem Two.ghost {side : Bool} {m0 : MachineData} {xs : List Ent} {rm : List (BitVec 64 × Nat)} {L : Nat}
    {A cur B : List Ent} {pp : Nat} {X Y : List Ent} {g g' : Nat → BitVec 64}
    (h : Two side m0 xs rm L A cur B pp X Y g) (hl : LoopC m0 xs rm L A cur B g') (hp : Piv m0 A cur pp g')
    (e32 : g' 32 = g 32) (e34 : g' 34 = g 34) (e38 : g' 38 = g 38) : Two side m0 xs rm L A cur B pp X Y g' where
  loop := hl
  piv := hp
  bytes := by rw [e34]; exact h.bytes
  cnt := by rw [e32]; exact h.cnt
  cntB := by rw [e38]; exact h.cntB
  sum := h.sum
  perm := h.perm
  pos := h.pos

/-- **The memory after `x` entries of the right part copied back**: the slice `A`, `X`, the first `x`
entries of `Y` reversed, and `B`; the scratch's right part. -/
structure Back (m0 : MachineData) (d : DataMem) (n : Nat) (A X Y B : List Ent) (x : Nat) : Prop where
  pre : ElemsAt EntAt 32 d (Vo m0 0) A
  lft : ElemsAt EntAt 32 d (Vo m0 (32 * A.length)) X
  mid : ElemsAt EntAt 32 d (Vo m0 (32 * (A.length + X.length))) (Y.reverse.take x)
  suf : ElemsAt EntAt 32 d (Vo m0 (32 * (A.length + n))) B
  scr : ElemsAt EntAt 32 d (To m0 (32 * (n - Y.length))) Y

/-- Entry `x` of the right part reversed, in the scratch. -/
theorem Back.src {m0 : MachineData} {d : DataMem} {n : Nat} {A X Y B : List Ent} {x : Nat}
    (h : Back m0 d n A X Y B x) (hn : Y.length ≤ n) {y : Nat} (hy : y < Y.length) :
    EntAt d (To m0 (32 * (n - 1 - y))) (Y.reverse[y]'(by simpa using hy)) := by
  have := elems_get h.scr (i := Y.length - 1 - y) (by omega)
  rw [show 32 * (n - Y.length) + 32 * (Y.length - 1 - y) = 32 * (n - 1 - y) by omega] at this
  rw [List.getElem_reverse]
  exact this

section
variable {m0 : MachineData} {n : Nat} {A X Y B : List Ent} {x : Nat} {d d' : DataMem}

/-- The slice, all copied. -/
theorem Back.done (h : Back m0 d n A X Y B Y.length) (hn : X.length + Y.length = n) :
    Sl m0 d A X (Y.reverse ++ B) ∧ Sl m0 d (A ++ X) Y.reverse B := by
  have hm := h.mid
  rw [List.take_of_length_le (by simp)] at hm
  have hl : Y.reverse.length = Y.length := List.length_reverse
  refine ⟨⟨h.pre, h.lft, elems_app hm h.suf (by rw [hl]; omega)⟩,
    elems_app h.pre h.lft (by omega), by rw [List.length_append]; exact hm, ?_⟩
  rw [List.length_append, hl, show A.length + X.length + Y.length = A.length + n by omega]
  exact h.suf

/-- The next entries `zs` copied, where every byte but their slots' is kept. -/
theorem Back.put (h : Back m0 d n A X Y B x) (hn : X.length + Y.length = n) {zs : List Ent}
    (hx : x + zs.length ≤ Y.length) (hz : Y.reverse.take (x + zs.length) = Y.reverse.take x ++ zs)
    (hkV : ∀ o < 32 * (A.length + n + B.length), (o < 32 * (A.length + X.length + x) ∨
      32 * (A.length + X.length + x + zs.length) ≤ o) → d'.get? (Vo m0 o) = d.get? (Vo m0 o))
    (hkT : ∀ o < 32 * n, d'.get? (To m0 o) = d.get? (To m0 o))
    (he : ElemsAt EntAt 32 d' (Vo m0 (32 * (A.length + X.length + x))) zs) :
    Back m0 d' n A X Y B (x + zs.length) := by
  have hl : (Y.reverse.take x).length = x := List.length_take_of_le (by rw [List.length_reverse]; omega)
  refine ⟨elems_keep h.pre fun j _ h2 => hkV j (by omega) (.inl (by omega)),
    elems_keep h.lft fun j _ h2 => hkV j (by omega) (.inl (by omega)), ?_,
    elems_keep h.suf fun j h1 h2 => hkV j (by omega) (.inr (by omega)),
    elems_keep h.scr fun j _ h2 => hkT j (by omega)⟩
  rw [hz]
  refine elems_app (elems_keep h.mid fun j _ h2 => hkV j (by omega) (.inl (by omega))) he ?_
  rw [hl]; omega

end

/-! ## The scan's store -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData}

/-- **The memory after a store** of the entry `z` to its slot, every other byte of the slice and the
scratch kept. -/
theorem ScanM.put (hb : Base rt S σ xs rm m0) {d d' : DataMem} {A cur B X Y : List Ent}
    (h : ScanM m0 d A cur B X Y) (hl : A.length + cur.length + B.length = xs.length)
    (hn : cur.length ≤ Kn m0) (hs : X.length + Y.length < cur.length) (b : Bool) {z : Ent}
    (hk : ∀ a, Kit.VS m0 a → ¬InRange (To m0 (32 * slot b cur.length X Y)) 32 a → d'.get? a = d.get? a)
    (hz : EntAt d' (To m0 (32 * slot b cur.length X Y)) z) :
    ScanM m0 d' A cur B (addX b z X) (addY b z Y) := by
  have hsl : 32 * slot b cur.length X Y + 32 ≤ 32 * Kn m0 := by
    cases b <;> simp only [slot, ↓reduceIte, Bool.false_eq_true] <;> omega
  have kT : ∀ o < 32 * cur.length, (o < 32 * slot b cur.length X Y ∨ 32 * slot b cur.length X Y + 32 ≤ o) →
      d'.get? (To m0 o) = d.get? (To m0 o) := fun o ho hout =>
    hk _ (t_vs hb (by omega)) fun h => by have := t_in hb (by omega) hsl (by omega) h; omega
  refine ⟨h.1.keep hl fun o ho => hk _ (v_vs hb ho) (v_not_t hb (by omega) hsl ho), ?_⟩
  obtain ⟨hX, hY⟩ := h.2
  cases b
  · simp only [slot, Bool.false_eq_true, ↓reduceIte] at kT hz
    show ElemsAt EntAt 32 d' (To m0 0) X ∧
      ElemsAt EntAt 32 d' (To m0 (32 * (cur.length - (Y.length + 1)))) ([z] ++ Y)
    refine ⟨elems_keep hX fun j _ h2 => kT j (by omega) (.inl (by omega)), ?_⟩
    rw [show cur.length - (Y.length + 1) = cur.length - 1 - Y.length by omega]
    refine elems_app (elems_one hz) (elems_keep hY fun j h1 h2 => kT j (by omega) (.inr (by omega))) ?_
    rw [List.length_singleton]; omega
  · simp only [slot, ↓reduceIte] at kT hz
    show ElemsAt EntAt 32 d' (To m0 0) (X ++ [z]) ∧ ElemsAt EntAt 32 d' (To m0 (32 * (cur.length - Y.length))) Y
    exact ⟨elems_app (elems_keep hX fun j _ h2 => kT j (by omega) (.inl (by omega))) (elems_one hz) (by omega),
      elems_keep hY fun j h1 h2 => kT j (by omega) (.inr (by omega))⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
