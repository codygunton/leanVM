module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Facts
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Order

/-!
# The small sort's state

`Sm`: the slice is `A ++ cur ++ B`, a permutation of `xs`, `cur` of `n` entries, `2 ≤ n ≤ 32`, `h = n / 2`; ghosts
20, 21 and 22 are `cur`'s address, `n` and `h`. `Slc`: the slice's memory. `Pos m0 cur d o ps`: the scratch holds,
from its entry `o`, the entries of `cur` at the positions `ps`. A leaf that keeps their bytes (`Same`) keeps them;
`Pos.put` is a run of positions after a leaf that wrote some of them.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)

set_option Elab.async false

@[expose] public section

/-- **The small sort of `cur`**, its fixed data. -/
structure Sm (m0 : MachineData) (xs A cur B : List Ent) (g : Nat → BitVec 64) : Prop where
  perm : (A ++ cur ++ B).Perm xs
  k : xs.length ≤ (reg m0 .rcx).toNat
  n32 : cur.length ≤ 32
  n2 : 2 ≤ cur.length
  c : g 20 = reg m0 .rdi + BitVec.ofNat 64 (32 * A.length)
  n : g 21 = BitVec.ofNat 64 cur.length
  h : g 22 = BitVec.ofNat 64 (cur.length / 2)

/-- The slice holds `A ++ cur ++ B`. -/
def Slc (m0 : MachineData) (A cur B : List Ent) (d : DataMem) : Prop :=
  ElemsAt EntAt 32 d (reg m0 .rdi) (A ++ cur ++ B)

/-- The scratch holds, from its entry `o`, `cur`'s entries at the positions `ps`. -/
def Pos (m0 : MachineData) (cur : List Ent) (d : DataMem) (o : Nat) (ps : List Nat) : Prop :=
  ∀ i < ps.length, EntAt d (reg m0 .rdx + BitVec.ofNat 64 (32 * (o + i))) (ent cur (ps.getD i 0))

variable {m0 : MachineData} {xs A cur B : List Ent} {g g' : Nat → BitVec 64} {d d' : DataMem}

theorem Sm.len (h : Sm m0 xs A cur B g) : A.length + cur.length + B.length = xs.length := by
  have := h.perm.length_eq
  rwa [List.length_append, List.length_append] at this

theorem Sm.room (h : Sm m0 xs A cur B g) : cur.length ≤ (reg m0 .rcx).toNat := by
  have := h.len
  have := h.k
  omega

theorem Sm.ghost (h : Sm m0 xs A cur B g) (e20 : g' 20 = g 20) (e21 : g' 21 = g 21) (e22 : g' 22 = g 22) :
    Sm m0 xs A cur B g' :=
  { h with c := e20.trans h.c, n := e21.trans h.n, h := e22.trans h.h }

/-- An entry at an address with no offset. -/
theorem at0 {a : BitVec 64} {e : Ent} (h : EntAt d a e) : EntAt d (a + BitVec.ofNat 64 0) e := by
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  exact h

/-- An entry's words are below `2^64`. -/
theorem entW {a : BitVec 64} {e : Ent} (h : EntAt d a e) : EntW e := (entAt_iff.mp h).2

/-- `cur`'s entry `p` in the slice. -/
theorem Slc.ent (h : Slc m0 A cur B d) {p : Nat} (hp : p < cur.length) :
    EntAt d (reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + p))) (Qs.ent cur p) := by
  have h1 : EntAt d (off (off (reg m0 .rdi) (32 * A.length)) (32 * p)) cur[p] :=
    (Kit.elems_split (Kit.elems_split h).1).2 p hp
  rw [off, off, addr_add, ← Nat.mul_add] at h1
  rw [ent_eq hp]
  exact h1

/-- A key is below `2^64`. -/
theorem Slc.key_lt (h : Slc m0 A cur B d) {p : Nat} (hp : p < cur.length) : kv cur p < 2 ^ 64 :=
  (entW (h.ent hp)).2.2.2

/-- The slice, where a leaf writes none of its bytes. -/
theorem Slc.keep (h : Slc m0 A cur B d) (hs : Sm m0 xs A cur B g) {s1 s2 s3 s4 k : Nat}
    (hk : Same m0 xs.length k 0 0 s1 s2 s3 s4 d d') : Slc m0 A cur B d' :=
  ElemsAt.of_eq entAt_local h fun i hi => hk.v i (by rwa [hs.perm.length_eq] at hi) (.inr (Nat.zero_le _))

/-- **Positions kept**: a leaf writes none of their bytes. -/
theorem Pos.keep {o : Nat} {ps : List Nat} (h : Pos m0 cur d o ps) {n k v1 v2 s1 s2 s3 s4 : Nat}
    (hk : Same m0 n k v1 v2 s1 s2 s3 s4 d d') (hr : o + ps.length ≤ k)
    (ho : ∀ j, 32 * o ≤ j → j < 32 * (o + ps.length) → (j < s1 ∨ s2 ≤ j) ∧ (j < s3 ∨ s4 ≤ j)) :
    Pos m0 cur d' o ps := fun i hi => entAt_local _ _ _ _ (h i hi) fun t ht => by
  rw [addr_add]
  obtain ⟨h1, h2⟩ := ho (32 * (o + i) + t) (by omega) (by omega)
  exact hk.s _ (by omega) h1 h2

/-- **Positions after a leaf** that wrote some of them: each is now there, or as before with its bytes kept. -/
theorem Pos.put {o : Nat} {ps ps' : List Nat} (h : Pos m0 cur d o ps) {n k v1 v2 s1 s2 s3 s4 : Nat}
    (hk : Same m0 n k v1 v2 s1 s2 s3 s4 d d') (hl : ps'.length = ps.length) (hr : o + ps.length ≤ k)
    (hn : ∀ i < ps.length, EntAt d' (reg m0 .rdx + BitVec.ofNat 64 (32 * (o + i))) (ent cur (ps'.getD i 0)) ∨
      ps'.getD i 0 = ps.getD i 0 ∧
        ∀ j, 32 * (o + i) ≤ j → j < 32 * (o + i) + 32 → (j < s1 ∨ s2 ≤ j) ∧ (j < s3 ∨ s4 ≤ j)) :
    Pos m0 cur d' o ps' := fun i hi => by
  rw [hl] at hi
  rcases hn i hi with h1 | ⟨e, h1⟩
  · exact h1
  · rw [e]
    refine entAt_local _ _ _ _ (h i hi) fun t ht => ?_
    rw [addr_add]
    obtain ⟨h2, h3⟩ := h1 (32 * (o + i) + t) (by omega) (by omega)
    exact hk.s _ (by omega) h2 h3

/-- One more position. -/
theorem Pos.snoc {o q : Nat} {ps : List Nat} (h : Pos m0 cur d o ps)
    (hq : EntAt d (reg m0 .rdx + BitVec.ofNat 64 (32 * (o + ps.length))) (ent cur q)) :
    Pos m0 cur d o (ps ++ [q]) := fun i hi => by
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i ps.length with h' | h'
  · have := h i h'
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left h', ← List.getD_eq_getElem?_getD]
  · obtain rfl : i = ps.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact hq

theorem pos_nil (o : Nat) : Pos m0 cur d o [] := fun i hi => absurd hi (Nat.not_lt_zero i)

section
variable [Kraken.Labels] {E : Env}

/-- The second half's start in the slice. -/
theorem curH_eval {b : BitVec 64} {a h : Nat} (h20 : E.vars 20 = b + BitVec.ofNat 64 (32 * a))
    (h22 : E.vars 22 = BitVec.ofNat 64 h) (hh : h ≤ 32) : curH.eval E = b + BitVec.ofNat 64 (32 * (a + h)) := by
  have e : halfO.eval E = BitVec.ofNat 64 (32 * h) := by
    show BinOp.apply .shl .W64 (E.vars 22) (BitVec.ofNat 64 5) = _
    rw [h22]
    exact shl5_ofNat (by omega)
  show (add64 curS halfO).eval E = _
  rw [ev_add64, e]
  exact add_c' (show curS.eval E = _ from h20) (by omega)

/-- The second half's start in the scratch. -/
theorem scrH_eval {b : BitVec 64} {h : Nat} (h3 : E.vars 3 = b) (h22 : E.vars 22 = BitVec.ofNat 64 h) (hh : h ≤ 32) :
    scrH.eval E = b + BitVec.ofNat 64 (32 * h) := by
  have e : halfO.eval E = BitVec.ofNat 64 (32 * h) := by
    show BinOp.apply .shl .W64 (E.vars 22) (BitVec.ofNat 64 5) = _
    rw [h22]
    exact shl5_ofNat (by omega)
  show (add64 (.var 3) halfO).eval E = _
  rw [ev_add64, e, show (Sym.var 3).eval E = b from h3]

end

section
variable [Host] {C : Cut2} {k r j n : Nat} {m : MachineData} {y : BitVec 64}

/-- An alias at a region's base. -/
theorem al0 (h : C.rs[r]? = some (j, n)) (e : y = g j) :
    y = (C.envAt k g m).base r + BitVec.ofInt 64 0 := by
  rw [Kit.base_of h, e]
  exact (BitVec.add_zero _).symm

/-- An alias `c` bytes into a region. -/
theorem alc (h : C.rs[r]? = some (j, n)) {c : Nat} {z : Int} (hz : BitVec.ofInt 64 z = BitVec.ofNat 64 c)
    (e : y = g j + BitVec.ofNat 64 c) : y = (C.envAt k g m).base r + BitVec.ofInt 64 z := by
  rw [Kit.base_of h, e, hz]

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
