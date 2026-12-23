module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Spec
public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Cuts
public import ProverAsm.Commit.X64.Finish.Kit
public import NativeRustcX64.Hasher.Bytes

/-!
# `leaf::add_term`: the facts its cuts carry

The function's outer memory is `Finish.OutF` with `X` the buffer at the entry (`Xb`): the runtime's
memory then, the stack below the frame and the buffer, which the code reads and writes through born
regions (`AtA`). Before `grow_one` the runtime is at the entry's state and only the frame is written
(`Same0`); the cuts' facts (`PLoop`, `PPush`, `PGrown`, `PSlot`, `PFound`, `PZero`) are over the ghosts
of `Cuts.lean`.

- `limbW`: a coefficient's limbs as words; `eBytes_byte`: a coefficient's bytes are its limbs';
- `TermAt.move`: a term's predicate holds at bytes copied from it;
- `Pre`, `pre_parts`: the entry state, unpacked.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## Words of a coefficient -/

/-- Limb `l` of `x` (`0`, `1`, `2`), a word. -/
def limbW (x : E) (l : Nat) : BitVec 64 :=
  if l = 0 then x.c0.lane.toBitVec else if l = 1 then x.c1.lane.toBitVec else x.c2.lane.toBitVec

theorem eBytes_eq (x : E) : x.toBytes =
    (List.range 8).map (Sym.byteOf (limbW x 0)) ++ (List.range 8).map (Sym.byteOf (limbW x 1)) ++
      (List.range 8).map (Sym.byteOf (limbW x 2)) := by
  simp only [E.toBytes, K.toBytes, E.limb]
  unfold limbW
  simp only [show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ite_true, ite_false]
  rw [← NativeRustcX64.Hasher.wordBytes_ofBitVec, ← NativeRustcX64.Hasher.wordBytes_ofBitVec,
    ← NativeRustcX64.Hasher.wordBytes_ofBitVec]
  rfl

/-- A coefficient's byte `8 l + i`: byte `i` of limb `l`. -/
theorem eBytes_get (x : E) {l i : Nat} (hl : l < 3) (hi : i < 8) :
    x.toBytes[8 * l + i]? = some (Sym.byteOf (limbW x l) i) := by
  rw [eBytes_eq]
  match l, hl with
  | 0, _ =>
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp [hi]
  | 1, _ =>
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
    simp [hi]
  | 2, _ =>
    rw [List.getElem?_append_right (by simp)]
    simp [hi]

/-- **A coefficient's bytes are its limbs'.** -/
theorem eBytes_byte {d : DataMem} {a : BitVec 64} {x : E} (h : BytesAt d a x.toBytes) {l i : Nat}
    (hl : l < 3) (hi : i < 8) : d.get? (a + BitVec.ofNat 64 (8 * l + i)) = some (Sym.byteOf (limbW x l) i) := by
  have hlen : x.toBytes.length = 24 := by rw [eBytes_eq]; simp
  rw [h (8 * l + i) (by omega), ← eBytes_get x hl hi, List.getElem?_eq_getElem]

/-- A coefficient's limb, a `usize`. -/
theorem eBytes_usize {d : DataMem} {a : BitVec 64} {x : E} (h : BytesAt d a x.toBytes) {l : Nat}
    (hl : l < 3) : UsizeAt d (a + BitVec.ofNat 64 (8 * l)) (limbW x l).toNat :=
  ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => by
    rw [addr_add]
    exact eBytes_byte h hl hi

/-- A coefficient from its limbs' bytes. -/
theorem eBytes_of {d : DataMem} {a : BitVec 64} {x : E}
    (h : ∀ l < 3, ∀ i < 8, d.get? (a + BitVec.ofNat 64 (8 * l + i)) = some (Sym.byteOf (limbW x l) i)) :
    BytesAt d a x.toBytes := fun n hn => by
  have hlen : x.toBytes.length = 24 := by rw [eBytes_eq]; simp
  have := h (n / 8) (by omega) (n % 8) (by omega)
  rw [show 8 * (n / 8) + n % 8 = n by omega] at this
  have e := eBytes_get x (l := n / 8) (i := n % 8) (by omega) (by omega)
  rw [show 8 * (n / 8) + n % 8 = n by omega, List.getElem?_eq_getElem hn] at e
  rw [this, Option.some.inj e]

/-- `E`'s sum is the limbs' `xor`. -/
theorem limbW_add (x y : E) (l : Nat) : limbW (x + y) l = limbW x l ^^^ limbW y l := by
  unfold limbW
  split_ifs <;> rfl

/-- A coefficient is zero exactly when its limbs are. -/
theorem eq_zero_iff (x : E) : x = 0 ↔ limbW x 0 = 0 ∧ limbW x 1 = 0 ∧ limbW x 2 = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    have k : ∀ a : K, a.lane.toBitVec = 0 → a = 0 := fun a ha => by
      cases a with
      | ofLane l =>
        have : l = 0 := UInt64.toBitVec_inj.mp ha
        subst this; rfl
    cases x with
    | ofLimbs c0 c1 c2 =>
      simp only [limbW] at h0 h1 h2
      rw [k c0 h0, k c1 (by simpa using h1), k c2 (by simpa using h2)]
      rfl

/-! ## Terms in memory -/

/-- A `usize` read from its bytes in another memory that agrees on them. -/
theorem usize_move {d d' : DataMem} {a a' : BitVec 64} {v : Nat} (h : UsizeAt d a v)
    (he : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a' v :=
  ⟨h.1, fun i hi => by
    have hl : i < 8 := by
      simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    rw [he i hl]; exact h.2 i hi⟩

/-- **A term's predicate reads only its 48 bytes**: it holds at bytes copied from it. -/
theorem TermAt.move {d d' : DataMem} {a a' : BitVec 64} {u : Term} (h : TermAt d a u)
    (he : ∀ i < 48, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    TermAt d' a' u := by
  have hu : ∀ o v, o + 8 ≤ 48 → UsizeAt d (Statement.Commit.off a o) v →
      UsizeAt d' (Statement.Commit.off a' o) v := fun o v ho hv =>
    usize_move hv fun i hi => by
      simp only [Statement.Commit.off]
      rw [addr_add, addr_add]; exact he _ (by omega)
  obtain ⟨hs, hc⟩ := h
  refine ⟨?_, fun i hi => ?_⟩
  · revert hs
    split <;> intro hs
    · exact ⟨by simpa using hu 0 0 (by omega) (by simpa using hs.1), hu 8 _ (by omega) hs.2⟩
    · exact ⟨by simpa using hu 0 1 (by omega) (by simpa using hs.1), hu 8 _ (by omega) hs.2.1,
        hu 16 _ (by omega) hs.2.2⟩
    · simpa using hu 0 2 (by omega) (by simpa using hs)
  · have hlen : u.2.toBytes.length = 24 := by rw [eBytes_eq]; simp
    simp only [Statement.Commit.off]
    rw [addr_add, he _ (by omega), ← addr_add]
    exact hc i hi

/-! ## The function's memory -/

/-- The buffer at the entry: the function's outer memory besides the runtime's and the stack. -/
abbrev Xb (tp : BitVec 64) (cap : Nat) : BitVec 64 → Prop := InRange tp (48 * cap)

/-- At a cut of `add_term`, entered from `m0`, the outer memory `OutF` with the buffer. -/
abbrev AtA [Host] (k : Nat) (m0 : MachineData) (σ0 : RtState) (S : Nat) (tp : BitVec 64) (cap : Nat)
    (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) :
    Prop :=
  AtF k m0 32 σ0 S (Xb tp cap) c P g st

/-- Only the frame (32 bytes below the return address, and it) written since the entry. -/
def Same0 (m0 d : MachineData) : Prop :=
  SameOutside m0.dmem d.dmem (InRange (rspOf m0 - BitVec.ofNat 64 32) 40)

/-- The `Vec`'s ghosts at the entry's values: the buffer, the length, the capacity. -/
def VecG (ts : Array Term) (tp : BitVec 64) (cap : Nat) (g : Nat → BitVec 64) : Prop :=
  g 18 = tp ∧ g 19 = BitVec.ofNat 64 ts.size ∧ g 20 = BitVec.ofNat 64 cap

/-- The coefficient's limbs, ghosts 21 to 23. -/
def CoefG (t : Term) (g : Nat → BitVec 64) : Prop :=
  g 21 = limbW t.2 0 ∧ g 22 = limbW t.2 1 ∧ g 23 = limbW t.2 2

/-- No term before `j` has `t`'s source. -/
def NoneBefore (ts : Array Term) (t : Term) (j : Nat) : Prop :=
  ∀ i (hi : i < ts.size), i < j → ts[i].1 ≠ t.1

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
