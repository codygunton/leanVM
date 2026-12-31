module

public import ProverAsm.P02CertSrc.PinnedRelro
public import ProverAsm.P02CertSrc.TargetImage
public import ProverAsm.Runtime.X64.KeyName
public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverAsm.Heavy

/-!
# Which bytes of the pinned relocated tables and statics a test reaches

The old checker (`verifyX64Elf` of the held tree) compared every byte of `proverRelro`, `proverStaticTargets` and `proverData` with the file. The certificate has its tests in lists: the objects of `proveImageAll`, `execOnly` and `targetImage`
(`parts`, `tables`, `slots`, `jumps`; the file is compared with each by `images` and `targets`) and the first bytes and words of the statics (`staticBytes`, `staticWords`; `statics`).

`untied` walks each held table item by item and lists the items that none of these entries covers: a run of bytes is covered by a part (or a plain table) of the same label that holds the same bytes there, a word by a slot of that label at that offset with that target, a relative word by the entry of the
table's jump list. `Cert.coverage` says that `untied` is exactly `ProverAsm.P02Cert.Cert.notTied`, a list in the statement. An item in that list has no test; every other byte of the held lists has one.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.ElfWitness NativeRustcX64 ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce ProverAsm.Runtime.X64

@[expose] public section

/-- The plain bytes that a test compares with the file: label, offset, bytes. -/
def testParts (T : Image) (stB : List (Label × Nat × List UInt8)) : List (Label × Nat × List UInt8) :=
  proveImageAll.parts ++ execOnly.parts ++ T.parts ++ stB ++
    (proveImageAll.tables ++ execOnly.tables).map fun t ↦ (t.1, 0, t.2)

/-- The words that the loader fills, which a test compares with the file. -/
def testSlots (T : Image) (stW : List (Label × Nat × Label)) : List (Label × Nat × Label) :=
  proveImageAll.slots ++ execOnly.slots ++ T.slots ++ stW

/-- The relative jump tables that a test compares with the file. -/
def testJumps (T : Image) : List (Label × List Label) := proveImageAll.jumps ++ execOnly.jumps ++ T.jumps

/-- The tests as numbers: labels by `labelKey`. -/
structure Tests where
  parts : List (Nat × Nat × List UInt8)
  slots : List (Nat × Nat × Nat)
  jumps : List (Nat × List Nat)

/-- The tests of the certificate: the images, `targetImage`, `staticBytes`, `staticWords`. -/
def Tests.mk' (T : Image) (stB : List (Label × Nat × List UInt8)) (stW : List (Label × Nat × Label)) : Tests where
  parts := (testParts T stB).map fun p ↦ (labelKey p.1, p.2.1, p.2.2)
  slots := (testSlots T stW).map fun s ↦ (labelKey s.1, s.2.1, labelKey s.2.2)
  jumps := (testJumps T).map fun j ↦ (labelKey j.1, j.2.map labelKey)

def certTests : Tests := Tests.mk' targetImage staticBytes staticWords

/-- The bytes are equal, compared as numbers. -/
def eqB : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a.toNat b.toNat && eqB as bs
  | _, _ => false

/-- The bytes `bs` are those of `ps` from the offset `d`. -/
def eqFrom : List UInt8 → Nat → List UInt8 → Bool
  | ps, 0, bs => prefB bs ps
  | [], _ + 1, _ => false
  | _ :: ps, d + 1, bs => eqFrom ps d bs
where
  prefB : List UInt8 → List UInt8 → Bool
    | [], _ => true
    | b :: bs, a :: as => Nat.beq a.toNat b.toNat && prefB bs as
    | _ :: _, [] => false

/-- The item `i` at the offset `o` of the table `t` is reached by a test. -/
def tiedK (W : Tests) (t o : Nat) : PItem → Bool
  | .bytes bs => W.parts.any fun p ↦ Nat.beq p.1 t && Nat.ble p.2.1 o && Nat.ble (o + bs.length) (p.2.1 + p.2.2.length) &&
      eqFrom p.2.2 (o - p.2.1) bs
  | .sym l => W.slots.any fun s ↦ Nat.beq s.1 t && Nat.beq s.2.1 o && Nat.beq s.2.2 (labelKey l)
  | .rel32 l => Nat.beq (o % 4) 0 && W.jumps.any fun j ↦ Nat.beq j.1 t && j.2[o / 4]? == some (labelKey l)

/-- The items of the table `t` from the offset `o` that no test reaches: label, offset, size. -/
def untiedFrom (W : Tests) (t : Nat) : Nat → List PItem → List (Nat × Nat × Nat)
  | _, [] => []
  | o, i :: is => (if tiedK W t o i then [] else [(t, o, i.size)]) ++ untiedFrom W t (o + i.size) is

/-- The items of the tables that no test of `W` reaches. -/
def untiedW (W : Tests) (tabs : List (Label × List PItem)) : List (Nat × Nat × Nat) :=
  tabs.flatMap fun t ↦ untiedFrom W (labelKey t.1) 0 t.2

/-- The held tables: the relocated tables, the statics, and the tables that only a word of these names. -/
def heldTables : List (Label × List PItem) := pinnedRelro ++ pinnedTargets ++ pinnedData

/-- **What no test reaches** of the held tables, with the names of the labels: item, offset, size. -/
def untiedNamed : List (Label × Nat × Nat) := (untiedW certTests heldTables).map fun x ↦ (strK x.1, x.2.1, x.2.2)

/-- The tables in pieces of `n`: `untiedW` is empty on the whole if it is on each piece. -/
theorem untiedW_chunks (W : Tests) (n : Nat) :
    ∀ (k : Nat) (l : List (Label × List PItem)), l.length ≤ k * n →
      (∀ i, i * n < l.length → untiedW W ((l.drop (i * n)).take n) = []) → untiedW W l = [] := by
  intro k
  induction k with
  | zero =>
    intro l hl _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  | succ k ih =>
    intro l hl h
    by_cases hz : l.length = 0
    · have : l = [] := List.eq_nil_of_length_eq_zero hz
      subst this
      rfl
    · have e : l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
      have h0 := h 0 (by omega)
      simp only [Nat.zero_mul, List.drop_zero] at h0
      have h1 : untiedW W (l.drop n) = [] := by
        refine ih (l.drop n) (by rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega) fun i hi ↦ ?_
        have := h (i + 1) (by rw [List.length_drop] at hi; rw [Nat.succ_mul]; omega)
        rwa [show (i + 1) * n = n + i * n by rw [Nat.succ_mul]; omega, ← List.drop_drop] at this
      rw [e]
      unfold untiedW at *
      rw [List.flatMap_append, h0, h1]
      rfl

/-- **The items of the held tables that no test reaches**, as the statement lists them: none. A later entry here is a part of the held lists with no test. -/
def notTied : List (Label × Nat × Nat) := []

/-- The first byte of the first plain item of each table changed (a control of `untiedW`). -/
def flipFirst : List PItem → List PItem
  | .bytes (b :: bs) :: r => .bytes ((b ^^^ 1) :: bs) :: r
  | i :: r => i :: flipFirst r
  | [] => []

end

end ProverAsm.P02CertSrc
