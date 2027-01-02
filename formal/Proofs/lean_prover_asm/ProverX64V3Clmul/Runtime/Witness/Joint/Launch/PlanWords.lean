import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Objs
import ProverX64V3Clmul.Execute.ExecOnce.RowsHeld
import ProverX64V3Clmul.Execute.ExecOnce.WalkKit
import ProverAsm.Heavy

/-!
# The loop's plan as words in memory

The plan `thePlan`, its program and the 22 entries of its stream lie in one block `pl` of 2128 bytes, and a second plan, `kPlan`, whose one op is a `KECCAK`, after them.

- `pW`: the block's words; `plR`: its bytes; `plH`: the plan's pointers;
- **`plan_of`**: the walk's kit whose shared reads are `plR` takes the plan from there; `entries_of`: and the stream's entries.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Plan PlanWF Op)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.ExecOnce
open Cells1216 (wf)

/-- The plan's block. -/
abbrev pl : BitVec 64 := 0x10400010#64
/-- A lane of a word of the field. -/
def lanes (v : E) (r : Nat) : BitVec 64 := if r = 0 then v.c0.lane.toBitVec else if r = 1 then v.c1.lane.toBitVec else v.c2.lane.toBitVec

/-- The second plan's place in the block, after the entries. -/
abbrev kpl : BitVec 64 := 0x10400760#64

/-- **The second plan's words**: its header, its program (one op, no function, no line), a `KECCAK`, the list's number `0`: it has no hint. -/
def kW (j : Nat) : BitVec 64 :=
  match j with
  | 1 => kpl + 200#64 | 2 => 1 | 4 => 8 | 7 => 8 | 9 => kpl + 80#64
  | 11 => kpl + 152#64 | 12 => 1 | 14 => 8 | 17 => 8
  | 19 => BitVec.ofNat 64 (5 + 2 ^ 40) | 20 => BitVec.ofNat 64 (2 ^ 32) | 21 => BitVec.ofNat 64 (2 + 3 * 2 ^ 32) | 22 => BitVec.ofNat 64 (4 + 5 * 2 ^ 32) | 23 => BitVec.ofNat 64 (6 + 7 * 2 ^ 32)
  | 24 => BitVec.ofNat 64 (8 + 9 * 2 ^ 32) | _ => 0

/-- The block's words: the plan's header, its program (one op, no function, no line), the list, its hint, the op, the list's number, the hint's stream, the entries' headers, the entries, the second plan. -/
def pW (j : Nat) : BitVec 64 :=
  if 234 ≤ j then kW (j - 234) else
  if 102 ≤ j then lanes ((ent ((j - 102) / 6)).getD ((j - 102) % 6 / 3) 0) ((j - 102) % 6 % 3) else
  if 36 ≤ j then (if (j - 36) % 3 = 1 then pl + BitVec.ofNat 64 (816 + 48 * ((j - 36) / 3)) else 2) else
  match j with
  | 1 => pl + 272#64 | 2 => 1 | 4 => pl + 152#64 | 5 => 1 | 7 => pl + 280#64 | 8 => 1 | 9 => pl + 80#64
  | 11 => pl + 224#64 | 12 => 1 | 14 => 8 | 17 => 8
  | 19 => pl + 184#64 | 20 => 1
  | 23 => 6 | 24 => 2 | 28 => 4 | 29 => BitVec.ofNat 64 (2 ^ 32) | 34 => 1 | _ => 0

/-- The block's bytes. -/
def plR (q : BitVec 64) : Prop := InRange pl 2128 q

/-- The plan's pointers. -/
def plH : PlanHdr := ⟨pl + 272#64, fun _ ↦ 1, pl + 152#64, 1, fun _ ↦ pl + 184#64, fun _ ↦ 0, pl + 280#64, 1, pl + 80#64, pl + 224#64⟩

section
variable {d : DataMem}

private theorem at_eq {a : BitVec 64} (o : Nat) (ha : a = pl + BitVec.ofNat 64 o) (_ : o < 2128) : a.toNat = 0x10400010 + o := by
  subst ha
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A part of a word of the block. -/
private theorem wd (h : Has d (pl, 2128, wf pW)) {a : BitVec 64} (o m : Nat) {v : Nat} (ha : a = pl + BitVec.ofNat 64 o) (h1 : o % 8 + m ≤ 8) (h2 : o / 8 * 8 + 8 ≤ 2128)
    (hv : (pW (o / 8)).toNat / 256 ^ (o % 8) % 256 ^ m = v) : WordAt d a m v := by
  have := has_part h (o / 8) (o % 8) m h1 (by omega) hv
  rwa [Nat.div_add_mod, ← ha] at this

/-- Bytes of the block. -/
private theorem rd {a : BitVec 64} (o n : Nat) (ha : a = pl + BitVec.ofNat 64 o) (h0 : 0 < n) (hn : o + n ≤ 2128) : NoWrap a n ∧ ∀ j < n, plR (a + BitVec.ofNat 64 j) := by
  have e := at_eq o ha (by omega)
  refine ⟨by unfold NoWrap; omega, fun j hj ↦ ?_⟩
  unfold plR InRange
  rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

private theorem mp (h : Has d (pl, 2128, wf pW)) {a : BitVec 64} (o n : Nat) (ha : a = pl + BitVec.ofNat 64 o) (hn : o + n ≤ 2128) : Mapped d a n := fun j hj ↦ by
  rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add, h (o + j) (by show o + j < 2128; omega)]
  rfl

theorem plan_lists {pc : Nat} {l : ProverAsm.Model.Execute.HintList} (h : thePlan.lists pc = some l) : pc = 0 ∧ l = ⟨[(theHint, 0)], some 0⟩ := by
  have h : (if pc = 0 then some (⟨[(theHint, 0)], some 0⟩ : ProverAsm.Model.Execute.HintList) else none) = some l := h
  split at h
  · rename_i h0
    cases h
    exact ⟨h0, rfl⟩
  · cases h

theorem planWF : PlanWF thePlan where
  hints pc l h x hx := by
    obtain ⟨-, rfl⟩ := plan_lists h
    obtain rfl : x = (theHint, 0) := by simpa using hx
    exact trivial
  noPrint pc l h x hx := by
    obtain ⟨-, rfl⟩ := plan_lists h
    obtain rfl : x = (theHint, 0) := by simpa using hx
    rfl
  streams pc l h := by
    obtain ⟨-, rfl⟩ := plan_lists h
    refine ⟨fun x hx _ ↦ ?_, fun s hs ↦ ?_⟩
    · obtain rfl : x = (theHint, 0) := by simpa using hx
      exact Nat.one_pos
    · cases hs
      exact Nat.one_pos

/-- **The plan is in the block.** -/
theorem planShared_of (h : Has d (pl, 2128, wf pW)) : PlanShared plR d pl thePlan plH := by
  have one : ∀ {pc : Nat}, pc < thePlan.prog.size → pc = 0 := fun hp ↦ Nat.lt_one_iff.1 hp
  have hint0 : ∀ {i : Nat}, i < [(theHint, 0)].length → i = 0 := fun hi ↦ Nat.lt_one_iff.1 hi
  have s2 : WordAt d (pl + 80#64 + 40#64) 8 0 := wd h 120 8 (by decide) (by decide) (by decide) rfl
  have s4 : WordAt d (pl + 80#64 + 64#64) 8 0 := wd h 144 8 (by decide) (by decide) (by decide) rfl
  exact {
    layout := {
      atPtr := wd h 8 8 rfl (by decide) (by decide) rfl
      atLen := wd h 16 8 rfl (by decide) (by decide) rfl
      listsPtr := wd h 32 8 rfl (by decide) (by decide) rfl
      listsLen := wd h 40 8 rfl (by decide) (by decide) rfl
      streamsPtr := wd h 56 8 rfl (by decide) (by decide) rfl
      streamsLen := wd h 64 8 rfl (by decide) (by decide) rfl
      program := wd h 72 8 rfl (by decide) (by decide) rfl
      opsPtr := wd h 88 8 (by decide) (by decide) (by decide) rfl
      opsLen := wd h 96 8 (by decide) (by decide) (by decide) rfl
      atEntry := fun pc hp ↦ by
        obtain rfl := one hp
        refine ⟨wd h 272 4 (by decide) (by decide) (by decide) rfl, ?_⟩
        show 0 < 1 ∧ 1 ≤ 1 ∧ ListAt hintFields d (pl + 152#64 + BitVec.ofNat 64 (32 * (1 - 1))) (pl + 280#64) 1 (pl + 184#64) 0 ⟨[(theHint, 0)], some 0⟩
        refine ⟨by decide, by decide, ?_⟩
        exact {
          ptr := wd h 152 8 (by decide) (by decide) (by decide) rfl
          len := wd h 160 8 (by decide) (by decide) (by decide) rfl
          firstW := wd h 168 8 (by decide) (by decide) (by decide) rfl
          fits := by decide
          hint := fun i hi ↦ by
            obtain rfl := hint0 hi
            exact ⟨wd h 184 4 (by decide) (by decide) (by decide) rfl, ⟨wd h 188 4 (by decide) (by decide) (by decide) rfl, wd h 192 4 (by decide) (by decide) (by decide) rfl⟩,
              mp h 184 40 (by decide) (by decide), wd h 280 4 (by decide) (by decide) (by decide) rfl⟩
          mark := wd h 176 4 (by decide) (by decide) (by decide) rfl
          markLt := fun m hm ↦ by
            cases hm
            decide }
      ops := fun i hi ↦ by
        obtain rfl := one hi
        exact ⟨wd h 224 1 (by decide) (by decide) (by decide) rfl, mp h 224 48 (by decide) (by decide), wd h 228 4 (by decide) (by decide) (by decide) rfl,
          wd h 232 4 (by decide) (by decide) (by decide) rfl, wd h 236 4 (by decide) (by decide) (by decide) rfl⟩
      nonempty := Nat.one_pos
      fits := by show 1 < 2 ^ 32; decide }
    sites := ⟨8, 0, 8, 0, wd h 112 8 (by decide) (by decide) (by decide) rfl, s2, wd h 136 8 (by decide) (by decide) (by decide) rfl, s4, mp h 112 40 (by decide) (by decide),
      (rd 112 40 (by decide) (by decide) (by decide)).1, fun i hi ↦ absurd hi (Nat.not_lt_zero i), by unfold NoWrap; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero i), by unfold NoWrap; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    sitesReads := fun q hq ↦ by
      rcases hq with ⟨j, hj, rfl⟩ | ⟨fp, fl, lp, ll, -, h2, -, h4, hq⟩
      · exact (rd 112 40 (by decide) (by decide) (by decide)).2 j hj
      · obtain rfl : fl = 0 := h2.2.symm.trans s2.2
        obtain rfl : ll = 0 := h4.2.symm.trans s4.2
        rcases hq with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ | ⟨i, hi, -⟩
        · omega
        · omega
        · omega
    hints := fun pc l hl i hi ↦ by
      obtain ⟨rfl, rfl⟩ := plan_lists hl
      obtain rfl := hint0 hi
      exact rd 184 40 (by decide) (by decide) (by decide)
    sids := fun pc l hl i hi ↦ by
      obtain ⟨rfl, rfl⟩ := plan_lists hl
      obtain rfl := hint0 hi
      exact rd 280 4 (by decide) (by decide) (by decide)
    refs := fun pc l hl i hi p hp ↦ by
      obtain ⟨rfl, rfl⟩ := plan_lists hl
      obtain rfl := hint0 hi
      exact hp.elim
    ops := fun i hi ↦ by
      obtain rfl := one hi
      exact rd 224 48 (by decide) (by decide) (by decide)
    ats := fun pc hp ↦ by
      obtain rfl := one hp
      exact rd 272 4 (by decide) (by decide) (by decide)
    lists := fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
      exact rd 152 28 (by decide) (by decide) (by decide)
    prog := rd 88 16 (by decide) (by decide) (by decide)
    size := by show 1 + 2 < ProverAsm.Model.Hints.maxIndex; decide
    hdr := rd 8 72 rfl (by decide) (by decide) }

/-- The block's bytes again, in a memory that agrees on them. -/
theorem has_plR {d' : DataMem} (h : Has d (pl, 2128, wf pW)) (hag : ∀ p, plR p → d'.get? p = d.get? p) : Has d' (pl, 2128, wf pW) := fun i hi ↦ by
  have hr := (rd (a := pl) 0 2128 (by decide) (by decide) (by decide)).2 i hi
  exact (hag _ hr).trans (h i hi)

/-- **The kit takes the plan.** -/
theorem plan_of (h : Has d (pl, 2128, wf pW)) (prog : LeanVM.Semantics.LeanIsaProgram) : (fixedKit plR rowsHeld).Shared d pl thePlan prog plH := fun _ hag ↦ planShared_of (has_plR h hag)

theorem entry_at {j : Nat} (hj : j < ents.size) : ents[j] = ent j := by
  simp only [ents, Array.getElem_ofFn]

/-- **The kit takes the stream's entries**, `k` of them taken. -/
theorem entries_of (h : Has d (pl, 2128, wf pW)) (k : Nat) : (fixedKit plR rowsHeld).Entries d (pl + 288#64, 22) ⟨some ents, k⟩ := by
  intro d' hag es he j hj
  cases he
  have h := has_plR h hag
  have hsz : j < 22 := by unfold ents at hj; rwa [Array.size_ofFn] at hj
  rw [entry_at hj]
  have hd : ∀ o, pl + 288#64 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o = pl + BitVec.ofNat 64 (288 + 24 * j + o) := fun o ↦ by
    rw [show (288#64 : BitVec 64) = BitVec.ofNat 64 288 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]
  have hd0 : pl + 288#64 + BitVec.ofNat 64 (24 * j) = pl + BitVec.ofNat 64 (288 + 24 * j) := by simpa using hd 0
  have w : ∀ r < 3, pW (36 + 3 * j + r) = if r = 1 then pl + BitVec.ofNat 64 (816 + 48 * j) else 2 := fun r hr ↦ by
    unfold pW
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (36 + 3 * j + r - 36) % 3 = r by omega, show (36 + 3 * j + r - 36) / 3 = j by omega]
  have hv := has_vec h (288 + 24 * j) ⟨2, pl + BitVec.ofNat 64 (816 + 48 * j)⟩ 2 (by omega) (by omega)
    (by rw [show (288 + 24 * j) / 8 = 36 + 3 * j + 0 by omega, w 0 (by decide)]; rfl) (by rw [show (288 + 24 * j) / 8 + 1 = 36 + 3 * j + 1 by omega, w 1 (by decide)]; rfl)
    (by rw [show (288 + 24 * j) / 8 + 2 = 36 + 3 * j + 2 by omega, w 2 (by decide)]; rfl) (Nat.le_refl _)
  refine ⟨⟨2, pl + BitVec.ofNat 64 (816 + 48 * j)⟩, by rw [hd0]; exact hv, (rd (288 + 24 * j) 24 hd0 (by decide) (by omega)).1, (rd (288 + 24 * j) 24 hd0 (by decide) (by omega)).2,
    (rd (816 + 48 * j) 48 rfl (by decide) (by omega)).1, fun v hv ↦ ?_⟩
  have hv2 : v < 2 := hv
  have e : ∀ o, pl + BitVec.ofNat 64 (816 + 48 * j) + BitVec.ofNat 64 (24 * v) + BitVec.ofNat 64 o = pl + BitVec.ofNat 64 (816 + 48 * j + 24 * v + o) := fun o ↦ by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]
  have e0 : pl + BitVec.ofNat 64 (816 + 48 * j) + BitVec.ofNat 64 (24 * v) = pl + BitVec.ofNat 64 (816 + 48 * j + 24 * v) := by simpa using e 0
  have wl : ∀ r < 3, pW (102 + 6 * j + 3 * v + r) = lanes (ent j)[v] r := fun r hr ↦ by
    unfold pW
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (102 + 6 * j + 3 * v + r - 102) / 6 = j by omega, show (102 + 6 * j + 3 * v + r - 102) % 6 / 3 = v by omega,
      show (102 + 6 * j + 3 * v + r - 102) % 6 % 3 = r by omega]
    exact congrArg (lanes · r) (List.getD_eq_getElem _ _ hv)
  have hw : ∀ r < 3, WordAt d' (pl + BitVec.ofNat 64 (816 + 48 * j) + BitVec.ofNat 64 (24 * v) + BitVec.ofNat 64 (8 * r)) 8 (lanes (ent j)[v] r).toNat := fun r hr ↦ by
    rw [e]
    exact has_word h _ _ (by omega) (by omega) (by rw [show (816 + 48 * j + 24 * v + 8 * r) / 8 = 102 + 6 * j + 3 * v + r by omega, wl r hr])
  have h0 := hw 0 (by decide)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨⟨h0, hw 1 (by decide), hw 2 (by decide)⟩, (rd (816 + 48 * j + 24 * v) 24 e0 (by decide) (by omega)).2⟩

/-! ## The second plan -/

/-- **The second plan**: one `KECCAK` with no hint, on the same stream. -/
def kPlan : Plan where
  prog := #[.keccak #v[0, 1, 2, 3] 4 5 6 7 #v[8, 9] ⟨⟨false, false, false, false, true, none⟩, rfl⟩]
  mainFrame := 0
  lists _ := none
  streams := #[⟨some ents, 0⟩]

/-- Its pointers. -/
def kH : PlanHdr := ⟨kpl + 200#64, fun _ ↦ 0, 8, 0, fun _ ↦ 8, fun _ ↦ 0, 8, 0, kpl + 80#64, kpl + 152#64⟩

theorem kWF : PlanWF kPlan := ⟨fun _ _ h ↦ (nomatch h), fun _ _ h ↦ (nomatch h), fun _ _ h ↦ (nomatch h)⟩

/-- **The second plan is in the block.** -/
theorem kShared_of (h : Has d (pl, 2128, wf pW)) : PlanShared plR d kpl kPlan kH := by
  have one : ∀ {pc : Nat}, pc < kPlan.prog.size → pc = 0 := fun hp ↦ Nat.lt_one_iff.1 hp
  have s2 : WordAt d (kpl + 80#64 + 40#64) 8 0 := wd h 1992 8 (by decide) (by decide) (by decide) (by decide +kernel)
  have s4 : WordAt d (kpl + 80#64 + 64#64) 8 0 := wd h 2016 8 (by decide) (by decide) (by decide) (by decide +kernel)
  exact {
    layout := {
      atPtr := wd h 1880 8 (by decide) (by decide) (by decide) (by decide +kernel)
      atLen := wd h 1888 8 (by decide) (by decide) (by decide) (by decide +kernel)
      listsPtr := wd h 1904 8 (by decide) (by decide) (by decide) (by decide +kernel)
      listsLen := wd h 1912 8 (by decide) (by decide) (by decide) (by decide +kernel)
      streamsPtr := wd h 1928 8 (by decide) (by decide) (by decide) (by decide +kernel)
      streamsLen := wd h 1936 8 (by decide) (by decide) (by decide) (by decide +kernel)
      program := wd h 1944 8 (by decide) (by decide) (by decide) (by decide +kernel)
      opsPtr := wd h 1960 8 (by decide) (by decide) (by decide) (by decide +kernel)
      opsLen := wd h 1968 8 (by decide) (by decide) (by decide) (by decide +kernel)
      atEntry := fun pc hp ↦ by
        obtain rfl := one hp
        exact ⟨wd h 2072 4 (by decide) (by decide) (by decide) (by decide +kernel), rfl⟩
      ops := fun i hi ↦ by
        obtain rfl := one hi
        refine ⟨wd h 2024 1 (by decide) (by decide) (by decide) (show (pW (2024 / 8)).toNat / 256 ^ (2024 % 8) % 256 ^ 1 = 5 by decide +kernel), mp h 2024 48 (by decide) (by decide), ?_⟩
        exact ⟨⟨wd h 2025 1 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2026 1 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2027 1 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2028 1 (by decide) (by decide) (by decide) (by decide +kernel),
            wd h 2029 1 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2030 1 (by decide) (by decide) (by decide) (by decide +kernel), fun _ h ↦ (nomatch h)⟩,
          wd h 2032 4 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2036 4 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2040 4 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2044 4 (by decide) (by decide) (by decide) (by decide +kernel),
          wd h 2048 4 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2052 4 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2056 4 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2060 4 (by decide) (by decide) (by decide) (by decide +kernel),
          wd h 2064 4 (by decide) (by decide) (by decide) (by decide +kernel), wd h 2068 4 (by decide) (by decide) (by decide) (by decide +kernel)⟩
      nonempty := Nat.one_pos
      fits := by show 1 < 2 ^ 32; decide }
    sites := ⟨8, 0, 8, 0, wd h 1984 8 (by decide) (by decide) (by decide) (by decide +kernel), s2, wd h 2008 8 (by decide) (by decide) (by decide) (by decide +kernel), s4, mp h 1984 40 (by decide) (by decide),
      (rd 1984 40 (by decide) (by decide) (by decide)).1, fun i hi ↦ absurd hi (Nat.not_lt_zero i), by unfold NoWrap; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero i), by unfold NoWrap; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    sitesReads := fun q hq ↦ by
      rcases hq with ⟨j, hj, rfl⟩ | ⟨fp, fl, lp, ll, -, h2, -, h4, hq⟩
      · exact (rd 1984 40 (by decide) (by decide) (by decide)).2 j hj
      · obtain rfl : fl = 0 := h2.2.symm.trans s2.2
        obtain rfl : ll = 0 := h4.2.symm.trans s4.2
        rcases hq with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ | ⟨i, hi, -⟩
        · omega
        · omega
        · omega
    hints := fun _ _ hl ↦ (nomatch hl)
    sids := fun _ _ hl ↦ (nomatch hl)
    refs := fun _ _ hl ↦ (nomatch hl)
    ops := fun i hi ↦ by
      obtain rfl := one hi
      exact rd 2024 48 (by decide) (by decide) (by decide)
    ats := fun pc hp ↦ by
      obtain rfl := one hp
      exact rd 2072 4 (by decide) (by decide) (by decide)
    lists := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    prog := rd 1960 16 (by decide) (by decide) (by decide)
    size := by show 1 + 2 < ProverAsm.Model.Hints.maxIndex; decide
    hdr := rd 1880 72 (by decide) (by decide) (by decide) }

/-- **The kit takes the second plan.** -/
theorem kPlan_of (h : Has d (pl, 2128, wf pW)) (prog : LeanVM.Semantics.LeanIsaProgram) : (fixedKit plR rowsHeld).Shared d kpl kPlan prog kH := fun _ hag ↦ kShared_of (has_plR h hag)

/-- The stream has no name. -/
theorem name_of {st en : BitVec 64} {k : Nat} (h : Has d (st, 40, wf (stW en k))) : SegWalk.StreamNameIn plR d st :=
  ⟨1, 0, has_word0 h (by decide) rfl, has_word h 8 0 rfl (by decide) rfl, by decide, by unfold NoWrap; decide, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩

/-- No long text is in the block. -/
theorem noLong_plR : SegWalk.NoLong plR := fun a n hn h ↦ Classical.byContradiction fun hge ↦ by
  have h0 := h 0 (by omega)
  have h1 := h 2128 (by omega)
  unfold plR InRange at h0 h1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  rw [show a + BitVec.ofNat 64 2128 - pl = (a - pl) + BitVec.ofNat 64 2128 by bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

end

#guard_axioms planWF
#guard_axioms plan_of
#guard_axioms kPlan_of
#guard_axioms entries_of
#guard_axioms name_of
#guard_axioms noLong_plR

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
