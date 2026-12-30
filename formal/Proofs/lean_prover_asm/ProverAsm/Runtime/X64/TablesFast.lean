module

public import ProverAsm.Runtime.X64.FileFast
public import ProverAsm.Runtime.X64.CutTables
public import ProverAsm.Runtime.X64.LayoutShards
import all ProverAsm.Runtime.X64.StructFast
import all ProverAsm.Runtime.X64.LayoutShards
import all ProverAsm.Runtime.X64.StructGap
import ProverAsm.Heavy

/-!
# The checker on the read-only tables, by numbers

`verify_tables`: `verifyX64Elf` accepts a file with the tables `ts` alone, from a certified layout (`Part`, `lastOk`) and one test `cutK` for each table,
on the file in numbers (`Ctx`). `startOk_at`: a whole table is over the pieces from the place `i` on.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

@[expose] public section

/-- **Where the `k` bytes from `a` are in the file**, in a segment that is readable and not writable, off each relocation. -/
def roAt (C : Ctx) (a k : Nat) : Option Nat :=
  match C.frm.segs.find? fun s ↦ Nat.ble s.lo a && Nat.ble (a + k) s.hi with
  | some s =>
    bif s.rd && s.ro && (C.rels.hit a k).isEmpty && Nat.ble (s.off + (a - s.lo) + k) C.n then some (s.off + (a - s.lo)) else none
  | none => none

/-- The table `t` is in the file, as the checker asks. -/
def cutK (C : Ctx) (t : TabAt) : Bool :=
  match roAt C t.2 t.1.2.length with
  | some o => bytesK C.t o t.1.2
  | none => false

/-- The bytes `bs` begin the bytes `cs`. -/
def prefK : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | b :: bs, c :: cs => Nat.beq b.toNat c.toNat && prefK bs cs
  | _ :: _, [] => false

end

public section

variable {f : File} {C : Ctx}

private theorem find_mono {α : Type} {p q : α → Bool} (hqp : ∀ x, q x = true → p x = true) : ∀ {l : List α} {x : α}, l.find? p = some x →
    q x = true → l.find? q = some x
  | [], _, h, _ => by cases h
  | y :: l, x, h, hx => by
    rw [List.find?_cons] at h ⊢
    cases hp : p y with
    | true =>
      rw [hp] at h
      obtain rfl := Option.some.inj h
      rw [hx]
    | false =>
      rw [hp] at h
      have : q y = false := by
        cases hq : q y with
        | false => rfl
        | true => rw [hqp y hq] at hp; cases hp
      rw [this]
      exact find_mono hqp h hx

/-- What the checker reads for a table, from its test. -/
theorem cutK_ok (h : FileTab f C) {t : TabAt} (ht : cutK C t = true) : f.isReadOnly t.2 t.1.2.length = true ∧
    f.noRelasInRange t.2 t.1.2.length = true ∧ ∃ s, f.vaddrToSlice t.2 t.1.2.length = some s ∧ s.data.toList = t.1.2 := by
  obtain ⟨⟨l, bs⟩, a⟩ := t
  unfold cutK roAt at ht
  dsimp only at ht ⊢
  have hs : C.frm.segs = f.loadSegments.map segOf := by rw [← h.frame]; rfl
  rw [hs, List.find?_map] at ht
  have hg : ((fun s : Seg ↦ Nat.ble s.lo a && Nat.ble (a + bs.length) s.hi) ∘ segOf) =
      fun p : Phdr ↦ decide (p.pVaddr ≤ a) && decide (a + bs.length ≤ p.pVaddr + p.pFilesz) := by
    funext p
    simp only [Function.comp_apply, segOf, ← Nat.ble_eq, Bool.decide_eq_true]
  rw [hg] at ht
  cases e : f.loadSegments.find? fun p ↦ decide (p.pVaddr ≤ a) && decide (a + bs.length ≤ p.pVaddr + p.pFilesz) with
  | none =>
    rw [e] at ht
    cases ht
  | some p =>
    rw [e] at ht
    dsimp only [Option.map_some] at ht
    cases hc : (segOf p).rd && (segOf p).ro && (C.rels.hit a bs.length).isEmpty &&
        Nat.ble ((segOf p).off + (a - (segOf p).lo) + bs.length) C.n with
    | false =>
      rw [hc] at ht
      cases ht
    | true =>
      rw [hc, Bool.cond_true] at ht
      dsimp only at ht
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      simp only [segOf] at h1 h2 h4 ht
      have hsz : p.pOffset + (a - p.pVaddr) + bs.length ≤ f.bytes.size := by rw [h.size_eq]; exact h4
      have hp := List.find?_some e
      have hf : f.findLoadSegment a bs.length = some p := by
        unfold File.findLoadSegment
        refine find_mono (fun x hx ↦ (Bool.and_eq_true_iff.mp hx).1) e ?_
        rw [hp, decide_eq_true hsz]
        rfl
      refine ⟨?_, h.free_of h3, (f.bytes.extract (p.pOffset + (a - p.pVaddr)) (p.pOffset + (a - p.pVaddr) + bs.length)), ?_, ?_⟩
      · unfold File.isReadOnly File.vaddrFlags
        rw [hf]
        exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩
      · unfold File.vaddrToSlice
        rw [hf]
        dsimp only
        unfold sliceBytes
        rw [ite_eq_left hsz]
      · rw [h.extract_eq h4]
        exact bytesK_eq ht

/-! ## The layout of the tables alone -/

variable {S A : KTree} {fs : List FnAt} {ts : List TabAt} {X : List (FlatSec Instr ConstExpr)} {i j n : Nat}

/-- The tables of a certified layout are a right layout alone. -/
theorem structural_tables (h : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n) (hl : lastOk S A i j n = true) :
    (layOf [] ts).structuralOk (specOf [] ts) = true := by
  have hdn := h.dirs
  have hB := struct_of_part h hl
  rw [dirCount_append, dirCount_append] at hdn
  simp only [structFast, Bool.and_eq_true, Nat.ble_eq] at hB
  obtain ⟨⟨⟨⟨o1, d1⟩, s1⟩, c1⟩, a1⟩ := hB
  have hp := ord_of_tree (Nat.le_trans (length_le_dirCount _) d1) s1 c1
  have hn := isTab_nodup a1
  rw [dirCount_append, dirCount_append] at d1
  rw [codeTab_append, codeTab_append, List.map_append, List.map_append] at hn
  rw [← X64ElfLayout.structuralOkExt_nil]
  refine structural_of_facts (secs := ts.map tabSec) (by simp [layOf, specOf]) (by simp [layOf, specOf]) (by simp [layOf, specOf]) ?_
    (fun s hs ↦ List.all_eq_true.mp o1 s (List.mem_append_right _ (List.mem_append_left _ hs))) (by omega) ?_ ?_
  · rw [raw_eq, List.map_nil, List.nil_append, List.append_nil]
  · exact (List.pairwise_append.mp (List.pairwise_append.mp hp).2.1).1
  · exact (List.nodup_append.mp (List.nodup_append.mp hn).2.1).1

/-! ## The checker -/

private theorem forIn_ok {ε α : Type} {f : α → PUnit → Except ε (ForInStep PUnit.{1})} : ∀ {xs : List α},
    (∀ x ∈ xs, f x ⟨⟩ = .ok (.yield ⟨⟩)) → forIn xs ⟨⟩ f = .ok ⟨⟩
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.forIn_cons, h x List.mem_cons_self]
    exact forIn_ok fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

private theorem zip_tabs : ∀ ts : List TabAt, (ts.map (·.1)).zip (ts.map (·.2)) = ts
  | [] => rfl
  | t :: ts => by rw [List.map_cons, List.map_cons, List.zip_cons_cons, zip_tabs ts]

/-- **The checker accepts the file with the tables alone.** -/
theorem verify_tables {bs : ByteArray} (hp : NativeRustc.Binary.Elf64.parse bs = .ok f) (h : FileTab f C) (hm : f.ehdr.eMachine = EM_X86_64)
    (hd : f.loadSegmentsDisjoint = true) (hs : f.hasNonExecStack = true) (hX : (layOf [] ts).structuralOk (specOf [] ts) = true)
    (ht : ts.all (cutK C) = true) : verifyX64Elf (specOf [] ts) bs (layOf [] ts) = .ok () := by
  have key : ∀ t ∈ ts, _ := fun t hm ↦ cutK_ok h (List.all_eq_true.mp ht t hm)
  unfold verifyX64Elf
  rw [hX]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold verifyX64ElfBytes
  rw [hp]
  simp only [specOf, layOf, List.map_nil, List.zip_nil_left, zip_tabs, bind, Except.bind, pure, Except.pure, hm, hd, hs, bne_self_eq_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.forIn_nil]
  rw [forIn_ok fun t hm ↦ ?_]
  obtain ⟨h1, h2, s, h3, h4⟩ := key t hm
  simp only [h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]

/-- A test of the elements from `a` on, from the next `s` and the rest. -/
theorem all_step {α : Type} {p : α → Bool} {l : List α} {a s : Nat} (h : ((l.drop a).take s).all p = true) (h' : (l.drop (a + s)).all p = true) :
    (l.drop a).all p = true := by
  rw [← List.take_append_drop s (l.drop a), List.all_append, h, List.drop_drop, h']
  rfl

/-! ## The whole tables -/

theorem prefK_ok : ∀ {bs cs : List UInt8}, prefK bs cs = true → bs.isPrefixOf cs = true
  | [], _, _ => by simp
  | b :: bs, c :: cs, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [List.isPrefixOf_cons_cons, prefK_ok h2, UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h1)]
    simp
  | _ :: _, [], h => by cases h

/-- A whole table over the pieces from the place `i` on. -/
theorem startOk_at {w : (Label × List UInt8) × Nat} {t : TabAt} {r : AtAddrs} : ∀ {c : AtAddrs} {i : Nat}, c.drop i = t :: r → t.1.1 = w.1.1 →
    Nat.beq t.2 w.2 = true → prefK w.1.2 (chain w.2 (t :: r)) = true → startOk w c = true
  | [], i, h, _, _, _ => by rw [List.drop_nil] at h; cases h
  | x :: c, 0, h, h1, h2, h3 => by
    rw [List.drop_zero] at h
    rw [h]
    unfold startOk
    rw [h1, h2, prefK_ok h3]
    simp
  | x :: c, i + 1, h, h1, h2, h3 => by
    unfold startOk
    rw [startOk_at (c := c) (i := i) h h1 h2 h3, Bool.or_true]

end

#guard_axioms structural_tables
#guard_axioms verify_tables
#guard_axioms startOk_at

end ProverAsm.Runtime.X64
