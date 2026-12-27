module

public import ProverAsm.Witness.PlaceCells
import ProverAsm.Heavy

/-!
# A host with one more program after the windows

`placeHost` has functions whose labels follow the ingested naming. The C library of the witness has many symbols and
other names. So it is one more program `lib` after the windows. Each address of `placeHost` stays the same.

- `LibOk`: the premises on the labels, all of them checks.
- `lib_fn`, `lib_data`, `lib_cell`: what `placeHost` has.
- `lib_part`: a part of `lib` is placed.
-/

namespace ProverAsm.Witness.LibHost

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.PlaceCells ProverAsm.Witness.ImageWindows

@[expose] public section

/-! ## More code after a program changes no address -/

section Ext

variable {p q : Program} {hb : bytes p < 2 ^ 64} {hb' : bytes (p ++ q) < 2 ^ 64}

theorem infix_left {F : List Directive} {k : Nat} (h : F.IsInfixAt p k) : F.IsInfixAt (p ++ q) k := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t ++ List.drop (k - p.length) q, ?_⟩
  rw [List.drop_append, ← ht, List.append_assoc]

theorem infix_right {F : List Directive} {j : Nat} (h : F.IsInfixAt q j) : F.IsInfixAt (p ++ q) (p.length + j) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.nil_append, ht]

theorem label_index {l : Label} (h : l ∈ progLabels p) : ∃ j : Nat, p[j]? = some (.label l) := by
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.mp h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
  refine ⟨j, hj.trans (congrArg some ?_)⟩
  cases d with
  | label a => exact congrArg Kraken.Directive.label (Option.some.inj he)
  | _ => exact absurd he (by simp [labelOf])

theorem ext_addr (hn : (progLabels (p ++ q)).Nodup) {l : Label} (h : l ∈ progLabels p) :
    @addrOf (@instLabelsOfHost (seqHost (p ++ q) hb')) l = @addrOf (@instLabelsOfHost (seqHost p hb)) l := by
  obtain ⟨j, hj⟩ := label_index h
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  have hn' : (progLabels p).Nodup := by
    rw [progLabels_append] at hn
    exact (List.pairwise_append.mp hn).1
  have hj' : (p ++ q)[j]? = some (.label l) := (List.getElem?_append_left hlt).trans hj
  have ht : (p ++ q).take j = p.take j := List.take_append_of_le_length (Nat.le_of_lt hlt)
  have e := (seq_label (hb := hb') hn hj').trans (congrArg (fun r ↦ Int64.ofNat (bytes r)) ht)
  exact congrArg (·.toBitVec) (e.trans (seq_label (hb := hb) hn' hj).symm)

end Ext

/-! ## The host -/

/-- The premises on the labels: the functions' owners are different, and none of them owns a data label or a label of
`lib`; the labels of `lib` are different, and none is a data label. -/
structure LibOk (fs : List Fn) (L : List Label) (lib : Program) : Prop where
  own : (fs.flatMap (·.own)).Nodup
  data : ∀ l ∈ L, ownOf l ∉ fs.flatMap (·.own)
  nodup : (progLabels lib).Nodup
  code : ∀ l ∈ progLabels lib, ownOf l ∉ fs.flatMap (·.own)
  off : ∀ l ∈ progLabels lib, l ∉ L

variable {fs : List Fn} {L : List Label} {lib : Program}

theorem lib_lt (hb : bytes (joined fs) ≤ dataAt) (hL : L.length ≤ 2 ^ 20) (hl : bytes lib ≤ 2 ^ 20) :
    bytes (placeProg fs L ++ lib) < 2 ^ 64 := by
  have h0 : dataAt = 0x1000000 := rfl
  rw [bytes_append, place_bytes hb]
  omega

/-- **The host** of the functions `fs`, the data labels `L` and the program `lib`. -/
@[instance_reducible]
def libHost (fs : List Fn) (L : List Label) (lib : Program) (hb : bytes (joined fs) ≤ dataAt) (hL : L.length ≤ 2 ^ 20)
    (hl : bytes lib ≤ 2 ^ 20) : Host :=
  seqHost (placeProg fs L ++ lib) (lib_lt hb hL hl)

theorem place_labels {l : Label} (h : l ∈ progLabels (placeProg fs L)) : l ∈ progLabels (joined fs) ∨ l ∈ L := by
  unfold placeProg at h
  rw [progLabels_append] at h
  refine (List.mem_append.mp h).imp id fun h => ?_
  have h : l ∈ progLabels (windows [] L) := h
  exact (windows_mem h).1

theorem labels_code {l : Label} (h : l ∈ progLabels (joined fs)) : l ∈ progLabels (placeProg fs L) := by
  unfold placeProg
  rw [progLabels_append]
  exact List.mem_append_left _ h

theorem labels_data {l : Label} (h : l ∈ L) : l ∈ progLabels (placeProg fs L) := by
  obtain ⟨Q, R, h1, -⟩ := windows_split (seen := []) h List.not_mem_nil
  have hw : l ∈ progLabels (windows [] L) := by
    rw [h1, progLabels_append]
    exact List.mem_append_right _ (List.mem_cons_self (a := l) (l := progLabels R))
  unfold placeProg
  rw [progLabels_append]
  exact List.mem_append_right _ hw

theorem lib_nodup (h : LibOk fs L lib) : (progLabels (placeProg fs L ++ lib)).Nodup := by
  rw [progLabels_append]
  refine List.pairwise_append.mpr ⟨place_nodup h.own h.data, h.nodup, fun l hl l' hl' he => ?_⟩
  subst he
  exact (place_labels hl).elim (fun hc => h.code l hl' (joined_owned hc)) (h.off l hl')

section Host

variable (hb : bytes (joined fs) ≤ dataAt) (hL : L.length ≤ 2 ^ 20) (hl : bytes lib ≤ 2 ^ 20) (h : LibOk fs L lib)

include h

/-- **Each function is placed.** -/
theorem lib_fn {f : Fn} (hf : f ∈ fs) : ∃ k, @NativeRustcX64.Placed (libHost fs L lib hb hL hl) f.code k := by
  obtain ⟨k, hk⟩ := place_placed hb hL h.own h.data hf
  exact ⟨k, seq_placed (lib_nodup h) (infix_left hk.1)⟩

/-- **Each data label is at its window.** -/
theorem lib_data {l : Label} (hm : l ∈ L) :
    @addrOf (@instLabelsOfHost (libHost fs L lib hb hL hl)) l = BitVec.ofNat 64 (idxAddr L l) :=
  (ext_addr (hb := place_lt hb hL) (lib_nodup h) (labels_data hm)).trans (place_data hb hL h.own h.data hm)

/-- **A part of `lib` is placed.** -/
theorem lib_part {F : List Directive} {j : Nat} (hj : F.IsInfixAt lib j) :
    @NativeRustcX64.Placed (libHost fs L lib hb hL hl) F ((placeProg fs L).length + j) :=
  seq_placed (lib_nodup h) (infix_right hj)

end Host

/-- **Each cell's label is at its address.** -/
theorem lib_cell {cells rest : List Fn} (hb : bytes (joined (cells ++ rest)) ≤ dataAt) (hL : L.length ≤ 2 ^ 20)
    (hl : bytes lib ≤ 2 ^ 20) (h : LibOk (cells ++ rest) L lib) (hcell : cells.all isCell = true) {l : Label} {k : Nat}
    (hk : (l, k) ∈ starts 0 cells) :
    @addrOf (@instLabelsOfHost (libHost (cells ++ rest) L lib hb hL hl)) l = BitVec.ofNat 64 k := by
  refine (ext_addr (hb := place_lt hb hL) (lib_nodup h) (labels_code ?_)).trans
    (place_cell hb hL h.own h.data hcell hk)
  obtain ⟨as, f, bs, h1, h2, -⟩ := starts_split hk
  have hf : isCell f = true :=
    List.all_eq_true.mp hcell f (by rw [h1]; exact List.mem_append_right as List.mem_cons_self)
  have hm : l ∈ progLabels f.code := by
    rw [h2]
    exact List.mem_filterMap.mpr ⟨.label f.sym, List.mem_of_getElem? (cell_head hf), rfl⟩
  rw [h1, List.append_assoc, List.cons_append, joined_append, joined_cons, progLabels_append, progLabels_append]
  exact List.mem_append_right _ (List.mem_append_left _ hm)

/-! ## Three programs as one `lib` -/

section Three

variable (a b c : List Directive)

theorem three_1 : a.IsInfixAt (a ++ (b ++ c)) 0 := ⟨b ++ c, rfl⟩

theorem three_2 : b.IsInfixAt (a ++ (b ++ c)) a.length := ⟨c, List.drop_left.symm⟩

theorem three_3 : c.IsInfixAt (a ++ (b ++ c)) (a.length + b.length) := by
  rw [← List.append_assoc, ← List.length_append]
  exact ⟨[], (List.append_nil c).trans List.drop_left.symm⟩

end Three

end

#guard_axioms lib_fn
#guard_axioms lib_data
#guard_axioms lib_cell
#guard_axioms lib_part

end ProverAsm.Witness.LibHost
