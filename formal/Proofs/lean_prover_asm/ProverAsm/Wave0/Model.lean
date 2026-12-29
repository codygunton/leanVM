import ProverAsm.Wave0.Mapping
import ProverAsm.LinkedLoader
import ProverAsm.Wave0.Exports
import Elf.X64.ExtLayout
import ProverAsm.Runtime.Bytes

/-!
# P.03: the model's memory under the load bias

- `exists_model`: a memory that is the captured one moved down by the bias, but for a list of 8-byte words. The words
  that hold an address must change: the loaded word is the model's plus the bias.
- `rodata_model`, `relro_model`: the two parts of `ImageData` on such a memory.
- `loaderImage_of_words`: `LoaderImage` from the slots' normalized words, and `gotSlots_of_loader`: `GotSlots` from it,
  with what the loader does not give as premises (the model-only slot of `__tls_get_addr`, and `σ`).
-/

namespace Wave0.LoadBind

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.Binary.Elf64 NativeRustc.ElfWitness Wave0.Host
open ProverAsm.Runtime ProverAsm.Statement.X64 ProverAsm.Statement

/-- Every function on addresses is a data memory. -/
theorem exists_mem (g : BitVec 64 → Option UInt8) : ∃ d : DataMem, ∀ p, d.get? p = g p := by
  have key : ∀ n : Nat, ∃ d : DataMem, ∀ p : BitVec 64, d.get? p = if p.toNat < n then g p else none := by
    intro n
    induction n with
    | zero => exact ⟨∅, fun p => by simp⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      by_cases hn : n < 2 ^ 64
      · have hq : ∀ p : BitVec 64, p ≠ BitVec.ofNat 64 n → (p.toNat < n + 1 ↔ p.toNat < n) := fun p hp => by
          have : p.toNat ≠ n := fun e => hp (by rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq])
          omega
        have ht : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
        cases hg : g (BitVec.ofNat 64 n) with
        | none =>
          refine ⟨d, fun p => ?_⟩
          rw [hd]
          by_cases hp : p = BitVec.ofNat 64 n
          · subst hp
            rw [ht, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), hg]
          · simp only [hq p hp]
        | some b =>
          refine ⟨d.insert (BitVec.ofNat 64 n) b, fun p => ?_⟩
          rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
          by_cases hp : p = BitVec.ofNat 64 n
          · subst hp
            rw [ht, ite_eq_left (Nat.lt_succ_self _), hg]
            simp
          · rw [ite_eq_right (by simpa using fun e => hp e.symm), ← Std.ExtHashMap.get?_eq_getElem?, hd]
            simp only [hq p hp]
      · refine ⟨d, fun p => ?_⟩
        have := p.isLt
        rw [hd, ite_eq_left (by omega), ite_eq_left (by omega)]
  obtain ⟨d, hd⟩ := key (2 ^ 64)
  exact ⟨d, fun p => by rw [hd, ite_eq_left p.isLt]⟩

/-- The memory `d` with the 8-byte word `v` at `a`. -/
def putWord (d : DataMem) (a : BitVec 64) (v : Nat) : DataMem := writeBytes d a (fun i => UInt8.ofNat (v / 256 ^ i)) 8

theorem get?_putWord (d : DataMem) (a p : BitVec 64) (v : Nat) :
    (putWord d a v).get? p =
      if (p - a).toNat < 8 then some (UInt8.ofNat (v / 256 ^ (p - a).toNat)) else d.get? p :=
  get?_writeBytes d a p _ 8 (by decide)

theorem wordAt_putWord (d : DataMem) (a : BitVec 64) {v : Nat} (hv : v < 2 ^ 64) : WordAt (putWord d a v) a 8 v :=
  wordAt_of_digits (by omega) fun i hi => by
    have e : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega
    rw [get?_putWord, e, ite_eq_left hi]

/-- **The model's memory**: the loaded one moved down by the bias, with the words `W` in place. -/
theorem exists_model (d : DataMem) (bias : Nat) : ∀ W : List (BitVec 64 × Nat), (∀ w ∈ W, w.2 < 2 ^ 64) →
    W.Pairwise (fun a b => ∀ p, InRange b.1 8 p → ¬ InRange a.1 8 p) →
    ∃ d' : DataMem, (∀ w ∈ W, WordAt d' w.1 8 w.2) ∧
      ∀ p, (∀ w ∈ W, ¬ InRange w.1 8 p) → d'.get? p = d.get? (p + BitVec.ofNat 64 bias)
  | [], _, _ => by
    obtain ⟨d', h⟩ := exists_mem fun p => d.get? (p + BitVec.ofNat 64 bias)
    exact ⟨d', fun _ h => (by cases h), fun p _ => h p⟩
  | w :: W, hv, hW => by
    rw [List.pairwise_cons] at hW
    obtain ⟨d', h1, h2⟩ := exists_model d bias W (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hW.2
    refine ⟨putWord d' w.1 w.2, fun x hx => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact wordAt_putWord _ _ (hv _ (List.mem_cons_self ..))
      · refine WordAt.of_agree (h1 x hx) fun i hi => ?_
        rw [get?_putWord, ite_eq_right]
        refine hW.1 x hx _ ?_
        unfold InRange
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        omega
    · have hw : ¬ (p - w.1).toNat < 8 := hp w (List.mem_cons_self ..)
      rw [get?_putWord, ite_eq_right hw]
      exact h2 p fun x hx => hp x (List.mem_cons_of_mem _ hx)

theorem WordAt.moveTo {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a' n v := by
  refine ⟨fun i hi => by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi => by rw [he i (List.mem_range.mp hi)]

theorem ofNat_label {v : Nat} : (Int64.ofNat v).toBitVec = BitVec.ofNat 64 v := rfl

theorem mem_zip_getD {α : Type} {l : List α} {m : List Nat} {j : Nat} (hj : j < l.length) (hlen : m.length = l.length) :
    (l[j], m.getD j 0) ∈ l.zip m := by
  have e : m.getD j 0 = m[j]'(by omega) := by simp [List.getD, show j < m.length by omega]
  rw [e]
  exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_zip]; omega, List.getElem_zip⟩

theorem rodata_length {spec : X64ElfSpec} {lay : X64ElfLayout} (h : lay.structuralOk spec = true) :
    lay.rodataAddrs.length = spec.rodataSecs.length := by
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, h⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact h

/-- **`ImageData`'s read-only tables**, on a memory that holds the loaded bytes moved down by the bias. -/
theorem rodata_model {bs : ByteArray} {lay : X64ElfLayout} (hok : verifyX64Elf pinnedSpec bs lay = .ok ())
    {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt pinnedSpec X = true) {snap : Snapshot} {base : Nat}
    {d : DataMem}
    (hl : ∀ (t : Label × List UInt8) v, (t, v) ∈ pinnedSpec.rodataSecs.zip lay.rodataAddrs →
      ∀ i (hi : i < t.2.length), snap.byteAt (base + v + i) = some t.2[i])
    (hm : ∀ (t : Label × List UInt8) v, (t, v) ∈ pinnedSpec.rodataSecs.zip lay.rodataAddrs →
      ∀ i < t.2.length, d.get? (BitVec.ofNat 64 (v + i)) = snap.byteAt (base + v + i)) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    ∀ t ∈ proverRodata, TableDataAt d t := by
  letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  intro t ht
  have hmem : t ∈ pinnedSpec.rodataSecs := by
    rw [show pinnedSpec.rodataSecs = _ from spec_rodataSecs]
    exact List.mem_append_left _ ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hlab := structuralOkExt_rodata hX j hj
  obtain ⟨_, _, hall⟩ := verifyX64Elf_rodata hok
  obtain ⟨-, -, hal, -, -, -, hlt, -⟩ := hall j hj
  have hz := mem_zip_getD hj (rodata_length (verifyX64Elf_structuralOk hok))
  unfold TableDataAt
  rw [hlab, ofNat_label]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [← BitVec.ofNat_add, hm _ _ hz i hi, hl _ _ hz i hi]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show lay.rodataAddrs.getD j 0 < 2 ^ 64 by omega)]
    rw [show pinnedSpec.rodataAlign = _ from spec_rodataAlign] at hal
    exact hal

/-- **`ImageData`'s relocated tables**, from the captured items: each address word is the loaded one less the bias, and
the other bytes are the loaded ones. -/
theorem relro_model [_root_.Host] {bias v : Nat} {d d' : DataMem} {t : Label × List RelroItem}
    (hl : Kraken.label! t.1 = Int64.ofNat v)
    (hc : ∀ j (hj : j < t.2.length), CapturedRelroItem bias v (bias + v + ((t.2.take j).map RelroItem.size).sum) d t.2[j])
    (hs : ∀ j (hj : j < t.2.length) l, t.2[j] = .sym l →
      WordAt d' (BitVec.ofNat 64 (v + ((t.2.take j).map RelroItem.size).sum)) 8 (Kraken.label! l).toBitVec.toNat)
    (hk : ∀ j (hj : j < t.2.length), (∀ l, t.2[j] ≠ .sym l) → ∀ i < t.2[j].size,
      d'.get? (BitVec.ofNat 64 (v + ((t.2.take j).map RelroItem.size).sum) + BitVec.ofNat 64 i) =
        d.get? (BitVec.ofNat 64 (bias + v + ((t.2.take j).map RelroItem.size).sum) + BitVec.ofNat 64 i)) :
    RelroAt d' t := by
  show ∀ j (hj : j < t.2.length), RelroItemAt d' (Kraken.label! t.1).toBitVec
    ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 ((t.2.take j).map RelroItem.size).sum) t.2[j]
  intro j hj
  have hc := hc j hj
  have hs := hs j hj
  have hk := hk j hj
  rw [hl, ofNat_label, ← BitVec.ofNat_add]
  generalize ((t.2.take j).map RelroItem.size).sum = o at *
  cases e : t.2[j] with
  | bytes b =>
    rw [e] at hc hk
    intro i hi
    rw [hk (fun l h => by cases h) i hi]
    exact hc i hi
  | sym l => exact hs l e
  | rel32 l =>
    rw [e] at hc hk
    exact WordAt.moveTo hc (hk fun l h => by cases h)

/-- **A captured address word is the model's plus the bias.** -/
theorem relro_sym_value [_root_.Host] {bias tbl a : Nat} {d : DataMem} {l : Label}
    (h : CapturedRelroItem bias tbl a d (.sym l)) :
    bias + (Kraken.label! l).toBitVec.toNat < 2 ^ 64 ∧
      modelAddr bias (wordOf d (BitVec.ofNat 64 a) 8) = (Kraken.label! l).toBitVec.toNat := by
  obtain ⟨-, h⟩ := h
  have h1 := wordOf_lt_pow d (BitVec.ofNat 64 a) 8
  have h2 := (Kraken.label! l).toBitVec.isLt
  rw [h] at h1 ⊢
  unfold modelAddr
  omega

theorem boundWord_lt (bias : Nat) (o : Option Nat) : boundWord bias o < 2 ^ 64 := by
  cases o with
  | none => exact Nat.two_pow_pos 64
  | some a => exact Nat.mod_lt _ (Nat.two_pow_pos 64)

section
variable {bs : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
  {hX : lay.structuralOkExt proverX64ElfSpec X = true} {bias : Nat} {loaded : Label → Option Nat} {m : MachineData}

/-- **`LoaderImage` from the slots' normalized words**: the instance gives the slots and the labels. -/
theorem loaderImage_of_words (h : LinkedRuntimeInstance bs lay X hX bias loaded)
    (hw : ∀ l ∈ proverLoaderSyms, ∀ s, x64LoaderSlot bs l = some s →
      WordAt m.dmem (BitVec.ofNat 64 s) 8 (boundWord bias (loaded l))) :
    letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
    LoaderImage bs bias loaded m := by
  letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨-, -, -, -, -, hB, hL, -⟩ := h
  intro l hl
  obtain ⟨-, s, hs, -⟩ := hB.2.2.2 l hl
  refine ⟨s, hs, hw l hl s hs, ?_⟩
  rw [Kraken.Labels.label!_of_label? (hL l hl), ofNat_label, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (boundWord_lt _ _)

theorem runtimeSyms_cases : ∀ l ∈ runtimeSyms, l = "__tls_get_addr" ∨ l ∈ proverGotSyms := by decide

/-- **`GotSlots` from the loader's image.** What the loader does not give is a premise: the slot of `__tls_get_addr`,
which only the model has, and that the runtime's memory and the live blocks are off the slots. -/
theorem gotSlots_of_loader (h : LinkedRuntimeInstance bs lay X hX bias loaded) {σ : RtState} :
    letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
    LoaderImage bs bias loaded m →
    WordAt m.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat →
    NoWrap (gotAddr "__tls_get_addr") 8 →
    (∀ l ∈ proverGotSyms, Apart (gotAddr l) 8 (gotAddr "__tls_get_addr") 8) →
    (∀ l ∈ runtimeSyms, ∀ i < 8, ¬ σ.own (gotAddr l + BitVec.ofNat 64 i)) →
    (∀ b ∈ σ.live, GotApart b.1 b.2) → GotSlots σ m.dmem := by
  letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
  intro hI hT hTn hTa hown hlive
  have hB := h.2.2.2.2.2.1
  have hmem : ∀ l ∈ proverGotSyms, l ∈ proverLoaderSyms := fun l hl =>
    List.mem_append_left _ (List.mem_append_left _ hl)
  have hg : ∀ l ∈ proverGotSyms, _ := fun l hl => gotLabel_of_instance h (List.mem_append_left _ hl)
  refine ⟨fun l hl => ?_, hlive, ?_⟩
  · rcases runtimeSyms_cases l hl with rfl | hl'
    · exact ⟨hT, hTn, hown _ hl⟩
    · obtain ⟨h1, h2⟩ := gotSlot_of_loader hB hI (hmem l hl') (hg l hl')
      exact ⟨h1, h2, hown _ hl⟩
  · have hnd : runtimeSyms.Nodup := by decide
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hne => ?_) hnd
    rcases runtimeSyms_cases a ha with rfl | ha'
    · rcases runtimeSyms_cases b hb with rfl | hb'
      · exact absurd rfl hne
      · exact (hTa b hb').symm
    · rcases runtimeSyms_cases b hb with rfl | hb'
      · exact hTa a ha'
      · exact gotSlots_apart hB (hmem a ha') (hmem b hb') (hg a ha') (hg b hb') hne

end

end Wave0.LoadBind
