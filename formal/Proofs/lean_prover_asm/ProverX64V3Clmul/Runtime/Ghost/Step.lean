module

public import Elf.X64.Sym.Access
import all Elf.MemMono
import all Elf.X64.Frame
import all Kraken.Mem
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

open Kraken.X64 (Operation)

/-!
# A confined step depends only on the bytes it may read (x86-64)

`MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ d₂`: the memories `d₁` and `d₂` of two runs, from `d₀` and `d₂₀`. They agree on `Rd`; a
byte of `Wr` that is data memory in `d₁` is so in `d₂`; each byte is the same in both, or untouched in both; and a byte
outside `Wr` is untouched in both.

`step1Acc_ghost`: a step from `d₁` that reads only `Rd₀` and writes only `Wr₀` is one from `d₂` that reads only `Rd` and
writes only `Wr`, to the same registers, flags and program counter, the memories again so related. `Rd` and `Wr` need to
hold only those bytes of `Rd₀` and `Wr₀` that are data memory of the first run: an access to any other faults there. The
proof follows `Elf.X64.Frame`'s through the semantics, with the accesses' spans (`AllAcc`) in place of the sub-memory: a
load reads bytes of `Rd`, equal in both, and a store writes the same bytes to mapped bytes of `Wr` in both, so no fault is
new.
-/

namespace NativeRustcX64

open NativeRustc

@[expose] public section

/-- **Two memories of a confined run**, `d₁` from `d₀` and `d₂` from `d₂₀`. -/
structure MemPair (Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop) (d₀ d₂₀ d₁ d₂ : DataMem) : Prop where
  rdIn : ∀ q, Rd₀ q → (d₀.get? q).isSome → Rd q
  wrIn : ∀ q, Wr₀ q → (d₀.get? q).isSome → Wr q
  dom : ∀ q, (d₁.get? q).isSome = (d₀.get? q).isSome
  rd : ∀ q, Rd q → d₂.get? q = d₁.get? q
  wr : ∀ q, Wr q → (d₁.get? q).isSome → (d₂.get? q).isSome
  eff : ∀ q, d₂.get? q = d₁.get? q ∨ (d₁.get? q = d₀.get? q ∧ d₂.get? q = d₂₀.get? q)
  out : ∀ q, ¬ Wr q → d₁.get? q = d₀.get? q ∧ d₂.get? q = d₂₀.get? q
  kept : ∀ q, (d₂₀.get? q).isSome → (d₂.get? q).isSome

end

public section

open Sym (SpanOk)

theorem MemPair.init {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem}
    (hR : ∀ q, Rd₀ q → (d₀.get? q).isSome → Rd q) (hW : ∀ q, Wr₀ q → (d₀.get? q).isSome → Wr q)
    (h : ∀ q, Rd q → d₂₀.get? q = d₀.get? q) (hw : ∀ q, Wr q → (d₀.get? q).isSome → (d₂₀.get? q).isSome) :
    MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₀ d₂₀ :=
  ⟨hR, hW, fun _ ↦ rfl, h, hw, fun _ ↦ .inr ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ h ↦ h⟩

theorem loadInt_on {d₁ d₂ : Mem 64} {a : BitVec 64} {n : Nat}
    (hs : ∀ i < n, d₂.get? (a + BitVec.ofNat 64 i) = d₁.get? (a + BitVec.ofNat 64 i)) :
    Mem.loadInt d₂ a n = Mem.loadInt d₁ a n := by
  unfold Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi ↦ hs i (List.mem_range.mp hi)]

private theorem loadInt_of_mapped {d : Mem 64} {a : BitVec 64} {n : Nat}
    (hs : ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome) : ∃ v, Mem.loadInt d a n = some v := by
  have h : Mem.loadBytes d a n = some ((List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
    unfold Mem.loadBytes
    rw [mapM_id_some_iff, List.map_map]
    refine List.map_congr_left fun i hi ↦ ?_
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs i (List.mem_range.mp hi))
    show d.get? _ = some ((d.get? _).getD 0)
    rw [hb]
    rfl
  exact ⟨_, by unfold Mem.loadInt; rw [h]; rfl⟩

private theorem storeInt_ghost {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ d₁ d₂ : DataMem} (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ d₂)
    {a : BitVec 64} {n : Nat} (v : Int) (hw : ∀ i < n, Wr (a + BitVec.ofNat 64 i))
    (hm : ∀ i < n, (d₁.get? (a + BitVec.ofNat 64 i)).isSome) :
    MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ (Mem.storeInt d₁ a n v) (Mem.storeInt d₂ a n v) := by
  have h : ∀ (d : DataMem) q, (Mem.storeInt d a n v).get? q = (((Int.toBytes n v).At a).get? q).or (d.get? q) :=
    fun d q ↦ get?_storeBytes q
  refine ⟨hf.rdIn, hf.wrIn, fun q ↦ ?_, fun q hq ↦ ?_, fun q hq hm ↦ ?_, fun q ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [h, ← hf.dom q]
    cases hb : ((Int.toBytes n v).At a).get? q with
    | none => rw [Option.none_or]
    | some b =>
      have hmem : q ∈ (Int.toBytes n v).At a := by
        rw [Std.ExtHashMap.mem_iff_isSome_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, hb]
        rfl
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ a q).mp hmem
      rw [Int.toBytes_length] at hi
      rw [hm i hi]
      rfl
  · rw [h, h, hf.rd q hq]
  · rw [h] at hm ⊢
    cases hb : ((Int.toBytes n v).At a).get? q with
    | some b => rfl
    | none => rw [hb, Option.none_or] at hm; rw [Option.none_or]; exact hf.wr q hq hm
  · rw [h, h]
    cases hb : ((Int.toBytes n v).At a).get? q with
    | some b => exact .inl rfl
    | none => rw [Option.none_or, Option.none_or]; exact hf.eff q
  · have hn : ((Int.toBytes n v).At a).get? q = none := by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none fun hmem => ?_]
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ a q).mp hmem
      rw [Int.toBytes_length] at hi
      exact hq (hw i hi)
    rw [h, h, hn, Option.none_or, Option.none_or]
    exact hf.out q hq
  · rw [h]
    cases hb : ((Int.toBytes n v).At a).get? q with
    | some b => rfl
    | none => rw [Option.none_or]; exact hf.kept q hq

private theorem ite_gh {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {c : Bool} {a₁ b₁ a₂ b₂ : Effects} {P Q : MachineState → Prop}
    (ha : a₁.AllAcc Rd₀ Wr₀ P → a₂.AllAcc Rd Wr Q) (hb : b₁.AllAcc Rd₀ Wr₀ P → b₂.AllAcc Rd Wr Q)
    (h : (if c = true then a₁ else b₁).AllAcc Rd₀ Wr₀ P) : (if c = true then a₂ else b₂).AllAcc Rd Wr Q := by
  cases c
  · exact hb h
  · exact ha h

/-! ### The accesses -/

/-- The bytes of an access's spans. -/
private theorem spans_bytes {A : BitVec 64 → Prop} (addr : BitVec 64) (n : Nat) (hn : n < 2 ^ 64)
    (acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects) {ok : Unit → Effects} {R : Effects → Prop}
    (hR : ∀ sp k, R (acc sp k) → SpanOk A sp ∧ R (k ()))
    (h : R (Kraken.require_access acc addr (UInt64.ofNat n) ok)) :
    (∀ i < n, A (addr + BitVec.ofNat 64 i)) ∧ R (ok ()) := by
  have hb : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn
  have ha := addr.isLt
  have hat : ∀ i, i < n → (addr + BitVec.ofNat 64 i).toNat = (addr.toNat + i) % 2 ^ 64 := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi hn)]
  unfold Kraken.require_access at h
  dsimp only at h
  by_cases hle : addr.toFin.castSucc.val + (UInt64.ofNat n).toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte] at h
    obtain ⟨h1, h2⟩ := hR _ _ h
    refine ⟨fun i hi => ?_, h2⟩
    rw [hb] at hle
    simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size] at hle
    have e := hat i hi
    rw [Nat.mod_eq_of_lt (by omega)] at e
    refine h1 _ ?_ ?_ <;> simp only [Fin.val_castSucc, BitVec.val_toFin, hb, e] <;> omega
  · simp only [hle, ↓reduceDIte] at h
    obtain ⟨h1, h⟩ := hR _ _ h
    obtain ⟨h2, h3⟩ := hR _ _ h
    refine ⟨fun i hi => ?_, h3⟩
    rw [hb] at hle
    simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size] at hle
    have e := hat i hi
    by_cases hw : addr.toNat + i < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hw] at e
      refine h1 _ ?_ ?_
      · simp only [Fin.val_castSucc, BitVec.val_toFin, e]; omega
      · simp only [Fin.val_last, UInt64.size, e]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
      refine h2 _ (Nat.zero_le _) ?_
      simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size, hb, e]
      omega

private theorem require_read_gh {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} (addr : BitVec 64) (n : Nat) (hn : n < 2 ^ 64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (∀ i < n, Rd₀ (addr + BitVec.ofNat 64 i)) → (ok₁ ()).AllAcc Rd₀ Wr₀ P →
      (∀ i < n, Rd (addr + BitVec.ofNat 64 i)) ∧ (ok₂ ()).AllAcc Rd Wr Q)
    (h : (Kraken.require_access require_read_access addr (UInt64.ofNat n) ok₁).AllAcc Rd₀ Wr₀ P) :
    (Kraken.require_access require_read_access addr (UInt64.ofNat n) ok₂).AllAcc Rd Wr Q :=
  have h1 := spans_bytes (A := Rd₀) (R := fun e ↦ e.AllAcc Rd₀ Wr₀ P) addr n hn require_read_access (fun _ _ h ↦ h) h
  have h2 := hok h1.1 h1.2
  .read h2.1 h2.2

private theorem require_write_gh {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} (addr : BitVec 64) (n : Nat) (hn : n < 2 ^ 64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (∀ i < n, Wr₀ (addr + BitVec.ofNat 64 i)) → (ok₁ ()).AllAcc Rd₀ Wr₀ P →
      (∀ i < n, Wr (addr + BitVec.ofNat 64 i)) ∧ (ok₂ ()).AllAcc Rd Wr Q)
    (h : (Kraken.require_access require_write_access addr (UInt64.ofNat n) ok₁).AllAcc Rd₀ Wr₀ P) :
    (Kraken.require_access require_write_access addr (UInt64.ofNat n) ok₂).AllAcc Rd Wr Q :=
  have h1 := spans_bytes (A := Wr₀) (R := fun e ↦ e.AllAcc Rd₀ Wr₀ P) addr n hn require_write_access (fun _ _ h ↦ h) h
  have h2 := hok h1.1 h1.2
  .write h2.1 h2.2

section
variable {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}

/-- The bytes of a load are in `Rd`. -/
private theorem rd_gh (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) {addr : BitVec 64} {n : Nat} {v : Int}
    (hr : ∀ i < n, Rd₀ (addr + BitVec.ofNat 64 i)) (hl : Mem.loadInt m.dmem addr n = some v) :
    ∀ i < n, Rd (addr + BitVec.ofNat 64 i) :=
  fun i hi ↦ hf.rdIn _ (hr i hi) (hf.dom _ ▸ loadInt_some_mapped hl i hi)

/-- The bytes of a store are in `Wr`. -/
private theorem wr_gh (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) {addr : BitVec 64} {n : Nat} {v : Int}
    (hw : ∀ i < n, Wr₀ (addr + BitVec.ofNat 64 i)) (hl : Mem.loadInt m.dmem addr n = some v) :
    ∀ i < n, Wr (addr + BitVec.ofNat 64 i) :=
  fun i hi ↦ hf.wrIn _ (hw i hi) (hf.dom _ ▸ loadInt_some_mapped hl i hi)

private theorem load_gh (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (w : Width)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.load addr w ret₁).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).load addr w ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.load at h ⊢
  refine require_read_gh addr _ (by cases w <;> decide) (fun hr h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none => rw [hl] at h1; exact False.elim h1
  | some v =>
    rw [hl] at h1
    refine ⟨rd_gh hf hr hl, ?_⟩
    dsimp only
    rw [loadInt_on fun i hi ↦ hf.rd _ (rd_gh hf hr hl i hi), hl]
    exact hret _ m d₂ hf h1

private theorem loadAvx_gh (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (w : AvxWidth) (checkAlign : Bool)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.loadAvx addr w ret₁ checkAlign).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).loadAvx addr w ret₂ checkAlign).AllAcc Rd Wr Q := by
  unfold MachineData.loadAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Kraken.Effects.AllAcc] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_read_gh addr _ (by cases w <;> decide) (fun hr h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some v =>
      rw [hl] at h1
      refine ⟨rd_gh hf hr hl, ?_⟩
      rw [loadInt_on fun i hi ↦ hf.rd _ (rd_gh hf hr hl i hi), hl]
      exact hret _ m d₂ hf h1

/-- A store's check in the other memory. -/
private theorem mapped_gh (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) {addr : BitVec 64} {n : Nat} {v : Int}
    (hw : ∀ i < n, Wr (addr + BitVec.ofNat 64 i)) (hl : Mem.loadInt m.dmem addr n = some v) :
    ∃ v', Mem.loadInt d₂ addr n = some v' :=
  loadInt_of_mapped fun i hi ↦ hf.wr _ (hw i hi) (loadInt_some_mapped hl i hi)

private theorem store_gh (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) {w : Width} (v : w.type)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd₀ Wr₀ P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.store addr v ret₁).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).store addr v ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.store at h ⊢
  refine require_write_gh addr _ (by cases w <;> decide) (fun hw h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none => rw [hl] at h1; exact False.elim h1
  | some v₀ =>
    rw [hl] at h1
    have hw' := wr_gh hf hw hl
    obtain ⟨v', hl'⟩ := mapped_gh hf hw' hl
    refine ⟨hw', ?_⟩
    dsimp only
    rw [hl']
    exact hret { m with dmem := Mem.storeInt m.dmem addr w.bytes v.toInt }
      (Mem.storeInt d₂ addr w.bytes v.toInt) (storeInt_ghost hf v.toInt hw' (loadInt_some_mapped hl)) h1

private theorem storeAvx_gh (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) {w : AvxWidth} (v : w.type)
    (checkAlign : Bool) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd₀ Wr₀ P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.storeAvx addr v ret₁ checkAlign).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).storeAvx addr v ret₂ checkAlign).AllAcc Rd Wr Q := by
  unfold MachineData.storeAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Kraken.Effects.AllAcc] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_write_gh addr _ (by cases w <;> decide) (fun hw h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some v₀ =>
      rw [hl] at h1
      have hw' := wr_gh hf hw hl
      obtain ⟨v', hl'⟩ := mapped_gh hf hw' hl
      refine ⟨hw', ?_⟩
      rw [hl']
      exact hret { m with dmem := Mem.storeInt m.dmem addr w.bytes v.toInt }
        (Mem.storeInt d₂ addr w.bytes v.toInt) (storeInt_ghost hf v.toInt hw' (loadInt_some_mapped hl)) h1

private theorem rmw_gh (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (w : Width) (op : w.type → Option w.type)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.rmw addr w op ret₁).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).rmw addr w op ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.rmw Kraken.Effects.rmw at h ⊢
  refine require_read_gh addr _ (by cases w <;> decide) (fun hr h1 => ?_) h
  have hs : ∃ i, Mem.loadInt m.dmem addr w.bytes = some i := by
    have h2 := (spans_bytes (A := Wr₀) (R := fun e ↦ e.AllAcc Rd₀ Wr₀ P) addr _ (by cases w <;> decide)
      require_write_access (fun _ _ h ↦ h) h1).2
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none => rw [hl] at h2; exact False.elim h2
    | some i => exact ⟨i, rfl⟩
  obtain ⟨i, hl⟩ := hs
  refine ⟨rd_gh hf hr hl, ?_⟩
  refine require_write_gh addr _ (by cases w <;> decide) (fun hw h2 => ?_) h1
  have hw' := wr_gh hf hw hl
  refine ⟨hw', ?_⟩
  dsimp only
  rw [loadInt_on fun i hi ↦ hf.rd _ (rd_gh hf hr hl i hi), hl]
  rw [hl] at h2
  dsimp only at h2 ⊢
  cases hop : op (BitVec.ofInt w.bits i) with
  | none => rw [hop] at h2; exact hret _ m d₂ hf h2
  | some v =>
    rw [hop] at h2
    exact hret _ { m with dmem := Mem.storeInt m.dmem addr w.bytes v.toInt }
      (Mem.storeInt d₂ addr w.bytes v.toInt) (storeInt_ghost hf v.toInt hw' (loadInt_some_mapped hl)) h2

/-- An operand's address does not depend on memory. -/
private theorem linear_dmem [Kraken.Labels] [AddressSize] (m : MachineData) (d : DataMem) (a : AddrExpr) (p : Std.Rco Int64) :
    ({ m with dmem := d } : MachineData).linear a p = m.linear a p := rfl

private theorem interpLowBytes_gh [Kraken.Labels] [AddressSize]
    {w : AvxWidth} (o : AvxRegOrMem w) (bytes : Nat) (p : Std.Rco Int64) (hb : bytes < 2 ^ 64) (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : BitVec (8 * bytes) → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interpLowBytes bytes m p ret₁).AllAcc Rd₀ Wr₀ P) :
    (o.interpLowBytes bytes { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a =>
    unfold AvxRegOrMem.interpLowBytes at h ⊢
    refine require_read_gh _ _ hb (fun hr h1 => ?_) h
    cases hl : Mem.loadInt m.dmem (m.linear a p) bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some v =>
      rw [hl] at h1
      refine ⟨rd_gh hf hr hl, ?_⟩
      dsimp only
      rw [linear_dmem, show Mem.loadInt d₂ (m.linear a p) bytes = some v from (loadInt_on fun i hi ↦ hf.rd _ (rd_gh hf hr hl i hi)).trans hl]
      exact hret _ m d₂ hf h1

end

private theorem lowBytes_lt (w : AvxWidth) (m n : Width) : w.bits / m.bits * n.bytes < 2 ^ 64 := by
  cases w <;> cases m <;> cases n <;> decide

/-! ### The instructions -/

/-- A division's tail frames when its states differ only in their data memory, which frames. -/
private theorem divTail_gh {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {fault : Bool} {s : MachineData} {d₂ : DataMem}
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ s.dmem d₂)
    (hnext : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd₀ Wr₀ P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (divTail fault s next₁).AllAcc Rd₀ Wr₀ P) : (divTail fault { s with dmem := d₂ } next₂).AllAcc Rd Wr Q := by
  unfold divTail at h ⊢
  cases fault
  · intro st
    exact hnext { s with status := st } d₂ hf (h st)
  · exact h

private theorem regOrMem_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : Width}
    (o : RegOrMem w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁).AllAcc Rd₀ Wr₀ P) :
    (o.interp { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | reg r => exact hret _ m d₂ hf h
  | mem a => exact load_gh hf _ w hret h

private theorem avxRegOrMem_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (o : AvxRegOrMem w) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁ checkAlign).AllAcc Rd₀ Wr₀ P) :
    (o.interp { m with dmem := d₂ } p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a => exact loadAvx_gh hf _ w checkAlign hret h

private theorem operand_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : Width}
    (o : Operand w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁).AllAcc Rd₀ Wr₀ P) :
    (o.interp { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | regOrMem rm => exact regOrMem_gh rm p hf hret h
  | imm v => exact hret _ m d₂ hf h

private theorem avxShiftCount_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem}
    (c : AvxShiftCount) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : Nat → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (c.interp m p ret₁ checkAlign).AllAcc Rd₀ Wr₀ P) :
    (c.interp { m with dmem := d₂ } p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases c with
  | regOrMem rm =>
    exact avxRegOrMem_gh rm p checkAlign hf
      (fun v m₁ d₂' hf1 h1 => hret (v.take 64).toNat m₁ d₂' hf1 h1) h
  | imm8 _ => exact hret _ m d₂ hf h

private theorem relRegOrMem_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem}
    (o : RelRegOrMem) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁).AllAcc Rd₀ Wr₀ P) :
    (o.interp { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | rel c => exact hret _ m d₂ hf h
  | reg r => exact hret _ m d₂ hf h
  | mem a => exact load_gh hf _ .W64 hret h

private theorem set_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : Width}
    (d : Dst w) (v : w.type) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd₀ Wr₀ P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.set d v p ret₁).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).set d v p ret₂).AllAcc Rd Wr Q := by
  cases d with
  | reg r =>
    dsimp only [MachineData.set, MachineData.setReg] at h ⊢
    refine hret _ d₂ ?_ h
    exact hf
  | mem a => exact store_gh hf _ v hret h

private theorem set_status_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : Width}
    (d : Dst w) (v : w.type) (st : StatusFlags) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd₀ Wr₀ P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : ({ m with status := st }.set d v p ret₁).AllAcc Rd₀ Wr₀ P) :
    (({ { m with dmem := d₂ } with status := st }).set d v p ret₂).AllAcc Rd Wr Q :=
  set_gh (m := { m with status := st }) d v p hf hret h

private theorem setAvx_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (d : AvxDst w) (v : w.type) (p : Std.Rco Int64) (checkAlign : Bool)
    {m : MachineData} {d₂ : DataMem} (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd₀ Wr₀ P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.setAvx d v p ret₁ checkAlign).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).setAvx d v p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvx, MachineData.setAvxReg] at h ⊢
    refine hret _ d₂ ?_ h
    exact hf
  | mem a => exact storeAvx_gh hf _ v checkAlign hret h

private theorem setAvxLegacy_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (d : AvxDst w) (v : w.type) (p : Std.Rco Int64) (checkAlign : Bool)
    {m : MachineData} {d₂ : DataMem} (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd₀ Wr₀ P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.setAvxLegacy d v p ret₁ checkAlign).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).setAvxLegacy d v p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvxLegacy, MachineData.setAvxLegacyReg] at h ⊢
    refine hret _ d₂ ?_ h
    exact hf
  | mem a => exact storeAvx_gh hf _ v checkAlign hret h

private theorem repeatString_gh [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem}
    (step : MachineData → (MachineData → Effects) → Effects)
    (hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
      {P Q : MachineState → Prop},
      MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (∀ m₂ d₂'', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₂.dmem d₂'' →
        (k₁ m₂).AllAcc Rd₀ Wr₀ P → (k₂ { m₂ with dmem := d₂'' }).AllAcc Rd Wr Q) →
      (step m₁ k₁).AllAcc Rd₀ Wr₀ P → (step { m₁ with dmem := d₂' } k₂).AllAcc Rd Wr Q)
    (count : Nat) {m : MachineData} {d₂ : DataMem} (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd₀ Wr₀ P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (MachineData.repeatString step count m next₁).AllAcc Rd₀ Wr₀ P) :
    (MachineData.repeatString step count { m with dmem := d₂ } next₂).AllAcc Rd Wr Q := by
  induction count generalizing m d₂ with
  | zero => exact hnext m d₂ hf h
  | succ c ih =>
    unfold MachineData.repeatString at h ⊢
    exact hstep m d₂ hf (fun m₁ d₂' hf' h' =>
      ih (m := m₁.stepString .rcx (-1)) (d₂ := d₂') hf' h') h

private theorem repString_gh [address_size : AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem}
    (step : MachineData → (MachineData → Effects) → Effects)
    (hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
      {P Q : MachineState → Prop},
      MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (∀ m₂ d₂'', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₂.dmem d₂'' →
        (k₁ m₂).AllAcc Rd₀ Wr₀ P → (k₂ { m₂ with dmem := d₂'' }).AllAcc Rd Wr Q) →
      (step m₁ k₁).AllAcc Rd₀ Wr₀ P → (step { m₁ with dmem := d₂' } k₂).AllAcc Rd Wr Q)
    (rs : List Reg64) {m : MachineData} {d₂ : DataMem} (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd₀ Wr₀ P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (MachineData.repString step rs m next₁).AllAcc Rd₀ Wr₀ P) :
    (MachineData.repString step rs { m with dmem := d₂ } next₂).AllAcc Rd Wr Q := by
  unfold MachineData.repString at h ⊢
  dsimp only at h ⊢
  by_cases hc : ((m.regs.get (.low .rcx address_size.address_size)).toNat == 0 &&
      address_size.address_size == .W32) = true
  · simp only [hc, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
    intro clear
    have hcl := h clear
    cases clear with
    | false => exact hnext m d₂ hf hcl
    | true =>
      obtain ⟨heq, hdmem⟩ := foldl_stepString_dmem (Reg64.rcx :: rs) m d₂
      simp only [↓reduceIte] at hcl ⊢
      rw [heq]
      refine hnext _ d₂ ?_ hcl
      rwa [hdmem]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact repeatString_gh step hstep _ hf hnext h

private theorem bitTest_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : Width}
    (dst : RegOrMem w) (src : Operand w) (p : Std.Rco Int64)
    (update : Option (w.type → w.type → w.type)) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd₀ Wr₀ P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.bitTest dst src p update next₁).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).bitTest dst src p update next₂).AllAcc Rd Wr Q := by
  unfold MachineData.bitTest at h ⊢
  refine operand_gh src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
  dsimp only at h1 ⊢
  cases dst with
  | reg r =>
    cases update with
    | none =>
      dsimp only [Kraken.Effects.AllAcc] at h1 ⊢
      intro st
      refine hnext _ d₂' ?_ (h1 st); exact hf1
    | some f =>
      dsimp only [Kraken.Effects.AllAcc, MachineData.setReg] at h1 ⊢
      intro st
      refine hnext _ d₂' ?_ (h1 st); exact hf1
  | mem a =>
    refine load_gh hf1 _ w (fun v m₂ d₂'' hf2 h2 => ?_) h1
    cases update with
    | none =>
      dsimp only [Kraken.Effects.AllAcc] at h2 ⊢
      intro st
      refine hnext _ d₂'' ?_ (h2 st); exact hf2
    | some f =>
      refine store_gh hf2 _ _ (fun m₃ d₃ hf3 h3 => ?_) h2
      dsimp only [Kraken.Effects.AllAcc] at h3 ⊢
      intro st
      refine hnext _ d₃ ?_ (h3 st); exact hf3

private theorem choice_gh {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {c : Prop} [Decidable c] {α : Type} [Kraken.NondetSupportingType α]
    {v : α} {k₁ k₂ : α → Effects} {P Q : MachineState → Prop}
    (hk : ∀ x, (k₁ x).AllAcc Rd₀ Wr₀ P → (k₂ x).AllAcc Rd Wr Q)
    (h : (if c then k₁ v else undefined k₁).AllAcc Rd₀ Wr₀ P) :
    (if c then k₂ v else undefined k₂).AllAcc Rd Wr Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    exact hk v h
  · simp only [hc, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
    intro x
    exact hk x (h x)

private theorem operation_interp_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : Width}
    (op : Operation w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd₀ Wr₀ P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (hjmp : ∀ a m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (jmp₁ a m₁).AllAcc Rd₀ Wr₀ P → (jmp₂ a { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (op.interp p m next₁ jmp₁).AllAcc Rd₀ Wr₀ P) :
    (op.interp p { m with dmem := d₂ } next₂ jmp₂).AllAcc Rd Wr Q := by
  cases op with
  | mov dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_gh src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_gh dst v p hf1 hnext h1
  | movbe dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_gh src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_gh dst _ p hf1 hnext h1
  | movsx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_gh dst _ p hf1 hnext h1
  | movzx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_gh dst _ p hf1 hnext h1
  | push src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_gh src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact store_gh (m := { m₁ with regs := m₁.regs.set64 .rsp (m₁.regs.get64 .rsp - w.bytesv) })
      hf1 _ v hnext h1
  | pop dst =>
    dsimp only [Operation.interp] at h ⊢
    refine load_gh hf _ w (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_gh (m := { m₁ with regs := m₁.regs.set64 .rsp (m.regs.get64 .rsp + w.bytesv) })
      dst v p hf1 hnext h1
  | movs rep =>
    dsimp only [Operation.interp] at h ⊢
    let delta : Int := if m.df then -w.bytes else w.bytes
    let step : MachineData → (MachineData → Effects) → Effects := fun s next =>
      s.load (s.stringPtr .rsi) w (fun v s =>
        s.store (s.stringPtr .rdi) v (fun s =>
          next ((s.stepString .rsi delta).stepString .rdi delta)))
    have hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
        {P' Q' : MachineState → Prop},
        MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
        (∀ m₂ d₂'', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₂.dmem d₂'' →
          (k₁ m₂).AllAcc Rd₀ Wr₀ P' → (k₂ { m₂ with dmem := d₂'' }).AllAcc Rd Wr Q') →
        (step m₁ k₁).AllAcc Rd₀ Wr₀ P' → (step { m₁ with dmem := d₂' } k₂).AllAcc Rd Wr Q' := by
      intro m₁ d₂' k₁ k₂ P' Q' hf1 hk h1
      refine load_gh hf1 _ w (fun v _ _ hf2 h2 => ?_) h1
      refine store_gh hf2 _ v (fun _ d₂''' hf3 h3 => ?_) h2
      refine hk _ d₂''' ?_ h3
      exact hf3
    cases rep with
    | true => exact repString_gh step hstep [.rsi, .rdi] hf hnext h
    | false => exact hstep m d₂ hf hnext h
  | stos rep =>
    dsimp only [Operation.interp] at h ⊢
    let delta : Int := if m.df then -w.bytes else w.bytes
    let step : MachineData → (MachineData → Effects) → Effects := fun s next =>
      s.store (s.stringPtr .rdi) (s.regs.get (.low .rax w)) (fun s =>
        next (s.stepString .rdi delta))
    have hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
        {P' Q' : MachineState → Prop},
        MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
        (∀ m₂ d₂'', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₂.dmem d₂'' →
          (k₁ m₂).AllAcc Rd₀ Wr₀ P' → (k₂ { m₂ with dmem := d₂'' }).AllAcc Rd Wr Q') →
        (step m₁ k₁).AllAcc Rd₀ Wr₀ P' → (step { m₁ with dmem := d₂' } k₂).AllAcc Rd Wr Q' := by
      intro m₁ d₂' k₁ k₂ P' Q' hf1 hk h1
      refine store_gh hf1 _ _ (fun _ d₂'' hf2 h2 => ?_) h1
      refine hk _ d₂'' ?_ h2
      exact hf2
    cases rep with
    | true => exact repString_gh step hstep [.rdi] hf hnext h
    | false => exact hstep m d₂ hf hnext h
  | setcc cc dst =>
    dsimp only [Operation.interp] at h ⊢
    exact set_gh dst _ p hf hnext h
  | cmovcc cc dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | lea dst src =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf
  | add dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_gh src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_gh dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_gh dst _ _ p hf2 hnext h2
  | adc dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_gh src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_gh dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_gh dst _ _ p hf2 hnext h2
  | adcx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun a _ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | adox dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun a _ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | inc dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    exact set_status_gh dst _ _ p hf1 hnext h1
  | dec dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    exact set_status_gh dst _ _ p hf1 hnext h1
  | neg dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    exact set_status_gh dst _ _ p hf1 hnext h1
  | sub dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_gh src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_gh dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_gh dst _ _ p hf2 hnext h2
  | sbb dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_gh src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_gh dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_gh dst _ _ p hf2 hnext h2
  | cmp a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh a p hf (fun va _ _ hf1 h1 => ?_) h
    refine operand_gh b p hf1 (fun vb _ d₂'' hf2 h2 => ?_) h1
    refine hnext _ d₂'' ?_ h2
    exact hf2
  | mul src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    intro sf zf af pf
    have h2 := h1 sf zf af pf
    cases w <;> (dsimp only [MachineData.setReg] at h2 ⊢; refine hnext _ d₂' ?_ h2; exact hf1)
  | mulx r_hi r_lo src1 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src1 p hf (fun a _ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | imul1 src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    intro sf zf af pf
    have h2 := h1 sf zf af pf
    cases w <;> (dsimp only [MachineData.setReg] at h2 ⊢; refine hnext _ d₂' ?_ h2; exact hf1)
  | imul dst src1 src2 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src1 p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_gh src2 p hf1 (fun b _ _ hf2 h2 => ?_) h1
    refine set_gh _ _ p hf2 (fun _ d₂''' hf3 h3 => ?_) h2
    intro sf zf af pf
    refine hnext _ d₂''' ?_ (h3 sf zf af pf)
    exact hf3
  | test a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh a p hf (fun va _ _ hf1 h1 => ?_) h
    refine operand_gh b p hf1 (fun vb _ d₂'' hf2 h2 => ?_) h1
    intro af
    refine hnext _ d₂'' ?_ (h2 af)
    exact hf2
  | and dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_gh src p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    intro af
    exact set_status_gh dst _ _ p hf2 hnext (h2 af)
  | or dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_gh src p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    intro af
    exact set_status_gh dst _ _ p hf2 hnext (h2 af)
  | xor dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_gh src p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    intro af
    exact set_status_gh dst _ _ p hf2 hnext (h2 af)
  | not dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a _ _ hf1 h1 => ?_) h
    exact set_gh dst _ p hf1 hnext h1
  | shl dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_gh dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_gh (fun cf h2 => ?_) (h1 af)
      refine choice_gh (fun of h3 => ?_) h2
      exact set_status_gh dst _ _ p hf1 hnext h3
  | shr dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_gh dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_gh (fun cf h2 => ?_) (h1 af)
      refine choice_gh (fun of h3 => ?_) h2
      exact set_status_gh dst _ _ p hf1 hnext h3
  | sar dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_gh dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_gh (fun of h2 => ?_) (h1 af)
      exact set_status_gh dst _ _ p hf1 hnext h2
  | shrd dst src count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_gh dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hgt : count.interpMasked m₁ p w > w.bits
      · simp only [hgt, ↓reduceIte, Kraken.Effects.AllAcc] at h1 ⊢
        intro st v
        exact set_status_gh dst v st p hf1 hnext (h1 st v)
      · simp only [hgt, ↓reduceIte, Kraken.Effects.AllAcc] at h1 ⊢
        intro af
        refine choice_gh (fun of h3 => ?_) (h1 af)
        exact set_status_gh dst _ _ p hf1 hnext h3
  | shld dst src count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_gh dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hgt : count.interpMasked m₁ p w > w.bits
      · simp only [hgt, ↓reduceIte, Kraken.Effects.AllAcc] at h1 ⊢
        intro st v
        exact set_status_gh dst v st p hf1 hnext (h1 st v)
      · simp only [hgt, ↓reduceIte, Kraken.Effects.AllAcc] at h1 ⊢
        intro af
        refine choice_gh (fun of h3 => ?_) (h1 af)
        exact set_status_gh dst _ _ p hf1 hnext h3
  | rol dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_gh dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_gh (fun of h2 => ?_) h1
      exact set_status_gh dst _ _ p hf1 hnext h2
  | ror dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_gh dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_gh (fun of h2 => ?_) h1
      exact set_status_gh dst _ _ p hf1 hnext h2
  | rcr dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_gh dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_gh (fun of h2 => ?_) h1
      exact set_status_gh dst _ _ p hf1 hnext h2
  | rcl dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_gh dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_gh (fun of h2 => ?_) h1
      exact set_status_gh dst _ _ p hf1 hnext h2
  | bswap dst =>
    cases w with
    | W32 =>
      dsimp only [Operation.interp, MachineData.setReg] at h ⊢
      refine hnext _ d₂ ?_ h
      exact hf
    | W64 =>
      dsimp only [Operation.interp, MachineData.setReg] at h ⊢
      refine hnext _ d₂ ?_ h
      exact hf
    | W8 =>
      dsimp only [Operation.interp, Kraken.Effects.AllAcc, MachineData.setReg] at h ⊢
      intro v
      refine hnext _ d₂ ?_ (h v)
      exact hf
    | W16 =>
      dsimp only [Operation.interp, Kraken.Effects.AllAcc, MachineData.setReg] at h ⊢
      intro v
      refine hnext _ d₂ ?_ (h v)
      exact hf
  | bt a b =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_gh a b p _ hf hnext h
  | bts dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_gh dst src p _ hf hnext h
  | btr dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_gh dst src p _ hf hnext h
  | btc dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_gh dst src p _ hf hnext h
  | div src =>
    rw [interp_div] at h ⊢
    refine regOrMem_gh src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    rw [udivN_dmem, udivSet_dmem]
    exact divTail_gh (by rw [udivSet_dmem_eq]; exact hf1) hnext h1
  | idiv src =>
    rw [interp_idiv] at h ⊢
    refine regOrMem_gh src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    rw [sdivN_dmem, sdivSet_dmem]
    exact divTail_gh (by rw [sdivSet_dmem_eq]; exact hf1) hnext h1
  | tzcnt dst src | lzcnt dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ (h1 st); exact hf1
  | bsf dst src | bsr dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    have h2 := h1 st
    dsimp only at h2 ⊢
    cases hz : (a == 0) <;>
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, MachineData.setReg] at h2 ⊢
      refine hnext _ d₂' ?_ h2
      exact hf1
  | popcnt dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1; exact hf1
  | xchg dst src =>
    cases dst with
    | reg r =>
      dsimp only [Operation.interp, MachineData.setReg] at h ⊢
      refine hnext _ d₂ ?_ h; exact hf
    | mem a =>
      dsimp only [Operation.interp] at h ⊢
      refine rmw_gh hf _ w _ (fun old m₁ d₂' hf1 h1 => ?_) h
      dsimp only [MachineData.setReg] at h1 ⊢
      refine hnext _ d₂' ?_ h1; exact hf1
  | xadd dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    refine set_status_gh dst _ _ p hf1 (fun m₂ d₂'' hf2 h2 => ?_) h1
    by_cases hc : (dst == .reg src) = true
    · simp only [hc, ↓reduceIte] at h2 ⊢
      exact hnext _ d₂'' hf2 h2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, MachineData.setReg] at h2 ⊢
      refine hnext _ d₂'' ?_ h2; exact hf2
  | cmpxchg dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    by_cases hc : (a == m.regs.get (.low .rax w)) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_status_gh dst _ _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases dst with
      | reg r =>
        dsimp only [MachineData.setReg] at h1 ⊢
        refine hnext _ d₂' ?_ h1; exact hf1
      | mem _ =>
        refine set_status_gh _ _ _ p hf1 (fun m₂ d₂'' hf2 h2 => ?_) h1
        dsimp only [MachineData.setReg] at h2 ⊢
        refine hnext _ d₂'' ?_ h2; exact hf2
  | rorx dst src imm | shlx dst src imm | shrx dst src imm | sarx dst src imm =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1; exact hf1
  | jcc cc l =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : cc.interp m.status = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ _ hf h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
  | jrcxz l =>
    dsimp only [Operation.interp] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact hjmp _ _ _ hf h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hnext _ _ hf h
  | loop cond l =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    rcases cond with _ | (_ | _) <;> dsimp only at h ⊢ <;>
    · refine ite_gh (fun h' => ?_) (fun h' => ?_) h
      · refine hjmp _ _ d₂ ?_ h'; exact hf
      · refine hnext _ d₂ ?_ h'; exact hf
  | prefetch _ _ => exact hnext _ _ hf h
  | jmp tgt =>
    dsimp only [Operation.interp] at h ⊢
    exact relRegOrMem_gh tgt p hf (fun _ _ _ hf1 h1 => hjmp _ _ _ hf1 h1) h
  | call tgt =>
    dsimp only [Operation.interp] at h ⊢
    refine relRegOrMem_gh tgt p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    exact store_gh (m := { m₁ with regs := m₁.regs.set64 .rsp (m₁.regs.get64 .rsp - Width.W64.bytesv) })
      hf1 _ _ (fun _ _ hf2 h2 => hjmp _ _ _ hf2 h2) h1
  | ret =>
    dsimp only [Operation.interp] at h ⊢
    refine load_gh hf _ .W64 (fun ra _ d₂' hf1 h1 => ?_) h
    refine hjmp _ _ d₂' ?_ h1
    exact hf1
  | cld =>
    dsimp only [Operation.interp] at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf
  | std =>
    dsimp only [Operation.interp] at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf
  | nop => exact hnext _ _ hf h
  | pause | fence _ | endbr64 => exact hnext _ _ hf h
  | ud2 => simp only [Operation.interp, Kraken.Effects.AllAcc] at h
  | cbw =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    refine hnext _ d₂ ?_ h; exact hf
  | lock op a =>
    cases op <;> dsimp only [Operation.interp] at h ⊢ <;>
    refine rmw_gh hf _ w _ (fun old m₁ d₂' hf1 h1 => ?_) h <;>
    dsimp only [MachineData.setReg] at h1 ⊢
    all_goals first
      | (refine hnext _ d₂' ?_ h1; exact hf1)
      | (by_cases hc : (old == m.regs.get (.low .rax w)) = true
         · simp only [hc, ↓reduceIte] at h1 ⊢
           refine hnext _ d₂' ?_ h1; exact hf1
         · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
           refine hnext _ d₂' ?_ h1; exact hf1)
  | bzhi dst src _ | blsr dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ (h1 st); exact hf1
  | andn dst _ src2 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh src2 p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ (h1 st); exact hf1
  | pdep dst _ mask | pext dst _ mask =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_gh mask p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1; exact hf1

/-- Reading the low `n` bits of an AVX operand (`AvxRegOrMem.interpLow`) frames. -/
private theorem interpLow_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (n : Width) (o : AvxRegOrMem w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : n.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interpLow n m p ret₁).AllAcc Rd₀ Wr₀ P) :
    (o.interpLow n { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a => exact load_gh hf _ n hret h

/-- Reading the low 64 bits of an AVX operand (`AvxRegOrMem.interp64`) frames. -/
private theorem interp64_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (o : AvxRegOrMem w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interp64 m p ret₁).AllAcc Rd₀ Wr₀ P) :
    (o.interp64 { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a => exact load_gh hf _ .W64 hret h

private theorem foldr_gh {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {α β : Type} (l : List α)
    {f₁ f₂ : α → (β → MachineData → Effects) → β → MachineData → Effects}
    {k₁ k₂ : β → MachineData → Effects} {P Q : MachineState → Prop}
    (hk : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (k₁ v m₁).AllAcc Rd₀ Wr₀ P → (k₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (hf : ∀ i {g₁ g₂ : β → MachineData → Effects},
      (∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
        (g₁ v m₁).AllAcc Rd₀ Wr₀ P → (g₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q) →
      ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
        (f₁ i g₁ v m₁).AllAcc Rd₀ Wr₀ P → (f₂ i g₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q) :
    ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (l.foldr f₁ k₁ v m₁).AllAcc Rd₀ Wr₀ P → (l.foldr f₂ k₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

private theorem foldr_gh' {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {α : Type} (l : List α)
    {f₁ f₂ : α → (MachineData → Effects) → MachineData → Effects}
    {k₁ k₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hk : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (k₁ m₁).AllAcc Rd₀ Wr₀ P → (k₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (hf : ∀ i {g₁ g₂ : MachineData → Effects},
      (∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
        (g₁ m₁).AllAcc Rd₀ Wr₀ P → (g₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q) →
      ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
        (f₁ i g₁ m₁).AllAcc Rd₀ Wr₀ P → (f₂ i g₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q) :
    ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (l.foldr f₁ k₁ m₁).AllAcc Rd₀ Wr₀ P → (l.foldr f₂ k₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

private theorem loadMasked_gh {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (n : Width) {w : AvxWidth}
    (mask : BitVec w.bits)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd₀ Wr₀ P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.loadMasked addr n mask ret₁).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).loadMasked addr n mask ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.loadMasked at h ⊢
  exact foldr_gh _ hret (fun _ _ _ hg _ _ _ hf1 h1 =>
    ite_gh (fun h2 => load_gh hf1 _ n (fun _ _ _ hf2 h3 => hg _ _ _ hf2 h3) h2)
      (fun h2 => hg _ _ _ hf1 h2) h1) _ _ _ hf h

private theorem storeMasked_gh {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (n : Width) {w : AvxWidth}
    (mask v : BitVec w.bits)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd₀ Wr₀ P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.storeMasked addr n mask v ret₁).AllAcc Rd₀ Wr₀ P) :
    (({ m with dmem := d₂ }).storeMasked addr n mask v ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.storeMasked at h ⊢
  exact foldr_gh' _ hret (fun _ _ _ hg _ _ hf1 h1 =>
    ite_gh (fun h2 => store_gh hf1 _ _ (fun _ _ hf2 h3 => hg _ _ hf2 h3) h2)
      (fun h2 => hg _ _ hf1 h2) h1) _ _ hf h

private theorem avxOperation_interp_gh [Kraken.Labels] [AddressSize] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (op : AvxOperation w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd₀ Wr₀ P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (op.interp p m next₁).AllAcc Rd₀ Wr₀ P) :
    (op.interp p { m with dmem := d₂ } next₂).AllAcc Rd Wr Q := by
  cases op
  all_goals
    dsimp only [AvxOperation.interp, MachineData.setAvxReg, MachineData.setAvxLegacyReg,
      MachineData.setReg, linear_dmem] at h ⊢
    repeat
      first
      | with_reducible exact setAvx_gh _ _ p _ hf hnext h
      | with_reducible exact setAvxLegacy_gh _ _ p _ hf hnext h
      | with_reducible exact set_gh _ _ p hf hnext h
      | with_reducible exact store_gh hf _ _ hnext h
      | with_reducible exact storeMasked_gh hf _ _ _ _ hnext h
      | (with_reducible refine avxRegOrMem_gh _ p _ hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine avxShiftCount_gh _ p _ hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine regOrMem_gh _ p hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine interpLow_gh _ _ p hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine interp64_gh _ p hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine interpLowBytes_gh _ _ p (lowBytes_lt _ _ _) hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine load_gh hf _ _ ?_ h; intro _ _ _ hf h)
      | (with_reducible refine loadMasked_gh hf _ _ _ ?_ h; intro _ _ _ hf h)
    first
    | done
    | (have h2 := fun d hf₁ ↦ hnext _ d hf₁ h; exact h2 _ hf)

private theorem directive_interp_gh [Kraken.Labels] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem}
    (d : Directive) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd₀ Wr₀ P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (hjmp : ∀ a m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (jmp₁ a m₁).AllAcc Rd₀ Wr₀ P → (jmp₂ a { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (d.interp m p next₁ jmp₁).AllAcc Rd₀ Wr₀ P) :
    (d.interp { m with dmem := d₂ } p next₂ jmp₂).AllAcc Rd Wr Q := by
  cases d with
  | label _ => exact hnext _ _ hf h
  | instr i =>
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Kraken.Effects.AllAcc] at h ⊢
    cases i with
    | regular addr_sz op_sz op =>
      letI : AddressSize := ⟨addr_sz⟩
      exact operation_interp_gh op p hf hnext hjmp h
    | avx addr_sz op_sz op =>
      letI : AddressSize := ⟨addr_sz⟩
      exact avxOperation_interp_gh op p hf hnext h
  | byteArray bs =>
    unfold Directive.interp at h ⊢
    by_cases he : bs.isEmpty = true
    · simp only [he, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.AllAcc] at h
  | word n _ =>
    cases n with
    | zero => exact hnext _ _ hf h
    | succ _ => exact False.elim h
  | align a pad =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i ha
      simp only [ha, ↓reduceIte]
      exact hnext _ _ hf h
    · rename_i ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hp
        simp only [hp, ↓reduceIte]
        exact hnext _ _ hf h
      · rename_i hp
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        cases pad with
        | none => exact False.elim h
        | some b =>
          dsimp only at h ⊢
          split at h
          · rename_i hb
            simp only [hb, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
            exact hnext _ _ hf h
          · exact False.elim h
  | nop _ =>
    dsimp only [Directive.interp, Kraken.Effects.AllAcc] at h ⊢
    exact hnext _ _ hf h
  | nops n =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i hn
      simp only [hn, ↓reduceIte]
      exact hnext _ _ hf h
    · rename_i hn
      simp only [hn, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
      exact hnext _ _ hf h

private theorem directives_interp_gh [Kraken.Labels] {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem}
    (ds : List (Kraken.Sized Directive)) (pc : Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : Int64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ a m₁ d₂', MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ a m₁).AllAcc Rd₀ Wr₀ P → (ret₂ a { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (Directives.interp ds m pc ret₁).AllAcc Rd₀ Wr₀ P) :
    (Directives.interp ds { m with dmem := d₂ } pc ret₂).AllAcc Rd Wr Q := by
  induction ds generalizing pc m d₂ with
  | nil => exact hret pc m d₂ hf h
  | cons hd tl ih =>
    unfold Directives.interp at h ⊢
    exact directive_interp_gh hd.directive ⟨pc, pc + .ofNat hd.size⟩ hf
      (fun m₁ d₂' hf' h' => ih (pc + .ofNat hd.size) hf' h') hret h

/-- **A confined step from the other memory**: from `d₂`, a step within `Rd` and `Wr` to the states that `P` allows from `d₁`, with their
registers, flags and program counter, the memories again two memories of the run. -/
theorem step1Acc_ghost {exe : Executable} {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ : DataMem} {m : MachineData} {pc : Int64} {d₂ : DataMem}
    {P : MachineState → Prop} (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) (h : Sym.step1Acc Rd₀ Wr₀ exe ⟨m, pc⟩ P) :
    Sym.step1Acc Rd Wr exe ⟨{ m with dmem := d₂ }, pc⟩ fun st ↦
      ∃ d₁, MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ st.data.dmem ∧ P ⟨{ st.data with dmem := d₁ }, st.pc⟩ := by
  unfold Sym.step1Acc Executable.step at h ⊢
  exact @directives_interp_gh (Kraken.Executable.labels exe) _ _ _ _ _ _ _ pc _ _ hf (fun pc s => .done ⟨s, pc⟩) (fun pc s => .done ⟨s, pc⟩)
    P (fun st ↦ ∃ d₁, MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ st.data.dmem ∧ P ⟨{ st.data with dmem := d₁ }, st.pc⟩)
    (fun _ m₁ _ hf' h' => ⟨m₁.dmem, hf', h'⟩) h

end

end NativeRustcX64
