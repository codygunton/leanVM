module

public import ProverAsm.P03.Record
import ProverAsm.Heavy

/-!
# `P03C` from the certificate and a recording

`loaded_of_recording`: with `FileCert` (the file), `RecOk` (the tests of the recording) and `Shows` (the premise that the process was as the recording
says), the process has loaded the file. Each clause has a theorem of its own, which names the tests that it uses.
-/

namespace ProverAsm.P03

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

public section

/-! ## The lists of the recording -/

theorem WTree.all_get {p : Nat → Nat → Bool} : ∀ {T : WTree} {q v : Nat}, T.all p = true → T.get q = some v → p q v = true
  | .tip, _, _, _, h => by cases h
  | .node k v l r, q, w, ha, h => by
    simp only [WTree.all, Bool.and_eq_true] at ha
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    unfold WTree.get at h
    cases e : Nat.beq q k with
    | true =>
      rw [e] at h
      obtain rfl := Option.some.inj h
      rwa [Nat.eq_of_beq_eq_true e]
    | false =>
      rw [e, Bool.cond_false] at h
      cases e2 : Nat.blt q k with
      | true => rw [e2] at h; exact all_get h2 h
      | false => rw [e2] at h; exact all_get h3 h

theorem covers_ok {ok : Vma → Bool} : ∀ {ms : List Vma} {x e : Nat}, covers ok ms x e = true → ∀ a, x ≤ a → a < e →
    ∃ m ∈ ms, ok m = true ∧ m.contains a
  | [], _, _, h, a, h1, h2 => by
    have := Nat.le_of_ble_eq_true h
    omega
  | m :: ms, x, e, h, a, h1, h2 => by
    unfold covers at h
    cases c : ok m && Nat.ble m.address x with
    | true =>
      rw [c, Bool.cond_true] at h
      obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp c
      have c2 := Nat.le_of_ble_eq_true c2
      by_cases hm : a < m.address + m.length
      · exact ⟨m, List.mem_cons_self, c1, by omega, hm⟩
      · have hx : (bif Nat.ble x (m.address + m.length) then m.address + m.length else x) ≤ a := by
          cases Nat.ble x (m.address + m.length) with
          | true => simp only [Bool.cond_true]; omega
          | false => exact h1
        obtain ⟨m', hm', r⟩ := covers_ok h a hx h2
        exact ⟨m', List.mem_cons_of_mem _ hm', r⟩
    | false =>
      rw [c, Bool.cond_false] at h
      obtain ⟨m', hm', r⟩ := covers_ok h a h1 h2
      exact ⟨m', List.mem_cons_of_mem _ hm', r⟩

/-! ## The numbers of a word -/

theorem wordAt_of {d : DataMem} {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 64)
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (wordByte v i)) : ProverAsm.Runtime.WordAt d a 8 v := by
  have hb : BytesAt d a ((List.range 8).map (wordByte v)) := fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    simpa using h i hi
  have := wordAt_bytes hb
  rw [List.length_map, List.length_range] at this
  have e : leNat ((List.range 8).map (wordByte v)) = v := by
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, leNat, wordByte, UInt8.toNat_ofNat', Nat.reducePow]
    omega
  rwa [e] at this

variable {f : File} {C : ProverAsm.Runtime.X64.Ctx} {ph : List Phdr} {lk : Nat → Option Nat} {S : List (Nat × Nat)} {r : Rec} {run : EntryRun}

/-! ## The file -/

theorem free_byte (h : FileTab f C) {a n i : Nat} (hf : f.noRelasInRange a n = true) (hi : i < n) :
    ∀ q ∈ f.relas, ¬ (q.offset ≤ a + i ∧ a + i < q.offset + 8) := fun q hq hc ↦ by
  unfold File.noRelasInRange at hf
  have := List.all_eq_true.mp hf q hq
  rw [h.touch_eq hq, Bool.not_eq_true', ← Bool.not_eq_true, hits_iff] at this
  omega

theorem dyn_byte (h : FileTab f C) {a n i : Nat} (hl : loaderWrites f a n = false) (hi : i < n) :
    ∀ p ∈ C.frm.dyn, ¬ (p.1 ≤ a + i ∧ a + i < p.2) := fun p hp hc ↦ by
  rw [h.writes_eq] at hl
  unfold dynK at hl
  have := List.any_eq_false.mp hl p hp
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Nat.ble_eq] at this
  omega

theorem relro_range (h : FileTab f C) {a n : Nat} (hr : f.inRelro a n = true) :
    ∃ lo hi, C.frm.rel = some (lo, hi) ∧ lo ≤ a ∧ a + n ≤ pageAlignDown hi := by
  rw [h.relro_eq] at hr
  unfold relroK at hr
  split at hr
  · next lo hi e =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at hr
    refine ⟨lo, hi, e, hr.1.1.1, Nat.le_trans ?_ hr.2⟩
    unfold pageAlignUp PAGE_SIZE
    omega
  · cases hr

theorem seg_bounds (h : FileTab f C) (hR : relocsK f.loadSegments C = true) {p : Phdr} (hp : p ∈ f.loadSegments) :
    p.pFilesz ≤ p.pMemsz ∧ p.pOffset + p.pFilesz ≤ f.bytes.size := by
  have := (Bool.and_eq_true_iff.mp (relocsK_ok h hR)).2
  unfold File.loadSegmentsDisjoint at this
  have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp this).1 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1.2, this.1.1.2⟩

/-- **The recording has no word at a protected address without a relocation.** -/
theorem word_none (h : FileTab f C) (hp : f.phdrs = ph) (hw : wordsOk C ph S r = true) {a : Nat} (pr : Prot C f.loadSegments S a)
    (hrel : ∀ q ∈ f.relas, ¬ (q.offset ≤ a ∧ a < q.offset + 8)) (hdyn : ∀ p ∈ C.frm.dyn, ¬ (p.1 ≤ a ∧ a < p.2)) :
    r.words.get (a / 8 * 8) = none := by
  subst hp
  cases e : r.words.get (a / 8 * 8) with
  | none => rfl
  | some v =>
    exfalso
    have hk := WTree.all_get hw e
    unfold wordOk at hk
    obtain ⟨-, hk⟩ := Bool.and_eq_true_iff.mp hk
    rcases Bool.or_eq_true_iff.mp hk with hk | hk
    · rcases Bool.or_eq_true_iff.mp hk with hk | hk
      · obtain ⟨q, hq, hk⟩ := List.any_eq_true.mp hk
        rw [RTree.hit_eq h.wf, h.list] at hq
        have := Nat.eq_of_beq_eq_true hk
        exact hrel q (List.mem_filter.mp hq).1 (by omega)
      · obtain ⟨p, hp, hk⟩ := List.any_eq_true.mp hk
        simp only [Bool.and_eq_true, Nat.ble_eq] at hk
        exact hdyn p hp (by omega)
    · obtain ⟨hk, k3⟩ := Bool.and_eq_true_iff.mp hk
      obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.mp hk
      rcases pr with ⟨p, hp, hW, h1, h2⟩ | ⟨lo, hi, hr, h1, h2⟩ | ⟨t, ht, h1, h2⟩
      · have := List.all_eq_true.mp k1 p hp
        simp only [hW, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Nat.ble_eq] at this
        omega
      · rw [hr] at k2
        simp only [Bool.or_eq_true, Nat.ble_eq] at k2
        have : pageAlignDown hi % 8 = 0 := by unfold pageAlignDown PAGE_SIZE; omega
        omega
      · have := List.all_eq_true.mp k3 t ht
        simp only [Bool.or_eq_true, Nat.ble_eq] at this
        omega

/-! ## The bytes of the process -/

theorem addr_add (b a : Nat) : BitVec.ofNat 64 b + BitVec.ofNat 64 a = BitVec.ofNat 64 (b + a) := (BitVec.ofNat_add b a).symm

/-- **A byte of the file in the process.** -/
theorem file_byte (hs : Shows r f run) {p : Phdr} (hp : p ∈ f.loadSegments) {o : Nat} (ho : o < p.pFilesz) (hm : p.pFilesz ≤ p.pMemsz)
    (hn : r.words.get ((p.pVaddr + o) / 8 * 8) = none) {b : UInt8} (hb : f.bytes.data[p.pOffset + o]? = some b) :
    At run.initial (r.base + (p.pVaddr + o)) b := by
  have := hs.memory p hp o (by omega)
  unfold Rec.byte at this
  rw [hn] at this
  dsimp only at this
  rwa [ite_eq_left ho, hb, Option.getD_some] at this

/-- **A recorded word in the process.** -/
theorem word_shown (hs : Shows r f run) (hp : f.phdrs = ph) {k v : Nat} (hk : k % 8 = 0) (hm : (loadPh ph).any (inSeg k (k + 8)) = true)
    (hg : r.words.get k = some v) : ∀ i < 8, At run.initial (r.base + (k + i)) (wordByte v i) := by
  subst hp
  intro i hi
  obtain ⟨p, hp, hm⟩ := List.any_eq_true.mp hm
  simp only [inSeg, Bool.and_eq_true, Nat.ble_eq] at hm
  have := hs.memory p hp (k + i - p.pVaddr) (by omega)
  unfold Rec.byte at this
  rw [show p.pVaddr + (k + i - p.pVaddr) = k + i by omega, show (k + i) / 8 * 8 = k by omega, hg, show (k + i) % 8 = i by omega] at this
  exact this

theorem word_at (hs : Shows r f run) (hp : f.phdrs = ph) {k v : Nat} (hk : k % 8 = 0) (hm : (loadPh ph).any (inSeg k (k + 8)) = true)
    (hg : r.words.get k = some v) (hv : v < 2 ^ 64) :
    ProverAsm.Runtime.WordAt run.initial.state.data.dmem (BitVec.ofNat 64 r.base + BitVec.ofNat 64 k) 8 v :=
  wordAt_of hv fun i hi ↦ by
    rw [addr_add, addr_add, Nat.add_assoc]
    exact (word_shown hs hp hk hm hg i hi).2

/-- A relocation that the recording has done. -/
private theorem rela_at (h : FileTab f C) (hp : f.phdrs = ph) (hs : Shows r f run) (hq : relasOk C ph S r = true) {q : Rela} (hm : q ∈ f.relas)
    (ht : q.rType = R_X86_64_RELATIVE) (hr : (relroK C.frm q.offset 8 || within S q.offset 8) = true) :
    ProverAsm.Runtime.WordAt run.initial.state.data.dmem (BitVec.ofNat 64 r.base + BitVec.ofNat 64 q.offset) 8
      (BitVec.ofNat 64 r.base + q.addend.toBitVec).toNat := by
  have := List.all_eq_true.mp hq q (h.list ▸ hm)
  unfold relaOk at this
  rw [ht, hr, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  split at h3
  · next v hv =>
    have e := Nat.eq_of_beq_eq_true h3
    have e2 : (BitVec.ofNat 64 r.base + q.addend.toBitVec).toNat = v := by
      rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e2]
    exact word_at hs hp (Nat.eq_of_beq_eq_true h1) h2 hv (e2 ▸ BitVec.isLt _)
  · cases h3

/-- **The loader's rule holds** (`maps` is not used: the rule speaks of bytes alone). -/
theorem fileLoadedAt (h : FileTab f C) (hp : f.phdrs = ph) (hR : relocsK (loadPh ph) C = true) (hs : Shows r f run)
    (hw : wordsOk C ph S r = true) (hq : relasOk C ph S r = true) :
    FileLoadedAt f (BitVec.ofNat 64 run.image.base) run.initial.state.data.dmem where
  bytes p hpm hr o n ho hro hrel hl i hi b hb := by
    rw [hs.place.1, addr_add]
    have hb1 := seg_bounds h (by subst hp; exact hR) hpm
    refine (file_byte hs hpm (by omega) hb1.1 (word_none h hp hw ?_ ?_ ?_) hb).2
    · rcases hro with hro | hro
      · exact .inl ⟨p, hpm, hro, by omega, by omega⟩
      · obtain ⟨lo, hi', e, h1, h2⟩ := relro_range h hro
        exact .inr (.inl ⟨lo, hi', e, by omega, by omega⟩)
    · rw [← Nat.add_assoc]
      exact free_byte h hrel hi
    · rw [← Nat.add_assoc]
      exact dyn_byte h hl hi
  word _ q hm ht _ hro _ _ := by
    rw [hs.place.1]
    exact rela_at h hp hs hq hm ht (by rw [← h.relro_eq, hro, Bool.true_or])

theorem firstBytes_get {p : Phdr} {o n i : Nat} (hi : i < (firstBytes f p o n).length) :
    (firstBytes f p o n)[i] = if o + i < p.pFilesz then (f.bytes.data[p.pOffset + (o + i)]?).getD 0 else 0 := by
  simp [firstBytes]

theorem block_num {fs k top : Nat} (h1 : top + k ≤ fs) (h2 : fs + 8 ≤ 2 ^ 64) :
    (BitVec.ofNat 64 fs - BitVec.ofNat 64 k).toNat = fs - k ∧ BitVec.ofNat 64 fs - BitVec.ofNat 64 k = BitVec.ofNat 64 (fs - k) := by
  have e : BitVec.ofNat 64 fs - BitVec.ofNat 64 k = BitVec.ofNat 64 (fs - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat]
  exact ⟨by omega, rfl⟩

theorem firstLoadedAt (h : FileTab f C) (hp : f.phdrs = ph) (hs : Shows r f run)
    (hw : wordsOk C ph S r = true) (hq : relasOk C ph S r = true) {T : List (Nat × Nat)} (hT : firstCallOk C ph T r = true)
    (hb : r.block.length = r.below + 8) (hT' : ∀ c ∈ T, c.1 + c.2 ≤ r.below) (h1 : r.below ≤ r.fs) (h2 : r.fs + 8 ≤ 2 ^ 64) :
    FirstLoadedAt f S T (BitVec.ofNat 64 run.image.base) (run.fsBase - BitVec.ofNat 64 r.below) run.initial.state.data.dmem where
  data a n bs hS hd i hi := by
    have hn := dataBytes_length hd
    unfold dataBytes at hd
    split at hd
    · next p hf =>
      split at hd
      · next hc =>
        obtain rfl := Option.some.inj hd
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hin := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
        have hi' : i < n := by omega
        obtain ⟨t, ht, hS⟩ := List.any_eq_true.mp hS
        simp only [Bool.and_eq_true, Nat.ble_eq] at hS
        have e : p.pVaddr + (a - p.pVaddr + i) = a + i := by omega
        have hnone : r.words.get ((p.pVaddr + (a - p.pVaddr + i)) / 8 * 8) = none := by
          rw [e]
          exact word_none h hp hw (.inr (.inr ⟨t, ht, by omega, by omega⟩)) (free_byte h hc.1.2 hi') (dyn_byte h hc.2 hi')
        have := (hs.memory p (List.mem_of_find?_eq_some hf) (a - p.pVaddr + i) (by omega)).2
        unfold Rec.byte at this
        rw [hnone, e] at this
        rw [hs.place.1, addr_add, addr_add, Nat.add_assoc, firstBytes_get]
        exact this
      · cases hd
    · cases hd
  word _ q hm ht _ hro _ _ := by
    rw [hs.place.1]
    exact rela_at h hp hs hq hm ht (by rw [hro, Bool.or_true])
  thread v n bs hv hd i hi := by
    have hn := tlsBytesOf_length hd
    obtain ⟨c, hc, hv⟩ := List.any_eq_true.mp hv
    simp only [Bool.and_eq_true, Nat.ble_eq] at hv
    have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hT).2 c hc
    have hc' := hT' c hc
    split at ht
    · next bs' hbs =>
      have ht := beq_iff_eq.mp ht
      rw [← cell_eq h hp] at hbs
      have hn' := tlsBytesOf_length hbs
      unfold tlsBytesOf at hd hbs
      split at hd
      · next p e =>
        rw [e] at hbs
        dsimp only at hbs
        split at hd
        · split at hbs
          · obtain rfl := Option.some.inj hd
            obtain rfl := Option.some.inj hbs
            have hlt : v + i < r.block.length := by omega
            have key : r.block[v + i] = (firstBytes f p v n)[i] := by
              have hj : v + i - c.1 < (firstBytes f p c.1 c.2).length := by omega
              have h3 : (firstBytes f p c.1 c.2)[v + i - c.1] = (firstBytes f p v n)[i] := by
                rw [firstBytes_get, firstBytes_get, show c.1 + (v + i - c.1) = v + i by omega]
              rw [← h3]
              have h4 : ((r.block.drop c.1).take c.2)[v + i - c.1]? = (firstBytes f p c.1 c.2)[v + i - c.1]? := by rw [ht]
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show c.1 + (v + i - c.1) = v + i by omega,
                List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hj] at h4
              exact Option.some.inj h4
            have := (hs.block (v + i) hlt).2
            rw [key] at this
            rw [hs.fs, (block_num (top := 0) (by omega) h2).2, addr_add, addr_add, Nat.add_assoc]
            exact this
          · cases hbs
        · cases hd
      · cases hd
    · cases ht

/-! ## The mappings -/

theorem captured_of {s : Snapshot} {backing a n : Nat} {wr : Bool} (ha : n = 0 ∨ a < 2 ^ 64)
    (hm : ∀ i < n, ∃ v ∈ s.maps, v.contains (a + i) ∧ v.read = true ∧ v.write = wr ∧ v.exec = false ∧ (wr = false → v.backing = backing))
    (hb : ∀ i < n, ∃ b, At s (a + i) b)
    (hno : wr = false → ∀ w ∈ s.maps, w.backing = backing → w.shared = true → w.write = true → False) :
    CapturedData s backing (BitVec.ofNat 64 a) n wr := by
  intro i hi
  have e : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨v, hv, h1, h2, h3, h4, h5⟩ := hm i hi
  obtain ⟨b, hb1, hb2⟩ := hb i hi
  rw [e]
  exact ⟨v, hv, h1, h2, h3, h4, ⟨b, hb1, by rw [addr_add]; exact hb2⟩, fun hw ↦ ⟨h5 hw, fun w hw' q1 q2 q3 ↦ (hno hw w hw' q1 q2 q3).elim⟩⟩

private theorem dataMap_iff {m : Vma} (h : dataMap m = true) : m.read = true ∧ m.write = true ∧ m.exec = false := by
  simpa [dataMap, and_assoc] using h

private theorem ofSeg_iff {p : Phdr} {x : Bool} {m : Vma} (h : ofSeg r p x m = true) : m.read = true ∧ m.write = false ∧ m.exec = x ∧
    m.backing = r.backing ∧ m.fileOffset + (r.base + p.pVaddr) = p.pOffset + m.address := by
  simpa [ofSeg, and_assoc] using h

/-- The three parts of `mapsOk`. -/
theorem maps_facts (hp : f.phdrs = ph) (hm : mapsOk C ph r = true) :
    (∀ w ∈ r.maps, w.backing = r.backing → w.shared = true → w.write = true → False) ∧
    (∀ p ∈ f.loadSegments, p.pFlags &&& PF_W = 0 → p.pFlags &&& PF_R ≠ 0 ∧
      covers (ofSeg r p (p.pFlags &&& PF_X != 0)) r.maps (r.base + p.pVaddr) (r.base + p.pVaddr + p.pFilesz) = true) ∧
    ∀ lo hi, C.frm.rel = some (lo, hi) → ∃ p ∈ f.loadSegments, inSeg lo (pageAlignDown hi) p = true ∧
      covers (ofSeg r p false) r.maps (r.base + lo) (r.base + pageAlignDown hi) = true := by
  subst hp
  obtain ⟨hm, h3⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hm
  refine ⟨fun w hw e1 e2 e3 ↦ ?_, fun p hp hW ↦ ?_, fun lo hi e ↦ ?_⟩
  · have := List.all_eq_true.mp h1 w hw
    rw [e1, e2, e3, Nat.beq_refl] at this
    cases this
  · have := List.all_eq_true.mp h2 p hp
    simp only [hW, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact this
  · rw [e] at h3
    obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h3
    exact ⟨p, hp, Bool.and_eq_true_iff.mp h⟩

/-- **A range of a segment that is not writable is mapped from the file**, with the file's bytes. -/
theorem fixed_seg (h : FileTab f C) (hp : f.phdrs = ph) (hR : relocsK (loadPh ph) C = true) (hs : Shows r f run)
    (hm : mapsOk C ph r = true) (hw : wordsOk C ph S r = true) {p : Phdr} (hpm : p ∈ f.loadSegments) (hW : p.pFlags &&& PF_W = 0) {va n : Nat}
    (h1 : p.pVaddr ≤ va) (h2 : va + n ≤ p.pVaddr + p.pFilesz) :
    FixedMapping run.initial run.image va n (p.pFlags &&& PF_X != 0) := by
  intro i hi
  obtain ⟨m1, m2, -⟩ := maps_facts hp hm
  obtain ⟨hr, hc⟩ := m2 p hpm hW
  have hR' : relocsK f.loadSegments C = true := by subst hp; exact hR
  have hb := seg_bounds h hR' hpm
  obtain ⟨m, hm, hok, hin⟩ := covers_ok hc (r.base + va + i) (by omega) (by omega)
  obtain ⟨o1, o2, o3, o4, o5⟩ := ofSeg_iff hok
  have hro := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (relocsK_ok h hR')).1).2 p hpm
  rw [hW, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hro
  have hlt : va + i - p.pVaddr < p.pFilesz := by omega
  have e : p.pVaddr + (va + i - p.pVaddr) = va + i := by omega
  have hoff : p.pOffset + (va + i - p.pVaddr) < f.bytes.size := by omega
  have hbyte : f.bytes.data[p.pOffset + (va + i - p.pVaddr)]? = some (f.bytes.get _ hoff) := Array.getElem?_eq_getElem hoff
  have hnone : r.words.get ((p.pVaddr + (va + i - p.pVaddr)) / 8 * 8) = none :=
    word_none h hp hw (.inl ⟨p, hpm, hW, by omega, by omega⟩) (free_byte h hro.1 hlt) (dyn_byte h hro.2 hlt)
  have hat := (file_byte hs hpm hlt hb.1 hnone hbyte).1
  rw [e, ← Nat.add_assoc] at hat
  obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hpm
  refine ⟨p, by rw [hs.image.2.2]; exact hp1, beq_iff_eq.mp hp2, hr, hW, bne_iff_ne.symm, by omega, by omega, ?_⟩
  dsimp only
  rw [hs.place.1, hs.place.2, hs.maps, hs.image.1]
  refine ⟨m, hm, hin, o4, ?_, o1, o2, o3, ⟨_, dite_eq_left hoff, hat⟩, fun a ha q1 q2 q3 ↦ (m1 a ha (q1.trans o4) q2 q3).elim⟩
  unfold Vma.contains at hin
  omega

/-- **A protected range is mapped read-only from the file**: `heldOk`'s two cases. -/
theorem captured_held (hp : f.phdrs = ph) (h : FileTab f C) (hR : relocsK (loadPh ph) C = true) (hs : Shows r f run)
    (hm : mapsOk C ph r = true) {a n : Nat} (ha : r.base + a < 2 ^ 64)
    (hr : (∃ p ∈ f.loadSegments, p.pFlags &&& PF_W = 0 ∧ p.pFlags &&& PF_X = 0 ∧ p.pVaddr ≤ a ∧ a + n ≤ p.pVaddr + p.pFilesz) ∨
      ∃ lo hi, C.frm.rel = some (lo, hi) ∧ lo ≤ a ∧ a + n ≤ pageAlignDown hi) :
    CapturedData run.initial run.image.backing (BitVec.ofNat 64 run.image.base + BitVec.ofNat 64 a) n false := by
  obtain ⟨m1, m2, m3⟩ := maps_facts hp hm
  have hR' : relocsK f.loadSegments C = true := by subst hp; exact hR
  rw [hs.place.1, hs.place.2, addr_add]
  have key : ∀ p ∈ f.loadSegments, p.pVaddr ≤ a → a + n ≤ p.pVaddr + p.pMemsz → ∀ x e,
      covers (ofSeg r p false) r.maps x e = true → x ≤ r.base + a → r.base + a + n ≤ e →
      CapturedData run.initial r.backing (BitVec.ofNat 64 (r.base + a)) n false := fun p hpm h1 h2 x e hc h3 h4 ↦ by
    refine captured_of (.inr ha) (fun i hi ↦ ?_) (fun i hi ↦ ?_) fun _ ↦ by rw [hs.maps]; exact m1
    · obtain ⟨m, hm, hok, hin⟩ := covers_ok hc (r.base + a + i) (by omega) (by omega)
      obtain ⟨o1, o2, o3, o4, -⟩ := ofSeg_iff hok
      exact ⟨m, hs.maps ▸ hm, hin, o1, o2, o3, fun _ ↦ o4⟩
    · have := hs.memory p hpm (a + i - p.pVaddr) (by omega)
      rw [show r.base + (p.pVaddr + (a + i - p.pVaddr)) = r.base + a + i by omega] at this
      exact ⟨_, this⟩
  rcases hr with ⟨p, hpm, hW, hX, h1, h2⟩ | ⟨lo, hi, e, h1, h2⟩
  · have hb := seg_bounds h hR' hpm
    obtain ⟨-, hc⟩ := m2 p hpm hW
    rw [hX, bne_self_eq_false] at hc
    exact key p hpm h1 (by omega) _ _ hc (by omega) (by omega)
  · obtain ⟨p, hpm, hin, hc⟩ := m3 lo hi e
    simp only [inSeg, Bool.and_eq_true, Nat.ble_eq] at hin
    exact key p hpm (by omega) (by omega) _ _ hc (by omega) (by omega)

/-- **A writable range**: mapped as data. -/
theorem captured_data (hs : Shows r f run) {backing a n : Nat} (ha : a < 2 ^ 64) {x e : Nat} (hc : covers dataMap r.maps x e = true)
    (h1 : x ≤ a) (h2 : a + n ≤ e) (hb : ∀ i < n, ∃ b, At run.initial (a + i) b) : CapturedData run.initial backing (BitVec.ofNat 64 a) n true :=
  captured_of (.inr ha) (fun i hi ↦ by
    obtain ⟨m, hm, hok, hin⟩ := covers_ok hc (a + i) (by omega) (by omega)
    obtain ⟨o1, o2, o3⟩ := dataMap_iff hok
    exact ⟨m, hs.maps ▸ hm, hin, o1, o2, o3, fun h ↦ nomatch h⟩) hb fun h ↦ nomatch h

theorem fixed_sub {s : Snapshot} {o : Dso} {va n t k : Nat} {x : Bool} (h : FixedMapping s o va n x) (h1 : va ≤ t) (h2 : t + k ≤ va + n) :
    FixedMapping s o t k x := fun i hi ↦ by
  have := h (t - va + i) (by omega)
  simpa only [show va + (t - va + i) = t + i by omega, Nat.add_assoc, show va + (t - va + i) = t + i by omega] using this

/-! ## The objects at the load base -/

section
variable [Kraken.Labels] {B : BitVec 64} {d : DataMem} {adr : Label → Option Nat} {I : Image}

omit [Kraken.Labels] in
/-- `bytesAt_of_file` at the base `B`. -/
theorem bytesAt_base (hL : FileLoadedAt f B d) {a n : Nat} {bs : List UInt8} (h : fileBytes f a n = some bs) :
    BytesAt d (B + BitVec.ofNat 64 a) bs := by
  unfold fileBytes at h
  split at h
  · next p hp =>
    split at h
    · next hc =>
      injection h with h
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨hR, hw⟩, hr⟩, hl⟩ := hc
      have hb := List.find?_some hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have e : p.pVaddr + (a - p.pVaddr) = a := by omega
      intro i hi
      have hget : bs[i]? = some bs[i] := List.getElem?_eq_getElem hi
      rw [← congrArg (·[i]?) h] at hget
      rw [Array.getElem?_toList, ByteArray.data_extract, Array.getElem?_extract] at hget
      split at hget
      · next hlt =>
        have := hL.bytes p (List.mem_of_find?_eq_some hp) hR (a - p.pVaddr) n (by omega) (by rwa [e]) (by rwa [e])
          (by rwa [e]) i (by omega) _ (by rw [← Nat.add_assoc]; exact hget)
        rwa [← Nat.add_assoc, e, BitVec.ofNat_add, ← BitVec.add_assoc] at this
      · cases hget
    · cases h
  · cases h

/-- **The image's objects at the base**, from the check on the file and the loader's rule. -/
theorem imageAt_base (hL : FileLoadedAt f B d) (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) (h : imageOk f adr I = true) :
    ImageAt I B d := by
  simp only [imageOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hf, ht⟩, hp⟩, hs⟩, hj⟩, -⟩ := h
  have part : ∀ {l : Label} {o : Nat} {bs : List UInt8}, partOk f adr l o bs = true → BytesAt d (B + addrOf l + BitVec.ofNat 64 o) bs := fun h ↦ by
    unfold partOk at h
    split at h
    · next a ha =>
      rw [addr_ofNat hadr ha, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact bytesAt_base hL (beq_iff_eq.mp h)
    · cases h
  refine ⟨fun t h ↦ ?_, fun p h ↦ part (hp p h), fun s h ↦ ?_, fun j h i hi ↦ ?_⟩
  · have := part (ht t h).1
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · have h := hs s h
    unfold slotOk at h
    split at h
    · next a b ha hb =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨h1, ht⟩, hro⟩, -⟩ := h
      split at h1
      · next q hq =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨⟨⟨ho, hty⟩, hsy⟩, had⟩ := h1
        have hm : q ∈ f.relas := (List.mem_filter.mp (hq ▸ List.mem_singleton_self q)).1
        rw [← ho] at hq hro
        have hlw := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1 q hm
        simp only [hty, bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] at hlw
        have := hL.word ht q hm hty hsy hro hq hlw
        have e : q.addend.toBitVec = addrOf s.2.2 := BitVec.eq_of_toNat_eq (had.trans (hadr _ _ hb).symm)
        rwa [ho, BitVec.ofNat_add, ← addr_ofNat hadr ha, ← BitVec.add_assoc, e] at this
      · cases h1
    · cases h
  · have h := hj j h
    unfold jumpOk at h
    split at h
    · next a ha =>
      have h := List.all_eq_true.mp h i (List.mem_range.mpr hi)
      split at h
      · next bs t hb ht =>
        rw [Bool.and_eq_true, beq_iff_eq] at h
        rw [List.getElem?_eq_getElem hi, Option.bind_some] at ht
        rw [addr_ofNat hadr ha, addr_ofNat hadr ht, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact ⟨_, wordAt_leNat (bytesAt_base hL hb) h.1, beq_iff_eq.mp h.2⟩
      · cases h
    · cases h

end

end

end ProverAsm.P03
