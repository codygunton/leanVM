module

public import ProverAsm.P03.Loaded
import all ProverAsm.Runtime.X64.LayoutShards
import ProverAsm.Heavy

/-!
# The end: a recorded process has loaded the file

`loaded_of_recording` gives each clause of `P03C` from the certificate (`FileCert`), the tests of the recording (`RecOk`) and the premise `Shows`.
-/

set_option linter.concreteInstances false

namespace ProverAsm.P03

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

public section

variable {f : File} {C : ProverAsm.Runtime.X64.Ctx} {ph : List Phdr} {lk : Nat → Option Nat} {S : List (Nat × Nat)} {r : Rec} {run : EntryRun}
  {top size : Nat}

/-! ## The base -/

theorem base_facts (hp : f.phdrs = ph) (h : baseOk ph r top = true) :
    r.base % 4096 = 0 ∧ r.base + top < 2 ^ 64 ∧ ∀ p ∈ f.loadSegments, p.pVaddr + p.pMemsz ≤ top := by
  subst hp
  simp only [baseOk, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.all_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem held_any (hp : f.phdrs = ph) (h : FileTab f C) (hR : relocsK (loadPh ph) C = true) (hs : Shows r f run)
    (hm : mapsOk C ph r = true) (hb : baseOk ph r top = true) {a n : Nat}
    (hr : (∃ p ∈ f.loadSegments, p.pFlags &&& PF_W = 0 ∧ p.pFlags &&& PF_X = 0 ∧ p.pVaddr ≤ a ∧ a + n ≤ p.pVaddr + p.pFilesz) ∨
      ∃ lo hi, C.frm.rel = some (lo, hi) ∧ lo ≤ a ∧ a + n ≤ pageAlignDown hi) :
    CapturedData run.initial run.image.backing (BitVec.ofNat 64 run.image.base + BitVec.ofNat 64 a) n false := by
  obtain ⟨-, b2, b3⟩ := base_facts hp hb
  refine captured_held hp h hR hs hm ?_ hr
  rcases hr with ⟨p, hpm, -, -, h1, h2⟩ | ⟨lo, hi, e, h1, h2⟩
  · have := seg_bounds h (by subst hp; exact hR) hpm
    have := b3 p hpm
    omega
  · obtain ⟨p, hpm, hin, -⟩ := (maps_facts hp hm).2.2 lo hi e
    simp only [inSeg, Bool.and_eq_true, Nat.ble_eq] at hin
    have := b3 p hpm
    omega

/-! ## The bindings and the slots -/

private theorem find_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    rw [List.find?_cons, List.find?_cons, h x List.mem_cons_self, find_congr fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

/-- What `bindsOk` says of one binding. -/
private theorem bind_lib (hs : Shows r f run) (h : bindsOk r = true) {b : Bind} (hb : b ∈ r.binds) : okS b.sym = true ∧
    ∃ d, (run.loader :: run.libraries)[b.lib]? = some d ∧ r.libs[b.lib]? = some (libOf d) ∧
      ∃ e ∈ (libOf d).exec, e.1 ≤ b.target ∧ b.target < e.1 + e.2 := by
  have := List.all_eq_true.mp h b hb
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp this
  refine ⟨h1, ?_⟩
  split at h2
  · next L hL =>
    rw [← hs.libs.1, List.getElem?_map] at hL
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hL
    obtain ⟨e, he, h2⟩ := List.any_eq_true.mp h2
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h2
    exact ⟨d, hd, by rw [← hs.libs.1, List.getElem?_map, hd]; rfl, e, he, h2⟩
  · cases h2

theorem bound_eq (hs : Shows r f run) (h : bindsOk r = true) (l : Label) : run.bound l = r.bound (labelKey l) := by
  unfold EntryRun.bound Rec.bound
  rw [hs.bindings, List.find?_map, Option.map_map]
  have e : r.binds.find? ((fun b : Binding ↦ b.sym == l) ∘ fun b : Bind ↦
      (⟨strK b.sym, (run.loader :: run.libraries).getD b.lib run.loader, b.target⟩ : Binding)) =
      r.binds.find? fun b ↦ Nat.beq b.sym (labelKey l) := find_congr fun b hb ↦ by
    obtain ⟨h1, -⟩ := bind_lib hs h hb
    rw [Bool.eq_iff_iff, Nat.beq_eq]
    simp only [Function.comp_apply, beq_iff_eq]
    exact ⟨fun e ↦ by rw [← e, key_strK h1], fun e ↦ (eq_strK h1 e.symm).symm⟩
  rw [e]
  cases c : r.binds.find? fun b ↦ Nat.beq b.sym (labelKey l) with
  | none => rfl
  | some b =>
    obtain ⟨-, d, hd, hL, -⟩ := bind_lib hs h (List.mem_of_find?_eq_some c)
    simp only [Option.map_some, Option.bind_some, Function.comp_apply, hL, List.getD_eq_getElem?_getD, hd, Option.getD_some, libOf]

theorem binding_code (hs : Shows r f run) (h : bindsOk r = true) : ∀ b ∈ run.bindings,
    b.provider ∈ run.loader :: run.libraries ∧ FixedMapping run.initial b.provider b.target 1 true := by
  intro b hb
  rw [hs.bindings] at hb
  obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
  obtain ⟨-, d, hd, -, e, he, h1, h2⟩ := bind_lib hs h hm
  simp only [List.getD_eq_getElem?_getD, hd, Option.getD_some]
  have hm := List.mem_of_getElem? hd
  refine ⟨hm, ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hp, hc⟩ := List.mem_filter.mp hp
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  exact fixed_sub ((hs.libs.2 d hm).2 p hp hc.1 hc.2) h1 (by dsimp only at h2; omega)

/-- **A slot**: not writable, with the value of the test. -/
private theorem slot_at (hp : f.phdrs = ph) (h : FileTab f C) (hR : relocsK (loadPh ph) C = true) (hs : Shows r f run)
    (hm : mapsOk C ph r = true) (hb : baseOk ph r top = true) {a v : Nat} (hs' : slotIs C ph r a v = true) :
    CapturedData run.initial run.image.backing (BitVec.ofNat 64 run.image.base + BitVec.ofNat 64 a) 8 false ∧
      ProverAsm.Runtime.WordAt run.initial.state.data.dmem (BitVec.ofNat 64 run.image.base + BitVec.ofNat 64 a) 8 v ∧ a + 8 ≤ top := by
  have b3 := (base_facts hp hb).2.2
  unfold slotIs at hs'
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hs'
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs'
  obtain ⟨lo, hi, e, q1, q2⟩ := relro_range h ((h.relro_eq a 8).trans h2)
  refine ⟨held_any hp h hR hs hm hb (.inr ⟨lo, hi, e, q1, q2⟩), ?_⟩
  split at h5
  · next w hw =>
    obtain rfl := Nat.eq_of_beq_eq_true h5
    refine ⟨by rw [hs.place.1]; exact word_at hs hp h1 h3 hw h4, ?_⟩
    subst hp
    obtain ⟨p, hp, h3⟩ := List.any_eq_true.mp h3
    simp only [inSeg, Bool.and_eq_true, Nat.ble_eq] at h3
    have := b3 p hp
    omega
  · cases h5

/-! ## The thread -/

private theorem thread_facts {ls : List (Label × Nat)} (h : threadOk lk ls r size top = true) :
    r.block.length = r.below + 8 ∧ r.base + top + r.below ≤ r.fs ∧ r.fs - r.below + size < 2 ^ 64 ∧ r.fs + 8 ≤ 2 ^ 64 ∧
      covers dataMap r.maps (r.fs - r.below) (r.fs + 8) = true ∧ leNat (r.block.drop r.below) = r.fs ∧
      ∀ s ∈ ls, ∃ v, tlsOff (adrOf lk) r.below s.1 = some v ∧ v + s.2 ≤ r.below := by
  simp only [threadOk, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun s hs ↦ ?_⟩
  have := List.all_eq_true.mp h7 s hs
  split at this
  · next v hv => exact ⟨v, hv, Nat.le_of_ble_eq_true this⟩
  · cases this

private theorem cells_in {ls : List (Label × Nat)} {I : Image} (hI : I.locals = ls) (h : threadOk lk ls r size top = true) :
    ∀ c ∈ cellsIn (adrOf lk) r.below I, c.1 + c.2 ≤ r.below := by
  subst hI
  intro c hc
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.mp hc
  obtain ⟨v, hv, h2⟩ := (thread_facts h).2.2.2.2.2.2 s hs
  rw [hv, Option.map_some] at e
  obtain rfl := Option.some.inj e
  exact h2

/-! ## The code's bytes -/

/-- The bytes of a range that is executable and not writable, in the process. -/
private theorem code_bytes (h : FileTab f C) (hp : f.phdrs = ph) (hR : relocsK (loadPh ph) C = true) (hs : Shows r f run) (hw : wordsOk C ph S r = true)
    {va n : Nat} (hx : f.isExecNonWritable va n = true) {bs : ByteArray} (hb : f.vaddrToSlice va n = some bs) {i : Nat} {b : UInt8}
    (hi : bs.data.toList[i]? = some b) : run.initial.byteAt (run.image.base + va + i) = some b := by
  have hR' : relocsK f.loadSegments C = true := by subst hp; exact hR
  unfold File.isExecNonWritable File.vaddrFlags at hx
  unfold File.vaddrToSlice at hb
  cases hf : f.findLoadSegment va n with
  | none => rw [hf] at hx; cases hx
  | some p =>
    rw [hf] at hx hb
    simp only [Option.map_some, Bool.and_eq_true, beq_iff_eq] at hx
    unfold File.findLoadSegment at hf
    have hin := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨⟨i1, i2⟩, i3⟩ := hin
    have hpm := List.mem_of_find?_eq_some hf
    dsimp only at hb
    unfold sliceBytes at hb
    rw [ite_eq_left i3] at hb
    obtain rfl := Option.some.inj hb
    rw [Array.getElem?_toList, ByteArray.data_extract, Array.getElem?_extract] at hi
    split at hi
    · have hro := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (relocsK_ok h hR')).1).2 p hpm
      rw [hx.2, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hro
      have := (file_byte hs hpm (o := va - p.pVaddr + i) (by omega) (seg_bounds h hR' hpm).1
        (word_none h hp hw (.inl ⟨p, hpm, hx.2, by omega, by omega⟩) (free_byte h hro.1 (by omega)) (dyn_byte h hro.2 (by omega)))
        (by rw [← Nat.add_assoc]; exact hi)).1
      rw [hs.place.1, Nat.add_assoc]
      rwa [show p.pVaddr + (va - p.pVaddr + i) = va + i by omega] at this
    · cases hi

/-! ## The end -/

variable {fs : List FnAt} {ts : List TabAt} {X lib : List (FlatSec Instr ConstExpr)}

/-- **A recorded process has loaded the file and is at the first instruction of the entry `e`.** `c`: the certificate of the file. `h`: the tests of the
recording `r`, by evaluation. `hs`: the premise that the process `run` was as `r` says. -/
theorem loaded_of_recording {e : Entry} {a site : Nat} (c : FileCert f C ph lk fs ts X)
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ lib) = true) (he : lk (labelKey e.label) = some a)
    (h : RecOk C ph lk proveImageAll loaderNames r a site size top) (hs : Shows r f run) :
    P03C e f fs ts X lib hX run site r.below size top := by
  have adr' : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
      ∀ l a, layoutAddr (specOf fs ts) (layOf fs ts) X l = some a → (addrOf l).toNat = a := fun Lb Rf tp ↦ own_host (Lb := Lb) (Rf := Rf) (tp := tp) hX
  have hlk : layoutAddr (specOf fs ts) (layOf fs ts) X = adrOf lk := funext c.address
  have adr : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
      ∀ l a, lk (labelKey l) = some a → (addrOf l).toNat = a := fun Lb Rf tp l a h ↦ adr' Lb Rf tp l a ((c.address l).trans h)
  have ofs : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
      ∀ l a, lk (labelKey l) = some a → addrOf l = BitVec.ofNat 64 a := fun Lb Rf tp l a h ↦ by
    rw [← adr Lb Rf tp l a h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hp := c.phdrs
  have hR' : relocsK f.loadSegments C = true := by have := c.relocs; subst hp; exact this
  obtain ⟨b1, b2, b3⟩ := base_facts hp h.base
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := thread_facts h.thread
  have hL := fileLoadedAt c.tab hp c.relocs hs h.words h.relas
  obtain ⟨n1, n2⟩ := block_num (top := 0) (fs := r.fs) (k := r.below) (by omega) t4
  have hfs : (BitVec.ofNat 64 r.fs).toNat = r.fs := by rw [BitVec.toNat_ofNat]; omega
  have inload : ∀ {p}, p ∈ loadPh ph → p ∈ f.loadSegments := fun hm ↦ by subst hp; exact hm
  exact {
    image := hs.image
    base := by rw [hs.place.1]; exact ⟨b1, b2, b3⟩
    code := fun s hm hc ↦ by
      have hsc := c.code s hm hc
      refine ⟨hsc, ?_⟩
      have hx := hsc.1
      unfold File.isExecNonWritable File.vaddrFlags at hx
      cases hf : f.findLoadSegment s.vaddr s.byteLen with
      | none => rw [hf] at hx; cases hx
      | some p =>
        rw [hf] at hx
        simp only [Option.map_some, Bool.and_eq_true, beq_iff_eq] at hx
        unfold File.findLoadSegment at hf
        have hin := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
        have := fixed_seg c.tab hp c.relocs hs h.maps h.words (List.mem_of_find?_eq_some hf) hx.2 hin.1.1 hin.1.2
        rwa [hx.1] at this
    pairs := fun Lb Rf tp s hm hc l hl j hj ↦ by
      let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
      have hsc := c.code s hm hc
      have hraw : s ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) (X ++ lib) := by
        rw [raw_eq, ← List.append_assoc (ts.map tabSec), ← List.append_assoc]
        exact List.mem_append_left _ hm
      obtain ⟨-, -, bs, -, hbs, -⟩ := id hsc
      obtain ⟨k0, hinf, h7, h5, hadr0, hby⟩ := hsc.pair_site hX hraw hl hj
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have h12 := congrArg (·[i]?) (hby bs hbs)
        rw [List.getElem?_eq_getElem hi, Array.getElem?_toList, ByteArray.data_extract, Array.getElem?_extract] at h12
        split at h12
        · exact code_bytes c.tab hp c.relocs hs h.words hsc.1 hbs (by rw [Array.getElem?_toList]; exact h12)
        · cases h12
      · exact ⟨k0, hadr0, fun htls hplt _ hpre hself _ hmov _ cont ↦ TlsPair.relaxed_refines htls hplt hinf h7 h5 hpre hself hmov cont⟩
    tables := fun t ht ↦ by
      obtain ⟨p, hpm, hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp c.tables t ht)
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hk
      obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
      have hF := fixed_seg c.tab hp c.relocs hs h.maps h.words (inload hpm) k1 k3 k4
      rw [k2, bne_self_eq_false] at hF
      refine ⟨hF, fun i hi ↦ ?_⟩
      obtain ⟨-, q2, s, q3, q4⟩ := cutK_ok c.tab (List.all_eq_true.mp c.cut t ht)
      unfold File.vaddrToSlice at q3
      split at q3
      · cases q3
      · next p' hf =>
        unfold File.findLoadSegment at hf
        have hin := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
        obtain ⟨⟨i1, i2⟩, i3⟩ := hin
        have hpm' := List.mem_of_find?_eq_some hf
        dsimp only at q3
        unfold sliceBytes at q3
        rw [ite_eq_left i3] at q3
        obtain rfl := Option.some.inj q3
        have hget : t.1.2[i]? = some t.1.2[i] := List.getElem?_eq_getElem hi
        rw [← congrArg (·[i]?) q4, Array.getElem?_toList, ByteArray.data_extract, Array.getElem?_extract] at hget
        split at hget
        · have e1 : p'.pVaddr + (t.2 - p'.pVaddr + i) = t.2 + i := by omega
          have pr : Prot C f.loadSegments (staticsAt (adrOf lk) proveImageAll) (t.2 + i) :=
            .inl ⟨p, inload hpm, k1, by omega, by omega⟩
          have hro := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (relocsK_ok c.tab hR')).1).2 p (inload hpm)
          rw [k1, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hro
          have hd := dyn_byte c.tab hro.2 (i := t.2 + i - p.pVaddr) (by omega)
          rw [show p.pVaddr + (t.2 + i - p.pVaddr) = t.2 + i by omega] at hd
          have := (file_byte hs hpm' (o := t.2 - p'.pVaddr + i) (by omega) (seg_bounds c.tab hR' hpm').1
            (by rw [e1]; exact word_none c.tab hp h.words pr (free_byte c.tab q2 hi) hd)
            (by rw [← Nat.add_assoc]; exact hget)).2
          rw [hs.place.1, addr_add, Nat.add_assoc, ← e1]
          exact this
        · cases hget
    held := fun Lb Rf tp g hg ↦ by
      let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
      have hofs := ofs Lb Rf tp
      have hg' : ∃ g' ∈ roRg proveImageAll ++ roRg execOnly, g = g'.at := by
        rcases List.mem_append.mp hg with hg | hg <;> obtain ⟨g', hm, e⟩ := readOnly_at hg
        · exact ⟨g', List.mem_append_left _ hm, e.symm⟩
        · exact ⟨g', List.mem_append_right _ hm, e.symm⟩
      obtain ⟨⟨l, o, n⟩, hm, rfl⟩ := hg'
      have hk := List.all_eq_true.mp c.held _ hm
      unfold heldOk at hk
      dsimp only at hk
      split at hk
      · next a' ha =>
        show CapturedData _ _ (_ + (addrOf l + BitVec.ofNat 64 o)) n false
        rw [hofs l a' ha, addr_add]
        refine held_any hp c.tab c.relocs hs h.maps h.base ?_
        rcases Bool.or_eq_true_iff.mp hk with hk | hk
        · obtain ⟨p, hpm, hk⟩ := List.any_eq_true.mp hk
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hk
          exact .inl ⟨p, inload hpm, hk.1.1.1, hk.1.1.2, hk.1.2, hk.2⟩
        · split at hk
          · next lo hi e =>
            simp only [Bool.and_eq_true, Nat.ble_eq] at hk
            exact .inr ⟨lo, hi, e, hk⟩
          · cases hk
      · cases hk
    reloc := fun Lb Rf tp ↦ let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp; ⟨imageAt_base hL (adr' Lb Rf tp) c.prove, imageAt_base hL (adr' Lb Rf tp) c.exec⟩
    loaded := hL
    statics := fun Lb Rf tp s hm ↦ by
      let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
      have hofs := ofs Lb Rf tp
      have hk := List.all_eq_true.mp h.statics s hm
      split at hk
      · next a' ha =>
        obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.mp hk
        obtain ⟨p, hpm, k1⟩ := List.any_eq_true.mp k1
        simp only [inSeg, Bool.and_eq_true, Nat.ble_eq] at k1
        have := b3 p (inload hpm)
        rw [hofs _ _ ha, hs.place.1, addr_add]
        refine captured_data hs (by omega) k2 (Nat.le_refl _) (Nat.le_refl _) fun i hi ↦ ?_
        have := hs.memory p (inload hpm) (a' + i - p.pVaddr) (by omega)
        rw [show r.base + (p.pVaddr + (a' + i - p.pVaddr)) = r.base + a' + i by omega] at this
        exact ⟨_, this⟩
      · cases hk
    first := by
      rw [hlk]
      refine ⟨firstLoadedAt c.tab hp hs h.words h.relas h.first t1 (cells_in rfl h.thread) (by omega) t4, ?_⟩
      rw [hs.threads]
      exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h.first).1
    aligned := fun Lb Rf tp o ho ↦ by
      let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
      have hadr := adr Lb Rf tp
      have hk := List.all_eq_true.mp c.aligned o ho
      split at hk
      · next a' ha =>
        have hk := Nat.eq_of_beq_eq_true hk
        rw [hadr _ _ ha, hs.place.1]
        simp only [alignedObjects, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> dsimp only at hk ⊢ <;> omega
      · cases hk
    libs := hs.libs.2
    bindings := binding_code hs h.binds
    slots := fun Lb Rf tp ↦ by
      let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
      have hofs := ofs Lb Rf tp
      obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.mp h.slots
      have named : ∀ l ∈ loaderNames, ∃ a', lk (labelKey (gotLabel l)) = some a' ∧
          slotIs C ph r a' ((run.bound l).getD 0) = true ∧ (run.bound l).getD 0 ≠ r.base ∧
          ((run.bound l).getD 0 = 0 → l ∈ proveImageAll.weak) := fun l hl ↦ by
        have := List.all_eq_true.mp k1 l hl
        split at this
        · next a' ha =>
          rw [bound_eq hs h.binds]
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
          refine ⟨a', ha, this.1.1, fun e ↦ ?_, fun e ↦ this.2.resolve_left fun q ↦ ?_⟩
          · have := this.1.2
            rw [e, Nat.beq_refl] at this
            cases this
          · rw [e] at q
            cases q
        · cases this
      refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
      · have : ∃ a', lk (labelKey (gotLabel l)) = some a' ∧ slotIs C ph r a' ((run.bound l).getD 0) = true := by
          rcases List.mem_append.mp hl with hl | hl
          · obtain ⟨a', q1, q2, -⟩ := named l hl
            exact ⟨a', q1, q2⟩
          · obtain ⟨hl, hlay⟩ := List.mem_filter.mp hl
            rw [c.address] at hlay
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
            rw [hs.bindings] at hb
            obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
            have := List.all_eq_true.mp k2 b hm
            have hk := (bind_lib hs h.binds hm).1
            split at this
            · next a' ha =>
              refine ⟨a', ha, ?_⟩
              rw [bound_eq hs h.binds, key_strK hk]
              exact this
            · next hn =>
              rw [hn] at hlay
              cases hlay
        obtain ⟨a', q1, q2⟩ := this
        have e : gotAddr l = BitVec.ofNat 64 a' := hofs (gotLabel l) a' q1
        have hsl := slot_at hp c.tab c.relocs hs h.maps h.base q2
        rw [e]
        refine ⟨hsl.1, hsl.2.1, ?_⟩
        have := hsl.2.2
        rw [BitVec.toNat_ofNat]
        omega
      · obtain ⟨-, -, -, q3, q4⟩ := named l hl
        rw [hs.place.1]
        exact ⟨q3, q4⟩
    thread := fun Lb Rf tp ↦ by
      let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
      have hadr := adr Lb Rf tp
      rw [hs.fs, hfs]
      refine ⟨captured_data hs (by omega) t5 (by omega) (by omega) fun i hi ↦ ?_, ?_, fun s hm ↦ ?_⟩
      · have := hs.block (r.below + i) (by omega)
        rw [show r.fs - r.below + (r.below + i) = r.fs + i by omega] at this
        exact ⟨_, this⟩
      · have hb : BytesAt run.initial.state.data.dmem (BitVec.ofNat 64 r.fs) (r.block.drop r.below) := fun i hi ↦ by
          rw [List.length_drop] at hi
          have := (hs.block (r.below + i) (by omega)).2
          rw [show r.fs - r.below + (r.below + i) = r.fs + i by omega] at this
          rw [addr_add, this, List.getElem_drop]
        have := wordAt_bytes hb
        rwa [List.length_drop, t1, Nat.add_sub_cancel_left, t6] at this
      · obtain ⟨v, hv, hn⟩ := t7 s hm
        have hB : BlockAt (BitVec.ofNat 64 r.fs - BitVec.ofNat 64 r.below) r.below top := ⟨by omega, by omega⟩
        have := cell_nat (tb := BitVec.ofNat 64 r.fs) hadr (BitVec.sub_add_cancel _ _).symm hB hv hn
        rw [n1] at this
        have e : BitVec.ofNat 64 r.fs + addrOf s.1 = BitVec.ofNat 64 (r.fs - r.below + v) := by
          rw [← this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [e]
        refine captured_data hs (by omega) t5 (by omega) (by omega) fun i hi ↦ ?_
        have := hs.block (v + i) (by omega)
        rw [← Nat.add_assoc] at this
        exact ⟨_, this⟩
    above := by
      rw [hs.fs, n1, hs.place.1, hfs]
      omega
    call := fun Lb Rf tp ↦ by
      let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
      have hadr := adr Lb Rf tp
      have hofs := ofs Lb Rf tp
      have hk := h.call
      simp only [callOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Bool.not_eq_true'] at hk
      obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := hk
      obtain ⟨p, hpm, k7⟩ := List.any_eq_true.mp k7
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at k7
      obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := k7
      have hpm := inload hpm
      have hsp : (BitVec.ofNat 64 r.rsp).toNat = r.rsp := by rw [BitVec.toNat_ofNat]; omega
      have hbd := seg_bounds c.tab hR' hpm
      have hFx := fixed_seg c.tab hp c.relocs hs h.maps h.words hpm p2 p3 p4
      rw [p1] at hFx
      have hto := b3 p hpm
      refine ⟨?_, ?_, ?_, hFx, fun i hi ↦ ?_, ?_, ?_⟩
      · rw [hs.regs.1, k1, hs.place.1, hofs _ _ he, addr_add]
        rfl
      · rw [hs.regs.2.1, hs.place.1, ← k2]
        exact wordAt_of (by omega) fun i hi ↦ by
          rw [addr_add]
          exact (hs.stack i hi).2
      · rw [hs.regs.2.1]
        exact captured_data hs (by omega) k6 (by omega) (by omega) fun i hi ↦ ⟨_, hs.stack i hi⟩
      · have hro := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (relocsK_ok c.tab hR')).1).2 p hpm
        rw [p2, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hro
        have e1 : p.pVaddr + (site - p.pVaddr + i) = site + i := by omega
        have hlen : i < (callBytes site a).length := by simp [callBytes]; omega
        have hb : f.bytes.data[p.pOffset + (site - p.pVaddr + i)]? = some (callBytes site a)[i] := by
          have := congrArg (·[i]?) (bytesK_eq p5)
          rw [List.getElem?_map, List.getElem?_range hlen, List.getElem?_eq_getElem hlen, Option.map_some] at this
          rw [← this, c.tab.bytes]
          have hsz := c.tab.size_eq
          unfold img
          dsimp only
          rw [Array.getElem?_ofFn, dite_eq_left (by omega), Nat.add_assoc]
        have := (file_byte hs hpm (by omega) hbd.1 (word_none c.tab hp h.words (.inl ⟨p, hpm, p2, by omega, by omega⟩)
          (free_byte c.tab hro.1 (by omega)) (dyn_byte c.tab hro.2 (by omega))) hb).1
        rw [e1, ← Nat.add_assoc] at this
        rw [hs.place.1, this]
        simp only [hadr _ _ he]
      · rw [hs.regs.2.1, hsp]
        exact k3
      · rw [hs.regs.2.2]
        exact k5
    hole := by
      obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.mp h.hole
      rw [hs.place.1, hs.maps]
      refine ⟨Nat.blt_eq.mp k1, fun m hm ↦ ?_⟩
      have := List.all_eq_true.mp k2 m hm
      simpa only [Bool.or_eq_true, Nat.ble_eq] using this }

end

#guard_axioms loaded_of_recording

end ProverAsm.P03
