module

public import ProverAsm.P02CertSrc.OldRefs
public import ProverAsm.P02CertSrc.DecodeShift
public import ProverAsm.P02CertSrc.CodeUse
public import ProverAsm.Runtime.X64.TlsPairCheck
import ProverAsm.Heavy

/-!
# The old search over one function

`scan_function`: where the code of a function is in the file (`SecCode`), the old search over the function returns the function's sizes, and it records exactly the slots and the tables that the pinned code names (`symsRead`, `tabsRead`), each at the certificate's address.
The search decodes the function on a longer piece of the file than the verifier, and does not cut it at the thread-local accesses; `decode_mono` and `decode_shift` give the same instructions there.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.RdDec (IsNum decode_num decode_mono nopPadding_mono sub_of decode_shift nopPadding_shift sh_of decodeX64Instr_eq checkNopPadding_eq)

@[expose] public section

/-- The form of an instruction that the search reads: its operands relative to RIP are labels, and a call of `__tls_get_addr` is one of a thread-local access. -/
def readForm (e : Instr) : Bool :=
  (slotMems e).all ripForm && (dataMems e).all ripForm && (!OldElf.x64IsTlsGetAddrCall e || TlsPair.isTlsCall (.instr e))

/-- The import symbols that the code names, the last first. -/
def symsRead : _root_.Program → List Label
  | .instr e :: ds => symsRead ds ++ (slotMems e).filterMap slotSym
  | _ :: ds => symsRead ds
  | [] => []

/-- The labels of tables and statics that the code names, the last first; not those of a thread-local access. -/
def tabsRead : _root_.Program → List Label
  | .instr e :: ds => tabsRead ds ++ ((dataMems e).filterMap ripLabel).filter fun l ↦ !l.endsWith "@TLSLD"
  | _ :: ds => tabsRead ds
  | [] => []

/-- **The lists `gs` and `rs` of the search** name the symbols `ss` and the labels `ts`, each at the address `adr` has for it (for an address from 4096 to `2 ^ 62`). -/
structure Found (adr : Label → Option Nat) (ss ts : List Label) (gs rs : List (Label × Nat)) : Prop where
  slots : gs.map (·.1) = ss
  tabs : rs.map (·.1) = ts
  slotAt : ∀ p ∈ gs, ∃ l x, gotSymOf? l = some p.1 ∧ adr l = some x ∧ (4096 ≤ x → x < 2 ^ 62 → p.2 = x)
  tabAt : ∀ p ∈ rs, ∃ x, adr p.1 = some x ∧ (4096 ≤ x → x < 2 ^ 62 → p.2 = x)

end

public section

variable {adr : Label → Option Nat} {f : File} {va : Nat} {s : ByteArray}

theorem Found.nil : Found adr [] [] [] [] := ⟨rfl, rfl, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩

theorem Found.append {ss ts ss' ts' : List Label} {gs rs gs' rs' : List (Label × Nat)} (h : Found adr ss ts gs rs) (h' : Found adr ss' ts' gs' rs') :
    Found adr (ss ++ ss') (ts ++ ts') (gs ++ gs') (rs ++ rs') :=
  ⟨by rw [List.map_append, h.slots, h'.slots], by rw [List.map_append, h.tabs, h'.tabs], fun p hp ↦ (List.mem_append.mp hp).elim (h.slotAt p) (h'.slotAt p),
    fun p hp ↦ (List.mem_append.mp hp).elim (h.tabAt p) (h'.tabAt p)⟩

private theorem slot_list {pc np : Nat} : ∀ {l : List (AddrExpr × AddrExpr)}, (∀ p ∈ l, SameMem pc np adr p.1 p.2 ∧ ripForm p.1 = true ∧ IsNum p.2) →
    (l.filterMap fun p ↦ extractGotAddrRef np p.1 p.2).map (·.1) = (l.map (·.1)).filterMap slotSym ∧
      ∀ q ∈ l.filterMap (fun p ↦ extractGotAddrRef np p.1 p.2), ∃ l x, gotSymOf? l = some q.1 ∧ adr l = some x ∧ (4096 ≤ x → x < 2 ^ 62 → q.2 = x)
  | [], _ => ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | p :: l, h => by
    obtain ⟨h1, h2, h3⟩ := h p List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := slot_list fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have hg := got_ref h2 h1 h3
    rw [List.filterMap_cons, List.map_cons, List.filterMap_cons]
    cases hs : slotSym p.1 with
    | none => rw [hs] at hg; rw [show extractGotAddrRef np p.1 p.2 = none from hg]; exact ⟨ih1, ih2⟩
    | some s =>
      rw [hs] at hg
      obtain ⟨l', x, v, g1, g2, g3, g4⟩ := hg
      rw [g3]
      refine ⟨by rw [List.map_cons, ih1], fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨l', x, g1, g2, g4⟩
      · exact ih2 q hq

private theorem tab_list {pc np : Nat} : ∀ {l : List (AddrExpr × AddrExpr)}, (∀ p ∈ l, SameMem pc np adr p.1 p.2 ∧ ripForm p.1 = true ∧ IsNum p.2) →
    (l.filterMap fun p ↦ extractRipAddrRef np p.1 p.2).map (·.1) = (l.map (·.1)).filterMap ripLabel ∧
      ∀ q ∈ l.filterMap (fun p ↦ extractRipAddrRef np p.1 p.2), ∃ x, adr q.1 = some x ∧ (4096 ≤ x → x < 2 ^ 62 → q.2 = x)
  | [], _ => ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | p :: l, h => by
    obtain ⟨h1, h2, h3⟩ := h p List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := tab_list fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have hg := rip_ref h2 h1 h3
    rw [List.filterMap_cons, List.map_cons, List.filterMap_cons]
    cases hs : ripLabel p.1 with
    | none => rw [hs] at hg; rw [show extractRipAddrRef np p.1 p.2 = none from hg]; exact ⟨ih1, ih2⟩
    | some s =>
      rw [hs] at hg
      obtain ⟨x, v, g2, g3, g4⟩ := hg
      rw [g3]
      refine ⟨by rw [List.map_cons, ih1], fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨x, g2, g4⟩
      · exact ih2 q hq

/-- **What the search records at one matched instruction.** -/
theorem found_instr {pc np len off : Nat} {s : ByteArray} {e d : Instr} (hf : readForm e = true) (hm : x64InstrMatches e d pc np adr = true) (hd : decodeX64Instr s off pc = .ok (d, len))
    (hn : ∀ l ∈ (dataMems e).filterMap ripLabel, l.endsWith "@TLSLD" = false) :
    Found adr ((slotMems e).filterMap slotSym) (((dataMems e).filterMap ripLabel).filter fun l ↦ !l.endsWith "@TLSLD") (slotRefs np e d) (dataRefs np e d) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := same_mems hm
  have num := decode_num hd
  unfold readForm at hf
  simp only [Bool.and_eq_true] at hf
  have hd1 := slotPairs_snd e d
  have hd2 := dataPairs_snd e d
  obtain ⟨a1, a2⟩ := slot_list (pc := pc) (np := np) (adr := adr) (l := slotPairs e d) fun p hp ↦
    ⟨h1 p hp, List.all_eq_true.mp hf.1.1 _ (h2 ▸ List.mem_map_of_mem hp), num _ (.inl (hd1 p hp))⟩
  obtain ⟨b1, b2⟩ := tab_list (pc := pc) (np := np) (adr := adr) (l := dataPairs e d) fun p hp ↦
    ⟨h3 p hp, List.all_eq_true.mp hf.1.2 _ (h4 ▸ List.mem_map_of_mem hp), num _ (.inr (hd2 p hp))⟩
  refine ⟨by rw [← h2]; exact a1, ?_, a2, b2⟩
  rw [List.filter_eq_self.mpr fun l hl ↦ by rw [hn l hl]; rfl, ← h4]
  exact b1

/-! ## A stretch without a thread-local access -/

/-- The labels of the memory operands are labels of the instruction. -/
theorem ripLabel_mem {e : Instr} : ∀ l ∈ (dataMems e).filterMap ripLabel, l ∈ instrLabels e := by
  intro l hl
  obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hl
  have h1 : l ∈ exprLabels a.disp := by
    unfold ripLabel at h
    split at h
    · split at h
      · next hd => cases h; rw [hd]; exact List.mem_cons_self
      · next hd => cases h; rw [hd]; exact List.mem_cons_self
      · next hd => cases h; rw [hd]; exact List.mem_cons_self
      · cases h
    · cases h
  have rm : ∀ {w : Width} (o : RegOrMem w), a ∈ rmMem o → l ∈ rmLabels o := fun o ho ↦ by
    cases o with
    | reg r => exact absurd ho List.not_mem_nil
    | mem b => obtain rfl := List.mem_singleton.mp ho; exact h1
  have op : ∀ {w : Width} (o : Operand w), a ∈ opMem o → l ∈ opdLabels o := fun o ho ↦ by
    cases o with
    | regOrMem r => exact rm r ho
    | imm v => exact absurd ho List.not_mem_nil
  rcases e with ⟨aw, w, o⟩ | ⟨aw, w, o⟩
  · cases o <;> first
      | exact absurd ha List.not_mem_nil
      | exact List.mem_append.mpr ((List.mem_append.mp ha).symm.imp (rm _) (op _))
      | exact List.mem_append_right _ (rm _ ha)
      | (obtain rfl := List.mem_singleton.mp ha; exact h1)
  · exact List.mem_flatMap.mpr ⟨a, List.mem_reverse.mp ha, h1⟩

private theorem bind_ok {α β : Type} {x : Except String α} {g : α → Except String β} {b : β} (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- An instruction that names no `tls_index` and is no call of `__tls_get_addr` is no half of an access. -/
theorem no_half {s : ByteArray} {off : Nat} {e : Instr} {ds : _root_.Program} (h1 : ∀ l ∈ instrLabels e, l.endsWith "@TLSLD" = false) (h2 : OldElf.x64IsTlsGetAddrCall e = false) :
    OldElf.x64RelaxedTlsSize? s off e ds = none := by
  have h3 : OldElf.x64IsTlsLdLea e = false := by
    cases hc : OldElf.x64IsTlsLdLea e with
    | false => rfl
    | true =>
      unfold OldElf.x64IsTlsLdLea at hc
      split at hc
      · next disp =>
        unfold OldElf.x64TlsLdOperand? at hc
        split at hc
        · next l =>
          rw [h1 l (by simp [instrLabels, operationLabels, exprLabels])] at hc
          cases hc
        · next l =>
          rw [h1 l (by simp [instrLabels, operationLabels, exprLabels])] at hc
          cases hc
        · cases hc
      · cases hc
  unfold OldElf.x64RelaxedTlsSize? OldElf.x64TlsLeaPair
  rw [h3, h2]
  rfl

/-- The window `w` of the function's bytes `s`, from `o` on: what the decoder accepts there, it accepts on `s`. -/
def InWindow (w s : ByteArray) (o : Nat) : Prop :=
  (∀ i pc x, decodeX64Instr w i pc = .ok x → decodeX64Instr s (o + i) pc = .ok x) ∧ ∀ i n, checkNopPadding w i n = true → checkNopPadding s (o + i) n = true

theorem inWindow_of {t : ByteArray} {o n : Nat} (h : o + n ≤ t.size) : InWindow (t.extract o (o + n)) t o := by
  have e : t.extract o (o + n) = (t.extract o t.size).extract 0 (t.extract o (o + n)).size := by
    rw [ByteArray.extract_extract, ByteArray.size_extract]
    congr 1
    omega
  refine ⟨fun i pc x hx ↦ ?_, fun i m hx ↦ ?_⟩
  · rw [decodeX64Instr_eq] at hx ⊢
    rw [Nat.add_comm]
    exact decode_shift (sh_of t o) (decode_mono (sub_of e) hx)
  · rw [checkNopPadding_eq] at hx ⊢
    rw [Nat.add_comm, nopPadding_shift (sh_of t o)]
    exact nopPadding_mono (sub_of e) hx

/-- **The search over a stretch of a function** that the verifier's matcher accepts, without a thread-local access. -/
theorem scan_stretch {w : ByteArray} {o : Nat} (hw : InWindow w s o) : ∀ (ds : _root_.Program) (i idx : Nat) (rev res : List Nat),
    (∀ e, .instr e ∈ ds → readForm e = true ∧ OldElf.x64IsTlsGetAddrCall e = false ∧ ∀ l ∈ instrLabels e, l.endsWith "@TLSLD" = false) →
    matchX64Program.go w (va + o) adr (fun _ ↦ false) i idx rev ds = .ok res →
    ∃ tail, res = rev.reverse ++ tail ∧ i + tail.sum = w.size ∧ ∃ gs' rs', Found adr (symsRead ds) (tabsRead ds) gs' rs' ∧
      ∀ es sz cs gs rs, ∃ cs', OldElf.scanX64Func.go f va s (o + i) sz cs gs rs (ds ++ es) =
        OldElf.scanX64Func.go f va s (o + i + tail.sum) (tail.reverse ++ sz) cs' (gs' ++ gs) (rs' ++ rs) es
  | [], i, idx, rev, res, _, h => by
    unfold matchX64Program.go at h
    split at h
    · next hz =>
      cases h
      exact ⟨[], (List.append_nil _).symm, by simpa using hz, [], [], .nil, fun es sz cs gs rs ↦ ⟨cs, rfl⟩⟩
    · cases h
  | .label l :: ds, i, idx, rev, res, hf, h => by
    unfold matchX64Program.go at h
    obtain ⟨tail, h1, h2, gs', rs', h3, h4⟩ := scan_stretch hw ds i (idx + 1) rev res (fun e he ↦ hf e (List.mem_cons_of_mem _ he)) h
    refine ⟨tail, h1, h2, gs', rs', h3, fun es sz cs gs rs ↦ ?_⟩
    obtain ⟨cs', h4⟩ := h4 es sz cs gs rs
    exact ⟨cs', by rw [List.cons_append, OldElf.scanX64Func.go, h4]⟩
  | .instr e :: ds, i, idx, rev, res, hf, h => by
    unfold matchX64Program.go at h
    obtain ⟨⟨d, len⟩, hd, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
    · next hz =>
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · next hm =>
        obtain ⟨f1, f2, f3⟩ := hf e List.mem_cons_self
        obtain ⟨tail, h1, h2, gs', rs', h3, h4⟩ := scan_stretch hw ds (i + len) (idx + 1) (len :: rev) res (fun e he ↦ hf e (List.mem_cons_of_mem _ he)) h
        rw [Bool.not_eq_true', Bool.not_eq_false] at hm
        have hi := found_instr f1 hm hd fun l hl ↦ f3 l (ripLabel_mem l hl)
        refine ⟨len :: tail, by rw [h1, List.reverse_cons, List.append_assoc]; rfl, by rw [List.sum_cons]; omega, _, _, h3.append hi, fun es sz cs gs rs ↦ ?_⟩
        have hd' := hw.1 _ _ _ hd
        rw [Nat.add_assoc] at hd'
        obtain ⟨cs1, e1⟩ := scan_instr (f := f) (va := va) (s := s) (off := o + i) (ds := ds ++ es) (no_half f3 f2) hd' (by simpa using hz) sz cs gs rs
        obtain ⟨cs', h4⟩ := h4 es (len :: sz) cs1 (slotRefs (va + (o + i) + len) e d ++ gs) (dataRefs (va + (o + i) + len) e d ++ rs)
        refine ⟨cs', ?_⟩
        rw [List.cons_append, e1, Nat.add_assoc o i len, h4, List.reverse_cons, List.sum_cons]
        simp only [List.append_assoc, Nat.add_assoc, List.cons_append, List.nil_append]
  | .align a p :: ds, i, idx, rev, res, hf, h => by
    unfold matchX64Program.go at h
    split at h
    · next heq => cases heq
    · next heq => cases heq
    · next heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · next ha =>
        dsimp only at h
        split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hz =>
          obtain ⟨tail, h1, h2, gs', rs', h3, h4⟩ := scan_stretch hw ds _ (idx + 1) _ res (fun e he ↦ hf e (List.mem_cons_of_mem _ he)) h
          refine ⟨_ :: tail, by rw [h1, List.reverse_cons, List.append_assoc]; rfl, by rw [List.sum_cons]; omega, gs', rs', h3, fun es sz cs gs rs ↦ ?_⟩
          obtain ⟨cs', h4⟩ := h4 es (((a - (va + o + i) % a) % a) :: sz) cs gs rs
          refine ⟨cs', ?_⟩
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hz
          rw [List.cons_append, OldElf.scanX64Func.go]
          simp only [← Nat.add_assoc va o i, beq_eq_false_iff_ne.mpr hz.1, hw.2 _ _ hz.2, bind, Except.bind, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false, ha]
          rw [Nat.add_assoc o i, h4, List.reverse_cons, List.sum_cons]
          simp only [List.append_assoc, Nat.add_assoc, List.cons_append, List.nil_append]
    · next heq => cases heq
    · cases h
  | .byteArray _ :: _, _, _, _, _, _, h | .word _ _ :: _, _, _, _, _, _, h | .nop _ :: _, _, _, _, _, _, h | .nops _ :: _, _, _, _, _, _, h => by
    unfold matchX64Program.go at h
    cases h

/-! ## A whole function -/

theorem symsRead_append : ∀ a b : _root_.Program, symsRead (a ++ b) = symsRead b ++ symsRead a
  | [], b => (List.append_nil _).symm
  | .instr e :: ds, b => by rw [List.cons_append, symsRead, symsRead_append ds b, symsRead, List.append_assoc]
  | .label _ :: ds, b | .align _ _ :: ds, b | .byteArray _ :: ds, b | .word _ _ :: ds, b | .nop _ :: ds, b | .nops _ :: ds, b => symsRead_append ds b

theorem tabsRead_append : ∀ a b : _root_.Program, tabsRead (a ++ b) = tabsRead b ++ tabsRead a
  | [], b => (List.append_nil _).symm
  | .instr e :: ds, b => by rw [List.cons_append, tabsRead, tabsRead_append ds b, tabsRead, List.append_assoc]
  | .label _ :: ds, b | .align _ _ :: ds, b | .byteArray _ :: ds, b | .word _ _ :: ds, b | .nop _ :: ds, b | .nops _ :: ds, b => tabsRead_append ds b

private theorem pairs_left : ∀ (a b : List Directive), TlsPair.pairsFrom (a ++ b) = true → b.head?.any TlsPair.isTlsCall = false → TlsPair.pairsFrom a = true
  | [], _, _, _ => rfl
  | [d], b, h, hb => by
    have h := (Bool.and_eq_true_iff.mp h).1
    change (TlsPair.isTlsLea d == b.head?.any TlsPair.isTlsCall) = true at h
    rw [hb] at h
    exact Bool.and_eq_true_iff.mpr ⟨h, rfl⟩
  | d :: d' :: ds, b, h, hb => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨h1, pairs_left (d' :: ds) b h2 hb⟩

private theorem pairs_right : ∀ (a b : List Directive), TlsPair.pairsFrom (a ++ b) = true → TlsPair.pairsFrom b = true
  | [], _, h => h
  | _ :: a, b, h => pairs_right a b (Bool.and_eq_true_iff.mp h).2

/-- The parts of a function before and after an access have whole accesses too. -/
private theorem pairs_split {ds es : _root_.Program} {l : Label} (h : TlsPair.pairsWhole (ds ++ accessPair l ++ es) = true) : TlsPair.pairsWhole ds = true ∧ TlsPair.pairsWhole es = true := by
  unfold TlsPair.pairsWhole at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨h1, h2⟩ := h
  rw [List.append_assoc] at h1 h2
  refine ⟨⟨?_, pairs_left _ _ h2 rfl⟩, ?_, pairs_right _ _ (pairs_right _ _ h2)⟩
  · cases ds with
    | nil => rfl
    | cons d ds => exact h1
  · have h3 := pairs_right _ _ h2
    have h4 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h3).2).1
    exact (beq_iff_eq.mp h4).symm

/-- A part with whole accesses that names no `tls_index` has no call of `__tls_get_addr`. -/
private theorem no_call : ∀ {ds : List Directive}, TlsPair.pairsWhole ds = true → noIndex ds = true → ∀ d ∈ ds, TlsPair.isTlsCall d = false
  | [], _, _, _, h => absurd h List.not_mem_nil
  | d :: ds, hp, hi, x, hx => by
    unfold TlsPair.pairsWhole at hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨h1, h2⟩ := hp
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h2
    unfold noIndex at hi
    rw [List.all_cons, Bool.and_eq_true] at hi
    have hl : TlsPair.isTlsLea d = false := by
      cases hc : TlsPair.isTlsLea d with
      | false => rfl
      | true =>
        unfold TlsPair.isTlsLea at hc
        split at hc
        · next l =>
          have := hi.1
          simp [instrLabels, operationLabels, exprLabels, hc] at this
        · cases hc
    rw [hl] at h3
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · refine no_call (ds := ds) ?_ hi.2 x hx
      unfold TlsPair.pairsWhole
      rw [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨(beq_iff_eq.mp h3).symm, h4⟩

/-- One half of a relaxed access: the search goes over it and records nothing. -/
theorem scan_half {off len : Nat} {e : Instr} {ds : _root_.Program} (hr : OldElf.x64RelaxedTlsSize? s off e ds = some len) (sz : List Nat) (cs : List (String × Nat)) (gs rs : List (Label × Nat)) :
    OldElf.scanX64Func.go f va s off sz cs gs rs (.instr e :: ds) = OldElf.scanX64Func.go f va s (off + len) (len :: sz) cs gs rs ds := by
  rw [OldElf.scanX64Func.go]
  simp only [hr]

private theorem relaxed_window {bs t : ByteArray} {o : Nat} (ht : bs = t.extract 0 bs.size) (h : (bs.extract o (o + 12)).data.toList = relaxedBytes) : OldElf.x64RelaxedTlsAt t o = true := by
  have hs : (bs.extract o (o + 12)).size = 12 := congrArg List.length h
  rw [ByteArray.size_extract] at hs
  have hb : bs.size ≤ t.size := by
    have := congrArg ByteArray.size ht
    rw [ByteArray.size_extract] at this
    omega
  refine List.all_eq_true.mpr fun i hi ↦ beq_iff_eq.mpr ?_
  have hi := List.mem_range.mp hi
  have e : bs.extract o (o + 12) = t.extract o (o + 12) := by
    conv => lhs; rw [ht]
    rw [ByteArray.extract_extract]
    congr 1 <;> omega
  rw [e] at h
  have h := congrArg (·[i]?) h
  simp only [ByteArray.data_extract, Array.getElem?_toList, Array.getElem?_extract] at h
  rw [ite_eq_left (by have : t.data.size = t.size := rfl; omega)] at h
  rw [ParseFast.readU8_in (by omega)]
  rw [Array.getElem?_eq_getElem (by have : t.data.size = t.size := rfl; omega)] at h
  exact h

/-- **The search over the code of a function**, or over the rest of it from `off` on. `t` has the function's bytes `bs` and more after them. -/
theorem scan_code {bs t : ByteArray} (ht : bs = t.extract 0 bs.size) {off : Nat} {ds : _root_.Program} {ns : List Nat} (h : CodeAt bs va adr off ds ns)
    (hw : TlsPair.pairsWhole ds = true) (hf : ∀ e, .instr e ∈ ds → readForm e = true) (hz : off + ns.sum ≤ bs.size) :
    ∃ gs' rs', Found adr (symsRead ds) (tabsRead ds) gs' rs' ∧ ∀ es sz cs gs rs, ∃ cs', OldElf.scanX64Func.go f va t off sz cs gs rs (ds ++ es) =
      OldElf.scanX64Func.go f va t (off + ns.sum) (ns.reverse ++ sz) cs' (gs' ++ gs) (rs' ++ rs) es := by
  have hts : bs.size ≤ t.size := by
    have := congrArg ByteArray.size ht
    rw [ByteArray.size_extract] at this
    omega
  induction h with
  | @main off ds ns hi hm =>
    have e : bs.extract off (off + ns.sum) = t.extract off (off + ns.sum) := by
      conv => lhs; rw [ht]
      rw [ByteArray.extract_extract]
      congr 1 <;> omega
    rw [e] at hm
    have hnc := no_call hw hi
    obtain ⟨tail, h1, h2, gs', rs', h3, h4⟩ := scan_stretch (f := f) (inWindow_of (t := t) (o := off) (n := ns.sum) (by omega)) ds 0 0 [] ns (fun e he ↦ by
      have hx := hf e he
      refine ⟨hx, ?_, fun l hl ↦ ?_⟩
      · unfold readForm at hx
        have hx := (Bool.and_eq_true_iff.mp hx).2
        rw [hnc _ he, Bool.or_false, Bool.not_eq_true'] at hx
        exact hx
      · have := List.all_eq_true.mp hi _ he
        simp only [Bool.not_eq_true', List.any_eq_false] at this
        exact Bool.eq_false_iff.mpr (this l hl)) hm
    rw [List.reverse_nil, List.nil_append] at h1
    subst h1
    exact ⟨gs', rs', h3, h4⟩
  | @pair off ds es ns ms l h1 hl hb h2 ih1 ih2 =>
    simp only [List.sum_append, List.sum_cons] at hz
    obtain ⟨w1, w2⟩ := pairs_split hw
    obtain ⟨g1, r1, a1, b1⟩ := ih1 w1 (fun e he ↦ hf e (List.mem_append_left _ (List.mem_append_left _ he))) (by omega)
    obtain ⟨g2, r2, a2, b2⟩ := ih2 w2 (fun e he ↦ hf e (List.mem_append_right _ he)) (by omega)
    have hx := relaxed_window ht hb
    refine ⟨g2 ++ g1, r2 ++ r1, ?_, fun es' sz cs gs rs ↦ ?_⟩
    · have := a2.append a1
      rw [symsRead_append, symsRead_append, tabsRead_append, tabsRead_append]
      have e1 : symsRead (accessPair l) = [] := rfl
      have e2 : tabsRead (accessPair l) = [] := by
        show [] ++ [] ++ [l].filter (fun l ↦ !l.endsWith "@TLSLD") = []
        simp [hl]
      rw [e1, e2, List.nil_append, List.nil_append]
      exact this
    · obtain ⟨c1, b1⟩ := b1 (accessPair l ++ es ++ es') sz cs gs rs
      obtain ⟨c2, b2⟩ := b2 es' (5 :: 7 :: (ns.reverse ++ sz)) c1 (g1 ++ gs) (r1 ++ rs)
      refine ⟨c2, ?_⟩
      have p1 : ∀ x, OldElf.x64RelaxedTlsSize? t (off + ns.sum) (.regular .W64 .W64 (.lea (.low .rdi .W64) { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction }))
          (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction)))) :: x) = some 7 := fun x ↦ by
        unfold OldElf.x64RelaxedTlsSize? OldElf.x64TlsLeaPair OldElf.x64IsTlsLdLea OldElf.x64TlsLdOperand? OldElf.x64IsTlsGetAddrCall
        simp [hl, hx]
      have p2 : ∀ x, OldElf.x64RelaxedTlsSize? t (off + ns.sum + 7) (.regular .W64 .W64 (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction)))) x = some 5 := fun x ↦ by
        unfold OldElf.x64RelaxedTlsSize? OldElf.x64TlsLeaPair OldElf.x64IsTlsLdLea OldElf.x64IsTlsGetAddrCall
        simp [hx]
      rw [show ds ++ accessPair l ++ es ++ es' = ds ++ (accessPair l ++ es ++ es') by simp only [List.append_assoc], b1]
      unfold accessPair
      simp only [List.cons_append, List.nil_append]
      rw [scan_half (p1 _), scan_half (p2 _), Nat.add_assoc (off + ns.sum) 7 5, b2]
      simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.sum_append, List.sum_cons, Nat.add_assoc]
      rw [show 7 + (5 + ms.sum) = 12 + ms.sum by omega]

/-- **The old search over a function whose code is in the file**: it ends well, returns the sizes `ns`, and records what the pinned code names, at the certificate's addresses. -/
theorem scan_function {bs t : ByteArray} (ht : bs = t.extract 0 bs.size) {ds : _root_.Program} {ns : List Nat} (h : CodeAt bs va adr 0 ds ns)
    (hw : TlsPair.pairsWhole ds = true) (hf : ∀ e, .instr e ∈ ds → readForm e = true) (hz : ns.sum ≤ bs.size) :
    ∃ cs gs rs, OldElf.scanX64Func.go f va t 0 [] [] [] [] ds = .ok (ns, cs, gs, rs) ∧ Found adr (symsRead ds) (tabsRead ds) gs rs := by
  obtain ⟨gs, rs, h1, h2⟩ := scan_code (f := f) ht h hw hf (by omega)
  obtain ⟨cs, h2⟩ := h2 [] [] [] [] []
  refine ⟨cs, gs, rs, ?_, h1⟩
  rw [List.append_nil] at h2
  rw [h2, OldElf.scanX64Func.go]
  simp only [List.append_nil, List.reverse_reverse]
  rfl

end

#guard_axioms scan_function

end ProverAsm.P02CertSrc
