import Elf.X64.Ud2Size
import Bridge.ProverAsm.Statement.Runtime.Libc

/-!
# The size of a thread-local pair in an accepted layout

`matchGo_pair`: where the first two bytes at a `tlsPair` are those of the relaxed form (`66 66`), the matcher gives
its `lea` the size 7 and its `call` the size 5: the decoder rejects a repeated `66`, so only the relaxed branch is left.
`addrOf_pair`: the address after such a pair is 12 above its own. The template is `Elf/X64/Ud2Size.lean`.
-/

namespace Wave0.LoadBind

open NativeRustc.ElfWitness NativeRustcX64 NativeRustc.Binary.X64 NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge ProverAsm.Runtime

/-- The pair's `lea`. -/
abbrev leaI (ld : Label) : Instr :=
  .regular .W64 .W64 (.lea (.low .rdi .W64)
    { base := some .rip, idx := none, disp := .sub (.label ld) .after_current_instruction })

/-- The pair's `call`. -/
abbrev callI : Instr :=
  .regular .W64 .W64 (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction)))

theorem tlsPair_eq (ld : Label) : tlsPair ld = [.instr (leaI ld), .instr callI] := rfl

/-- The first two bytes of the relaxed form. -/
def Starts6666 (bs : ByteArray) (off : Nat) : Prop :=
  readU8 bs off = some 0x66 ∧ readU8 bs (off + 1) = some 0x66

theorem starts_of_relaxed {bs : ByteArray} {off : Nat} (h : x64RelaxedTlsAt bs off = true) : Starts6666 bs off := by
  have h0 := List.all_eq_true.mp h 0 (by decide)
  have h1 := List.all_eq_true.mp h 1 (by decide)
  simp only [beq_iff_eq, Nat.add_zero] at h0 h1
  exact ⟨h0.trans rfl, h1.trans rfl⟩

attribute [local irreducible] readU8 tryDecodeNop in
/-- **The decoder rejects a repeated `66`.** -/
theorem decode_ne_ok {bs : ByteArray} {off pc : Nat} (h : Starts6666 bs off) (r : Instr × Nat) :
    decodeX64Instr bs off pc ≠ .ok r := by
  obtain ⟨h0, h1⟩ := h
  have hn : tryDecodeNop bs off = none := by
    unfold tryDecodeNop
    simp only [h0, h1]
    rfl
  intro hd
  unfold decodeX64Instr at hd
  obtain ⟨a, hc, -⟩ := bind_ok hd
  delta decodeX64InstrCore at hc
  rw [h0, h1, hn] at hc
  conv at hc => lhs; whnf
  rw [h1] at hc
  conv at hc => lhs; whnf
  cases hc

theorem callI_isCall : x64IsTlsGetAddrCall callI = true := by rfl

theorem callI_size {bs : ByteArray} {off : Nat} (ds : Program) (h7 : 7 ≤ off)
    (hr : x64RelaxedTlsAt bs (off - 7) = true) : x64RelaxedTlsSize? bs off callI ds = some 5 := by
  unfold x64RelaxedTlsSize?
  have h1 : x64TlsLeaPair callI ds = false := rfl
  rw [h1, callI_isCall, hr, decide_eq_true h7]
  rfl

theorem leaI_size {bs : ByteArray} {off len : Nat} {ld : Label} {ds : Program}
    (h : x64RelaxedTlsSize? bs off (leaI ld) ds = some len) : len = 7 ∧ x64RelaxedTlsAt bs off = true := by
  unfold x64RelaxedTlsSize? at h
  have h1 : x64IsTlsGetAddrCall (leaI ld) = false := rfl
  rw [h1] at h
  split at h
  · rename_i hc
    exact ⟨(Option.some.inj h).symm, (Bool.and_eq_true_iff.mp hc).2⟩
  · simp at h

theorem size_pos {bs : ByteArray} {off len : Nat} {e : Instr} {ds : Program}
    (h : x64RelaxedTlsSize? bs off e ds = some len) : 0 < len := by
  unfold x64RelaxedTlsSize? at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · cases h

theorem codeOffset_zero (F : Program) (szs : List Nat) : codeOffset F szs 0 = 0 := by simp [codeOffset]

theorem codeOffset_label (l : Label) (ds : Program) (t : List Nat) (j : Nat) :
    codeOffset (.label l :: ds) t (j + 1) = codeOffset ds t j := by
  unfold codeOffset
  rw [instrSizeList_unsized _ rfl]
  simp [directiveBytes]

theorem codeOffset_sized (d : Directive) (hd : sizedByLayout d = true) (hb : ∀ n, directiveBytes d n = max 1 n)
    (ds : Program) {s : Nat} (hs : 0 < s) (t : List Nat) (j : Nat) :
    codeOffset (d :: ds) (s :: t) (j + 1) = s + codeOffset ds t j := by
  unfold codeOffset
  rw [instrSizeList_sized _ hd, List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, hb]
  omega

/-- **The sizes the matcher returns at a pair whose first bytes are `66 66`**: 7 and 5. The second part is the
`call` alone, 7 bytes after the start of a relaxed form; the third is the end of the program. -/
theorem matchGo_pair (bytes : ByteArray) (vaddr : Nat) (lk : Label → Option Nat) (ae : Label → Bool) :
    ∀ (ds : Program) (off idx : Nat) (acc res : List Nat),
      matchX64Program.go bytes vaddr lk ae off idx acc ds = .ok res →
      ∃ tail, res = acc.reverse ++ tail ∧
        (∀ (j : Nat) (ld : Label), (ds.drop j).take 2 = tlsPair ld →
          Starts6666 bytes (off + codeOffset ds tail j) →
          (instrSizeList ds tail)[j]? = some 7 ∧ (instrSizeList ds tail)[j + 1]? = some 5) ∧
        (∀ ds' : Program, ds = .instr callI :: ds' → 7 ≤ off → x64RelaxedTlsAt bytes (off - 7) = true →
          (instrSizeList ds tail)[0]? = some 5) ∧
        off + codeOffset ds tail ds.length = bytes.size
  | [], off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · rename_i he
      simp only [pure, Except.pure, Except.ok.injEq] at h
      refine ⟨[], by simp [h], fun j ld hj => (by simp [tlsPair_eq] at hj), fun ds' he => (by cases he), ?_⟩
      rw [List.length_nil, codeOffset_zero]
      simpa using he
    · cases h
  | d :: ds, off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · next heq => cases heq
    · next l ds' heq =>
      cases heq
      obtain ⟨tail, hres, hq, -, hend⟩ := matchGo_pair bytes vaddr lk ae ds off (idx + 1) acc res h
      refine ⟨tail, hres, fun j ld hj hr => ?_, fun ds' he => (by cases he), ?_⟩
      · cases j with
        | zero => simp [tlsPair_eq] at hj
        | succ j =>
          rw [codeOffset_label] at hr
          rw [instrSizeList_unsized _ rfl]
          simpa only [List.getElem?_cons_succ] using hq j ld (by simpa using hj) hr
      · rw [List.length_cons, codeOffset_label]
        exact hend
    · next a ds' heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hc =>
          generalize hp : (a - (vaddr + off) % a) % a = p at h hc
          have hpos : 0 < p := by
            rcases Nat.eq_zero_or_pos p with h0 | h0
            · subst h0; simp at hc
            · exact h0
          obtain ⟨tail, hres, hq, -, hend⟩ := matchGo_pair bytes vaddr lk ae ds _ (idx + 1) _ res h
          refine ⟨p :: tail, by simp [hres], fun j ld hj hr => ?_, fun ds' he => (by cases he), ?_⟩
          · cases j with
            | zero => simp [tlsPair_eq] at hj
            | succ j =>
              rw [codeOffset_sized _ rfl (fun _ => rfl) _ hpos, ← Nat.add_assoc] at hr
              rw [instrSizeList_sized _ rfl]
              simpa only [List.getElem?_cons_succ] using hq j ld (by simpa using hj) hr
          · rw [List.length_cons, codeOffset_sized _ rfl (fun _ => rfl) _ hpos, ← Nat.add_assoc]
            exact hend
    · next e ds' heq =>
      cases heq
      split at h
      · next len hlen =>
        have hpos := size_pos hlen
        obtain ⟨tail, hres, hq, hc, hend⟩ := matchGo_pair bytes vaddr lk ae ds (off + len) (idx + 1) (len :: acc) res h
        refine ⟨len :: tail, by simp [hres], fun j ld hj hr => ?_, fun ds' he h7 hr => ?_, ?_⟩
        · rw [instrSizeList_sized _ rfl]
          cases j with
          | zero =>
            obtain ⟨rfl, ds2, rfl⟩ : e = leaI ld ∧ ∃ ds2, ds = .instr callI :: ds2 := by
              rw [tlsPair_eq, List.drop_zero] at hj
              cases ds with
              | nil => simp at hj
              | cons d2 ds2 =>
                simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hj
                exact ⟨Kraken.Directive.instr.inj hj.1, ds2, by rw [hj.2]⟩
            obtain ⟨rfl, hrel⟩ := leaI_size hlen
            refine ⟨rfl, ?_⟩
            rw [List.getElem?_cons_succ]
            exact hc ds2 rfl (by omega) (by rwa [Nat.add_sub_cancel])
          | succ j =>
            rw [codeOffset_sized _ rfl (fun _ => rfl) _ hpos, ← Nat.add_assoc] at hr
            simpa only [List.getElem?_cons_succ] using hq j ld (by simpa using hj) hr
        · cases he
          rw [callI_size _ h7 hr] at hlen
          cases hlen
          rw [instrSizeList_sized _ rfl]
          rfl
        · rw [List.length_cons, codeOffset_sized _ rfl (fun _ => rfl) _ hpos, ← Nat.add_assoc]
          exact hend
      · next hnone =>
        obtain ⟨⟨dec, len⟩, hdec, h⟩ := bind_ok h
        simp only at h
        split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hl0 =>
          have hpos : 0 < len := by
            rcases Nat.eq_zero_or_pos len with h0 | h0
            · subst h0; simp at hl0
            · exact h0
          split at h
          · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
          · obtain ⟨tail, hres, hq, -, hend⟩ :=
              matchGo_pair bytes vaddr lk ae ds (off + len) (idx + 1) (len :: acc) res h
            refine ⟨len :: tail, by simp [hres], fun j ld hj hr => ?_, fun ds' he h7 hr => ?_, ?_⟩
            · cases j with
              | zero =>
                rw [codeOffset_zero, Nat.add_zero] at hr
                exact absurd hdec (decode_ne_ok hr _)
              | succ j =>
                rw [codeOffset_sized _ rfl (fun _ => rfl) _ hpos, ← Nat.add_assoc] at hr
                rw [instrSizeList_sized _ rfl]
                simpa only [List.getElem?_cons_succ] using hq j ld (by simpa using hj) hr
            · cases he
              rw [callI_size _ h7 hr] at hnone
              cases hnone
            · rw [List.length_cons, codeOffset_sized _ rfl (fun _ => rfl) _ hpos, ← Nat.add_assoc]
              exact hend
    · cases h

theorem codeOffset_step (F : Program) (szs : List Nat) {j n : Nat} (hj : j < F.length)
    (hn : (instrSizeList F szs)[j]? = some n) :
    codeOffset F szs (j + 1) = codeOffset F szs j + directiveBytes F[j] n := by
  unfold codeOffset
  rw [List.take_add_one, List.sum_append, List.getElem?_zipWith, List.getElem?_eq_getElem hj, hn]
  simp

theorem codeOffset_mono (F : Program) (szs : List Nat) {i j : Nat} (h : i ≤ j) :
    codeOffset F szs i ≤ codeOffset F szs j := by
  unfold codeOffset
  generalize List.zipWith directiveBytes F (instrSizeList F szs) = l
  have e : (l.take j).sum = ((l.take j).take i).sum + ((l.take j).drop i).sum := by
    rw [← List.sum_append, List.take_append_drop]
  rw [List.take_take, Nat.min_eq_left h] at e
  omega

/-- The directives of a pair in a program. -/
theorem pair_get {F : Program} {j : Nat} {ld : Label} (hj : (F.drop j).take 2 = tlsPair ld) :
    ∃ (_ : j < F.length) (_ : j + 1 < F.length), F[j] = .instr (leaI ld) ∧ F[j + 1] = .instr callI := by
  have hl := congrArg List.length hj
  rw [tlsPair_eq] at hl hj
  simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil] at hl
  have h1 : j < F.length := by omega
  have h2 : j + 1 < F.length := by omega
  rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2] at hj
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hj
  exact ⟨h1, h2, hj.1, hj.2⟩

/-- **The matcher's sizes at a pair**, over the whole function. -/
theorem matchX64Program_pair {slice : ByteArray} {a : Nat} {F : Program} {lk : Label → Option Nat} {ae : Label → Bool}
    {szs : List Nat} (hm : matchX64Program slice a F lk ae = .ok szs) {j : Nat} {ld : Label}
    (hj : (F.drop j).take 2 = tlsPair ld) (hr : Starts6666 slice (codeOffset F szs j)) :
    codeOffset F szs (j + 2) = codeOffset F szs j + 12 := by
  obtain ⟨tail, hres, hq, -, -⟩ := matchGo_pair slice a lk ae F 0 0 [] szs hm
  simp only [List.reverse_nil, List.nil_append] at hres
  subst hres
  obtain ⟨h7, h5⟩ := hq j ld hj (by rwa [Nat.zero_add])
  obtain ⟨h1, h2, e1, e2⟩ := pair_get hj
  rw [codeOffset_step F szs h2 h5, codeOffset_step F szs h1 h7, e1, e2]
  rfl

/-- **A pair starts at least two bytes before the function's end.** -/
theorem matchX64Program_pair_le {slice : ByteArray} {a : Nat} {F : Program} {lk : Label → Option Nat}
    {ae : Label → Bool} {szs : List Nat} (hm : matchX64Program slice a F lk ae = .ok szs) {j : Nat} {ld : Label}
    (hj : (F.drop j).take 2 = tlsPair ld) : codeOffset F szs j + 2 ≤ slice.size := by
  obtain ⟨tail, hres, -, -, hend⟩ := matchGo_pair slice a lk ae F 0 0 [] szs hm
  simp only [List.reverse_nil, List.nil_append] at hres
  subst hres
  obtain ⟨h1, h2, e1, e2⟩ := pair_get hj
  have hlen : (instrSizeList F szs).length = F.length := instrSizeList_length F szs
  have s1 := codeOffset_step F szs h1 (List.getElem?_eq_getElem (by omega : j < (instrSizeList F szs).length))
  have s2 := codeOffset_step F szs h2 (List.getElem?_eq_getElem (by omega : j + 1 < (instrSizeList F szs).length))
  rw [e1] at s1
  rw [e2] at s2
  have hm := codeOffset_mono F szs (show j + 1 + 1 ≤ F.length from h2)
  simp only [directiveBytes] at s1 s2
  omega

end Wave0.LoadBind
