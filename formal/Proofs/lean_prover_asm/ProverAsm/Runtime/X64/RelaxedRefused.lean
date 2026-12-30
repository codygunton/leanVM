import Elf.X64.HostExt
import Bridge.ProverAsm.StatementX64.Functions

/-!
# The checker of this tree refuses each relaxed thread-local pair (evidence for P.02, not for a landing)

`relaxed_refused`: if `verifyX64Elf` accepts a file, then no two successive instructions of a checked function start, in
the file, with the bytes `66 66`. The linker of an executable writes these at each `leaq S@TLSLD(%rip), %rdi; callq
__tls_get_addr@PLT`. `clauses_apart`: so acceptance and P.02's clause on the relaxed form at each pair exclude each
other, for every file, layout, further section and specification that has one such pair.
-/

namespace Wave1.LinkP02

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open NativeRustc.Binary.X64 NativeRustc.Binary.Elf64

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The first two bytes of the relaxed form. -/
def Starts6666 (bs : ByteArray) (off : Nat) : Prop :=
  readU8 bs off = some 0x66 ∧ readU8 bs (off + 1) = some 0x66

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

/-- The decoder reads a byte. -/
theorem decode_lt {bs : ByteArray} {off pc : Nat} {r : Instr × Nat} (h : decodeX64Instr bs off pc = .ok r) :
    off < bs.size := by
  refine Classical.byContradiction fun hlt => ?_
  have h0 : readU8 bs off = none := by unfold readU8; rw [dite_eq_right hlt]
  unfold decodeX64Instr at h
  obtain ⟨a, hc, -⟩ := bind_ok h
  delta decodeX64InstrCore at hc
  rw [h0] at hc
  cases hc

/-! ## The matcher decodes each instruction at its offset -/

theorem codeOffset_cons_unsized (d : _root_.Directive) (hd : sizedByLayout d = false) (hb : directiveBytes d 1 = 0)
    (ds : _root_.Program) (t : List Nat) (j : Nat) : codeOffset (d :: ds) t (j + 1) = codeOffset ds t j := by
  cases t <;> simp [codeOffset, instrSizeList, hd, hb]

theorem codeOffset_cons_sized (d : _root_.Directive) (hd : sizedByLayout d = true) (s : Nat) (hs : 0 < s)
    (hb : directiveBytes d s = s) (ds : _root_.Program) (t : List Nat) (j : Nat) :
    codeOffset (d :: ds) (s :: t) (j + 1) = s + codeOffset ds t j := by
  simp [codeOffset, instrSizeList, hd, show max 1 s = s by omega, hb]

theorem codeOffset_zero (F : _root_.Program) (t : List Nat) : codeOffset F t 0 = 0 := by simp [codeOffset]

theorem matchGo_decodes (bytes : ByteArray) (vaddr : Nat) (lk : _root_.Label → Option Nat) (ae : _root_.Label → Bool) :
    ∀ (ds : _root_.Program) (off idx : Nat) (acc res : List Nat),
      matchX64Program.go bytes vaddr lk ae off idx acc ds = .ok res →
      ∃ tail, res = acc.reverse ++ tail ∧ ∀ (j : Nat) (e : Instr),
        ds[j]? = some (Kraken.Directive.instr e : _root_.Directive) →
        ∃ r, decodeX64Instr bytes (off + codeOffset ds tail j) (vaddr + (off + codeOffset ds tail j)) = .ok r ∧
          off + codeOffset ds tail (j + 1) = off + codeOffset ds tail j + r.2 ∧ 0 < r.2
  | [], off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], by simp [h], fun j e hj => by simp at hj⟩
    · cases h
  | d :: ds, off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · next heq => cases heq
    · next l ds' heq =>
      cases heq
      obtain ⟨tail, hres, hq⟩ := matchGo_decodes bytes vaddr lk ae ds off (idx + 1) acc res h
      refine ⟨tail, hres, fun j e hj => ?_⟩
      cases j with
      | zero => simp at hj
      | succ j =>
        rw [codeOffset_cons_unsized _ rfl rfl, codeOffset_cons_unsized _ rfl rfl]
        exact hq j e (by simpa using hj)
    · next a ds' heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hpad =>
          obtain ⟨tail, hres, hq⟩ := matchGo_decodes bytes vaddr lk ae ds _ (idx + 1) _ res h
          have hpos : 0 < (a - (vaddr + off) % a) % a := by
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hpad
            omega
          refine ⟨(a - (vaddr + off) % a) % a :: tail, by simp [hres], fun j e hj => ?_⟩
          cases j with
          | zero => simp at hj
          | succ j =>
            have hb : directiveBytes (Kraken.Directive.align a (some 0x90) : _root_.Directive)
                ((a - (vaddr + off) % a) % a) = (a - (vaddr + off) % a) % a := by
              simp only [directiveBytes]; omega
            rw [codeOffset_cons_sized _ rfl _ hpos hb, codeOffset_cons_sized _ rfl _ hpos hb]
            simpa only [Nat.add_assoc] using hq j e (by simpa using hj)
    · next x ds' heq =>
      cases heq
      obtain ⟨⟨dec, len⟩, hdec, h⟩ := bind_ok h
      simp only at h
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · next hlen =>
        have hpos : 0 < len := by
          simp only [beq_iff_eq] at hlen
          omega
        split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · obtain ⟨tail, hres, hq⟩ := matchGo_decodes bytes vaddr lk ae ds (off + len) (idx + 1) (len :: acc) res h
          have hb : directiveBytes (Kraken.Directive.instr x : _root_.Directive) len = len := by
            simp only [directiveBytes]; omega
          refine ⟨len :: tail, by simp [hres], fun j e hj => ?_⟩
          cases j with
          | zero =>
            rw [codeOffset_cons_sized _ rfl _ hpos hb, codeOffset_zero, codeOffset_zero]
            exact ⟨(dec, len), hdec, rfl, hpos⟩
          | succ j =>
            rw [codeOffset_cons_sized _ rfl _ hpos hb, codeOffset_cons_sized _ rfl _ hpos hb]
            simpa only [Nat.add_assoc] using hq j e (by simpa using hj)
    · cases h

/-! ## The slices of an accepted file -/

theorem alignDown_le (x : Nat) : pageAlignDown x PAGE_SIZE ≤ x := by unfold pageAlignDown PAGE_SIZE; omega
theorem le_alignUp (x : Nat) : x ≤ pageAlignUp x PAGE_SIZE := by unfold pageAlignUp PAGE_SIZE; omega

theorem loadSegment_bounds {f : File} (hd : f.loadSegmentsDisjoint = true) {p : Phdr} (hp : p ∈ f.loadSegments) :
    p.pFilesz ≤ p.pMemsz ∧ p.pVaddr + p.pMemsz < 2 ^ 64 := by
  unfold File.loadSegmentsDisjoint at hd
  simp only [Bool.and_eq_true] at hd
  have h := List.all_eq_true.mp hd.1 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have := le_alignUp (p.pVaddr + p.pMemsz)
  omega

/-- **An address is in one `PT_LOAD` segment only.** -/
theorem loadSegments_unique {f : File} (hd : f.loadSegmentsDisjoint = true) {p q : Phdr} (hp : p ∈ f.loadSegments)
    (hq : q ∈ f.loadSegments) {x : Nat} (h1 : p.pVaddr ≤ x) (h2 : x < p.pVaddr + p.pMemsz) (h3 : q.pVaddr ≤ x)
    (h4 : x < q.pVaddr + q.pMemsz) : p = q := by
  unfold File.loadSegmentsDisjoint at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  by_cases hij : i = j
  · subst hij; rfl
  have h := List.all_eq_true.mp (List.all_eq_true.mp hd.2 i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [beq_iff_eq, hij, ite_false, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    decide_eq_true_eq] at h
  have a1 := alignDown_le (f.loadSegments[i]).pVaddr
  have a2 := alignDown_le (f.loadSegments[j]).pVaddr
  have b1 := le_alignUp ((f.loadSegments[i]).pVaddr + (f.loadSegments[i]).pMemsz)
  have b2 := le_alignUp ((f.loadSegments[j]).pVaddr + (f.loadSegments[j]).pMemsz)
  omega

theorem readU8_some {bs : ByteArray} {i : Nat} (h : i < bs.size) : readU8 bs i = some bs[i] := by
  unfold readU8
  rw [dite_eq_left h]
  rfl

theorem sliceBytes_read {bs s : ByteArray} {a n : Nat} (h : sliceBytes bs a n = some s) :
    s.size = n ∧ ∀ i < n, readU8 s i = readU8 bs (a + i) := by
  unfold sliceBytes at h
  split at h
  · rename_i hle
    cases h
    have hsz : (bs.extract a (a + n)).size = n := by
      rw [ByteArray.size_extract]
      omega
    refine ⟨hsz, fun i hi => ?_⟩
    rw [readU8_some (by omega), readU8_some (by omega), ByteArray.getElem_extract]
  · cases h

theorem slice_segment {f : File} {V N : Nat} {s : ByteArray} (h : f.vaddrToSlice V N = some s) :
    s.size = N ∧ ∃ p ∈ f.loadSegments, p.pVaddr ≤ V ∧ V + N ≤ p.pVaddr + p.pFilesz ∧
      ∀ i < N, readU8 s i = readU8 f.bytes (p.pOffset + (V + i - p.pVaddr)) := by
  unfold File.vaddrToSlice at h
  split at h
  · cases h
  · rename_i p hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hsz, hr⟩ := sliceBytes_read h
    refine ⟨hsz, p, hm, hp.1.1, hp.1.2, fun i hi => ?_⟩
    rw [hr i hi]
    congr 1
    omega

/-- **Two slices agree on an address that both hold.** -/
theorem slice_agree {f : File} (hd : f.loadSegmentsDisjoint = true) {V N W M : Nat} {s t : ByteArray}
    (hs : f.vaddrToSlice V N = some s) (ht : f.vaddrToSlice W M = some t) {x : Nat} (h1 : V ≤ x) (h2 : x < V + N)
    (h3 : W ≤ x) (h4 : x < W + M) : readU8 s (x - V) = readU8 t (x - W) := by
  obtain ⟨-, p, hp, p1, p2, pr⟩ := slice_segment hs
  obtain ⟨-, q, hq, q1, q2, qr⟩ := slice_segment ht
  have bp := loadSegment_bounds hd hp
  have bq := loadSegment_bounds hd hq
  have e : p = q := loadSegments_unique hd hp hq (x := x) (by omega) (by omega) (by omega) (by omega)
  subst e
  rw [pr _ (by omega), qr _ (by omega)]
  congr 2
  omega

/-! ## Acceptance -/

theorem of_check {ε α β : Type} {c : Prop} [Decidable c] {e : ε} {f : α → Except ε β} {x : Except ε β} {b : β}
    (h : (if c then throw e >>= f else x) = .ok b) : ¬ c ∧ x = .ok b := by
  split at h
  · cases h
  · next hc => exact ⟨hc, h⟩

theorem forIn_all {ε α : Type} {f : α → PUnit → Except ε (ForInStep PUnit.{1})} {P : α → Prop}
    (hf : ∀ x u r, f x u = .ok r → P x ∧ ∃ v, r = .yield v) :
    ∀ (xs : List α) (u v : PUnit.{1}), forIn xs u f = .ok v → ∀ x ∈ xs, P x
  | [], _, _, _ => by simp
  | x :: xs, u, v, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, hx, h⟩ := bind_ok h
    obtain ⟨hp, w, rfl⟩ := hf x u r hx
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hp
    · exact forIn_all hf xs w v h y hy

/-- **What acceptance says of each function's bytes**: the file parses, its segments are apart, and the function's slice
matches its program. -/
theorem verify_code {spec : X64ElfSpec} {bs : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec bs lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧ elf.loadSegmentsDisjoint = true ∧
      ∀ i (hi : i < spec.codeFns.length), ∃ n slice lk,
        elf.vaddrToSlice (lay.codeAddrs.getD i 0) n = some slice ∧
        matchX64Program slice (lay.codeAddrs.getD i 0) spec.codeFns[i].2 lk spec.allowExt =
          .ok (lay.instrSizes.getD i []) := by
  have h := verifyX64Elf_bytes hok
  unfold verifyX64ElfBytes at h
  obtain ⟨elf, hp, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := of_check h
  obtain ⟨hd, h⟩ := of_check h
  obtain ⟨-, h⟩ := of_check h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hc, -⟩ := bind_ok h
  refine ⟨elf, hp, by simpa using hd, fun i hi => ?_⟩
  have key := forIn_all (P := fun x => ∃ n slice lk, elf.vaddrToSlice x.1.2 n = some slice ∧
    matchX64Program slice x.1.2 x.1.1.2 lk spec.allowExt = .ok x.2) (fun x u r hx => ?_) _ _ _ hc
  · have hst' := verifyX64Elf_structuralOk hok
    simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
    obtain ⟨⟨⟨⟨⟨hlenC, hlenS⟩, _⟩, _⟩, _⟩, _⟩ := hst'
    have hiZ : i < ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).length := by simp [hlenC, hlenS, hi]
    have h := key _ (List.getElem_mem hiZ)
    simp only [List.getElem_zip] at h
    rw [show lay.codeAddrs.getD i 0 = lay.codeAddrs[i] by simp [List.getD, show i < lay.codeAddrs.length by omega],
      show lay.instrSizes.getD i [] = lay.instrSizes[i] by
        simp [List.getD, show i < lay.instrSizes.length by omega]]
    exact h
  · obtain ⟨⟨⟨name, prog⟩, vaddr⟩, szs⟩ := x
    have hx := (of_check (of_check (of_check hx).2).2).2
    split at hx
    · next slice hsl =>
      obtain ⟨dec, hm, hx⟩ := bind_ok hx
      split at hx
      · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht
      · next hne =>
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        simp only [pure, Except.pure, Except.ok.injEq] at hx
        exact ⟨⟨_, slice, _, hsl, by rw [hm, hne]⟩, _, hx.symm⟩
    · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht

/-- **An accepted file has no relaxed pair**: where a checked function has two successive instructions, the file's bytes
at the first do not start with `66 66`. The address is below `2 ^ 64`. -/
theorem relaxed_refused {spec : X64ElfSpec} {bs : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec bs lay = .ok ()) {i : Nat} (hi : i < spec.codeFns.length) {j : Nat} {e e' : Instr}
    (h1 : spec.codeFns[i].2[j]? = some (Kraken.Directive.instr e : _root_.Directive))
    (h2 : spec.codeFns[i].2[j + 1]? = some (Kraken.Directive.instr e' : _root_.Directive)) :
    let a := lay.codeAddrs.getD i 0 + codeOffset spec.codeFns[i].2 (lay.instrSizes.getD i []) j
    a < 2 ^ 64 ∧ ∃ elf, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      ∀ t, elf.vaddrToSlice a 12 = some t → ¬ Starts6666 t 0 := by
  obtain ⟨elf, hp, hd, hc⟩ := verify_code hok
  obtain ⟨n, slice, lk, hs, hm⟩ := hc i hi
  obtain ⟨tail, hres, hq⟩ := matchGo_decodes _ _ _ _ _ 0 0 [] _ hm
  simp only [List.reverse_nil, List.nil_append] at hres
  subst hres
  obtain ⟨r, hr, hn, hr0⟩ := hq j e h1
  obtain ⟨r', hr', -, -⟩ := hq (j + 1) e' h2
  simp only [Nat.zero_add] at hr hn hr'
  have l1 := decode_lt hr'
  obtain ⟨hsz, p, hpm, -, p2, -⟩ := slice_segment hs
  have hb := loadSegment_bounds hd hpm
  refine ⟨by omega, elf, hp, fun t ht ⟨t0, t1⟩ => decode_ne_ok ⟨?_, ?_⟩ r hr⟩
  · have h := slice_agree hd hs ht (Nat.le_add_right _ _) (by omega) (Nat.le_refl _) (by omega)
    rw [Nat.add_sub_cancel_left, Nat.sub_self] at h
    exact h.trans t0
  · have h := slice_agree hd hs ht (x := lay.codeAddrs.getD i 0 +
      codeOffset spec.codeFns[i].2 (lay.instrSizes.getD i []) j + 1) (by omega) (by omega) (by omega) (by omega)
    rw [show ∀ a b : Nat, a + b + 1 - a = b + 1 by omega, show ∀ a : Nat, a + 1 - a = 0 + 1 by omega] at h
    exact h.trans t1

/-- **Acceptance and P.02's clause on the relaxed form exclude each other**: on the host of the layout, with any further
sections, a checked function that has two successive instructions where the clause puts the relaxed bytes. -/
theorem clauses_apart {spec : X64ElfSpec} {bs : ByteArray} {lay : X64ElfLayout}
    {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt spec X = true)
    (hok : verifyX64Elf spec bs lay = .ok ()) {f : String × _root_.Program} (hf : f ∈ spec.codeFns) {j : Nat}
    {e e' : Instr} (h1 : f.2[j]? = some (Kraken.Directive.instr e : _root_.Directive))
    (h2 : f.2[j + 1]? = some (Kraken.Directive.instr e' : _root_.Directive)) {elf : File}
    (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) :
    letI : Host := mkX64HostExt spec lay X hX
    ¬ ∀ k, Placed f.2 k → ∃ t, elf.vaddrToSlice (Host.addrOf (k + j)).toBitVec.toNat 12 = some t ∧
      Starts6666 t 0 := by
  letI : Host := mkX64HostExt spec lay X hX
  intro h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨k, hk, ha⟩ := (X64ElfLayout.structuralOkExt_layout hX).1 i hi
  obtain ⟨t, ht, h66⟩ := h k hk
  obtain ⟨hlt, elf', hp', hr⟩ := relaxed_refused hok hi h1 h2
  obtain rfl : elf' = elf := Except.ok.inj (hp'.symm.trans hp)
  have hj : j ≤ spec.codeFns[i].2.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp h1).1
  rw [ha j hj, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  exact hr t ht h66

/-! ## P.02's clause, as the frozen text has it

The definitions below are those of the frozen `Wave0/Host.lean` and of its held base, for any specification: this tree
does not have them. -/

/-- The held `tlsPair`: `leaq ld(%rip), %rdi; callq __tls_get_addr@PLT`. -/
def tlsPair (ld : _root_.Label) : _root_.Program :=
  [.instr (.regular .W64 .W64 (.lea (.low .rdi .W64)
      { base := some .rip, idx := none, disp := .sub (.label ld) .after_current_instruction })),
    .instr (.regular .W64 .W64 (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction))))]

/-- The frozen `PinnedTlsPair`. -/
def PinnedTlsPair [Host] (spec : X64ElfSpec) (k : Nat) (ld : _root_.Label) : Prop :=
  ∃ f ∈ spec.codeFns, ∃ base j, Placed f.2 base ∧ k = base + j ∧ (f.2.drop j).take 2 = tlsPair ld

/-- The held `x64RelaxedTlsAt`: the twelve bytes that the linker of an executable writes. -/
def x64RelaxedTlsAt (bs : ByteArray) (off : Nat) : Bool :=
  (List.range 12).all fun i => readU8 bs (off + i) ==
    ([0x66, 0x66, 0x66, 0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0] : List UInt8)[i]?

theorem starts_of_relaxed {bs : ByteArray} {off : Nat} (h : x64RelaxedTlsAt bs off = true) : Starts6666 bs off := by
  have h0 := List.all_eq_true.mp h 0 (by decide)
  have h1 := List.all_eq_true.mp h 1 (by decide)
  simp only [beq_iff_eq, Nat.add_zero] at h0 h1
  exact ⟨h0.trans rfl, h1.trans rfl⟩

/-- The pair in `LocalKey::with` of `RandomState::new`: directives 2 and 3. -/
theorem random_pair : ∃ ld, (ProverX64V3Clmul.Isa.RandomRandomState.code.drop 2).take 2 = tlsPair ld := ⟨_, rfl⟩

theorem random_mem : (ProverX64V3Clmul.Isa.RandomRandomState.entryLabel, ProverX64V3Clmul.Isa.RandomRandomState.code) ∈
    ProverAsm.Statement.X64.proverFunctions :=
  List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 4) rfl, List.mem_of_getElem? (i := 32) rfl⟩

/-- **No file meets P.02 with the checker of this tree**: for each specification with the prover's functions, each file,
layout and further sections, acceptance (`verifyX64Elf`) refutes the clause that the relaxed bytes are at each pinned
pair. -/
theorem no_file {spec : X64ElfSpec} (hs : ProverAsm.Statement.X64.proverFunctions ⊆ spec.codeFns) {bs : ByteArray}
    {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt spec X = true)
    (hok : verifyX64Elf spec bs lay = .ok ()) {elf : File} (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) :
    letI : Host := mkX64HostExt spec lay X hX
    ¬ ∀ k ld, PinnedTlsPair spec k ld →
      ∃ t, elf.vaddrToSlice (Host.addrOf k).toBitVec.toNat 12 = some t ∧ x64RelaxedTlsAt t 0 = true := by
  letI : Host := mkX64HostExt spec lay X hX
  intro h
  obtain ⟨ld, hld⟩ := random_pair
  have at_ (n : Nat) (hn : n < 2) : ProverX64V3Clmul.Isa.RandomRandomState.code[2 + n]? = (tlsPair ld)[n]? := by
    rw [← hld, List.getElem?_take_of_lt hn, List.getElem?_drop]
  exact clauses_apart hX hok (hs random_mem) (at_ 0 (by omega)) (at_ 1 (by omega)) hp fun k hk =>
    let ⟨t, ht, hr⟩ := h _ ld ⟨_, hs random_mem, k, 2, hk, rfl, hld⟩
    ⟨t, ht, starts_of_relaxed hr⟩

#print axioms relaxed_refused
#print axioms clauses_apart
#print axioms no_file

end Wave1.LinkP02
