module

public import Elf.X64.Linear
public import Bridge.Elf.X64.Ud2

/-!
# The size of a `ud2` in an accepted layout (DecoderUd2 part 2)

- `matchGo_ud2`, `matchX64Program_ud2`: the sizes that `matchX64Program` returns give each `ud2`
  directive of the program the size 2 under `instrSizeList` (from `decodeX64Instr_ud2` and
  `x64InstrMatches_ud2`).
- `verifyX64Elf_ud2Size`: if `verifyX64Elf` accepts an ELF, the `Host` that `mkX64Host` builds
  places each code function at some `k` with the addresses of `X64ElfLayout.structuralOk_addrOf`,
  and each `ud2` directive `j` of the function ends 2 bytes after it starts:
  `Host.addrOf (k + j + 1) = Host.addrOf (k + j) + 2`. The proof reads the code check
  `x64CodeSecsCheck` of `verifyX64ElfBytes`: each function's bytes matched its program with exactly
  the layout's sizes.
- `verifyX64Elf_ud2SizeExt`: the same on the `Host` that `mkX64HostExt` builds.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64 NativeRustc.Binary.X64 NativeRustc.Binary.Elf64

@[expose] public section

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem instrSizeList_unsized {I C : Type} (d : Directive I C) (hd : sizedByLayout d = false)
    (ds : Program I C) (t : List Nat) : instrSizeList (d :: ds) t = 1 :: instrSizeList ds t := by
  cases t <;> simp [instrSizeList, hd]

theorem instrSizeList_sized {I C : Type} (d : Directive I C) (hd : sizedByLayout d = true)
    (ds : Program I C) (s : Nat) (t : List Nat) :
    instrSizeList (d :: ds) (s :: t) = max 1 s :: instrSizeList ds t := by
  simp [instrSizeList, hd]

/-- The sizes that `matchX64Program` returns give each `ud2` of the program the size 2. -/
theorem matchGo_ud2 (bytes : ByteArray) (vaddr : Nat) (lk : _root_.Label → Option Nat)
    (ae : _root_.Label → Bool) :
    ∀ (ds : _root_.Program) (off idx : Nat) (acc res : List Nat),
      matchX64Program.go bytes vaddr lk ae off idx acc ds = .ok res →
      ∃ tail, res = acc.reverse ++ tail ∧
        ∀ j : Nat, ds[j]? = some (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive) →
          (instrSizeList ds tail)[j]? = some 2
  | [], off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], by simp [h], fun j hj => by simp at hj⟩
    · cases h
  | d :: ds, off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · next heq => cases heq
    · next l ds' heq =>
      cases heq
      obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae ds off (idx + 1) acc res h
      refine ⟨tail, hres, fun j hj => ?_⟩
      cases j with
      | zero => simp at hj
      | succ j => rw [instrSizeList_unsized _ rfl]; simpa using hq j (by simpa using hj)
    · next a ds' heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae ds _ (idx + 1) _ res h
          refine ⟨(a - (vaddr + off) % a) % a :: tail, by simp [hres], fun j hj => ?_⟩
          rw [instrSizeList_sized _ rfl]
          cases j with
          | zero => simp at hj
          | succ j => simpa using hq j (by simpa using hj)
    · next e ds' heq =>
      cases heq
      split at h
      · next len hlen =>
        obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae ds (off + len) (idx + 1) (len :: acc) res h
        refine ⟨len :: tail, by simp [hres], fun j hj => ?_⟩
        rw [instrSizeList_sized _ rfl]
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Directive.instr.injEq] at hj
          subst hj
          simp [x64RelaxedTlsSize?, x64TlsLeaPair, x64IsTlsLdLea, x64IsTlsGetAddrCall] at hlen
        | succ j => simpa using hq j (by simpa using hj)
      obtain ⟨⟨dec, len⟩, hdec, h⟩ := bind_ok h
      simp only at h
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hm =>
          obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae ds (off + len) (idx + 1) (len :: acc) res h
          refine ⟨len :: tail, by simp [hres], fun j hj => ?_⟩
          rw [instrSizeList_sized _ rfl]
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Directive.instr.injEq] at hj
            subst hj
            have hm' : x64InstrMatches (.regular .W64 .W64 .ud2) dec (vaddr + off) (vaddr + off + len) lk ae = true := by
              simpa using hm
            have hd := x64InstrMatches_ud2 hm'
            subst hd
            obtain ⟨-, -, rfl⟩ := decodeX64Instr_ud2 hdec
            rfl
          | succ j => simpa using hq j (by simpa using hj)
    · cases h

/-- The sizes that `matchX64Program` returns give each `ud2` of the program the size 2. -/
theorem matchX64Program_ud2 {bytes : ByteArray} {vaddr : Nat} {prog : _root_.Program}
    {lk : _root_.Label → Option Nat} {ae : _root_.Label → Bool} {szs : List Nat}
    (h : matchX64Program bytes vaddr prog lk ae = .ok szs) {j : Nat}
    (hj : prog[j]? = some (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive)) :
    (instrSizeList prog szs)[j]? = some 2 := by
  obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae prog 0 0 [] szs h
  simp only [List.reverse_nil, List.nil_append] at hres
  subst hres
  exact hq j hj

/-- A checked code function's bytes match its program with exactly its sizes in the layout. -/
theorem x64CodeSecCheck_match {spec : X64ElfSpec} {elf : File} {lk : _root_.Label → Option Nat}
    {name : String} {prog : _root_.Program} {vaddr : Nat} {szs : List Nat}
    (h : x64CodeSecCheck spec elf lk name prog vaddr szs = .ok ()) :
    ∃ slice, matchX64Program slice vaddr prog lk spec.allowExt = .ok szs := by
  unfold x64CodeSecCheck at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · next slice _ =>
    obtain ⟨dec, hm, h⟩ := bind_ok h
    refine ⟨slice, ?_⟩
    rw [hm]
    split at h
    · cases h
    · next hne =>
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
      rw [hne]
  · cases h

/-- Each code function of an accepted ELF passes `x64CodeSecCheck`. -/
theorem x64CodeSecsCheck_ok {spec : X64ElfSpec} {elf : File} {lay : X64ElfLayout}
    {lk : _root_.Label → Option Nat} (h : x64CodeSecsCheck spec elf lay lk = .ok ()) :
    ∀ x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes,
      x64CodeSecCheck spec elf lk x.1.1.1 x.1.1.2 x.1.2 x.2 = .ok () := by
  unfold x64CodeSecsCheck at h
  obtain ⟨u, h, -⟩ := bind_ok h
  generalize (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes = xs at h ⊢
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨⟨⟨name, prog⟩, vaddr⟩, szs⟩ := x
    simp only [List.forIn_cons] at h
    obtain ⟨r, hx, h⟩ := bind_ok h
    obtain ⟨_, hr, hy⟩ := bind_ok hx
    simp only [pure, Except.pure, Except.ok.injEq] at hy
    subst hy
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hr
    · exact ih u h y hy

/-- An accepted ELF passes the code check under some ELF and label table. -/
theorem verifyX64ElfBytes_codeSecs {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (h : verifyX64ElfBytes spec elfBytes lay = .ok ()) :
    ∃ elf lk, x64CodeSecsCheck spec elf lay lk = .ok () := by
  unfold verifyX64ElfBytes at h
  obtain ⟨elf, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hc, -⟩ := bind_ok h
  exact ⟨elf, _, hc⟩

private theorem codeOffset_succ (F : _root_.Program) (szs : List Nat) {j n : Nat} (hj : j < F.length)
    (hn : (instrSizeList F szs)[j]? = some n) :
    codeOffset F szs (j + 1) = codeOffset F szs j + directiveBytes F[j] n := by
  unfold codeOffset
  rw [List.take_add_one, List.sum_append, List.getElem?_zipWith, List.getElem?_eq_getElem hj, hn]
  simp

private theorem ofNat_add_two (a : Nat) : Int64.ofNat (a + 2) = Int64.ofNat a + 2 := by
  apply Int64.toBitVec_inj.mp
  change BitVec.ofNat 64 (a + 2) = BitVec.ofNat 64 a + BitVec.ofNat 64 2
  rw [← BitVec.ofNat_add]

/-- An accepted ELF's code function `i` matches its program with exactly its sizes in the layout. -/
theorem verifyX64Elf_match {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) {i : Nat} (hi : i < spec.codeFns.length) :
    ∃ slice lk, matchX64Program slice (lay.codeAddrs.getD i 0) spec.codeFns[i].2 lk spec.allowExt =
      .ok (lay.instrSizes.getD i []) := by
  have hst' := verifyX64Elf_structuralOk hok
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨⟨⟨⟨⟨hlenC, hlenS⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hst'
  have hiZ : i < ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).length := by
    simp [hlenC, hlenS, hi]
  obtain ⟨elf, lk, hcs⟩ := verifyX64ElfBytes_codeSecs (verifyX64Elf_bytes hok)
  obtain ⟨slice, hm⟩ := x64CodeSecCheck_match (x64CodeSecsCheck_ok hcs _ (List.getElem_mem hiZ))
  simp only [List.getElem_zip] at hm
  have hgetC : lay.codeAddrs.getD i 0 = lay.codeAddrs[i] := by
    simp [List.getD, show i < lay.codeAddrs.length by omega]
  have hgetS : lay.instrSizes.getD i [] = lay.instrSizes[i] := by
    simp [List.getD, show i < lay.instrSizes.length by omega]
  exact ⟨slice, lk, by rw [hgetC, hgetS]; exact hm⟩

/-- On any `Host` that places a program `F` at `k` with the addresses of `codeOffset` under sizes `szs`
that `matchX64Program` returned, each `ud2` directive `j` of `F` ends 2 bytes after it starts. -/
theorem addrOf_ud2 [Host] {F : _root_.Program} {k a : Nat} {szs : List Nat}
    (haddr : ∀ j ≤ F.length, Host.addrOf (k + j) = Int64.ofNat (a + codeOffset F szs j))
    {slice : ByteArray} {lk : _root_.Label → Option Nat} {ae : _root_.Label → Bool}
    (hm : matchX64Program slice a F lk ae = .ok szs) {j : Nat}
    (hj : F[j]? = some (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive)) :
    Host.addrOf (k + j + 1) = Host.addrOf (k + j) + 2 := by
  have hjF : j < F.length := by
    rcases Nat.lt_or_ge j F.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj
      cases hj
  have h2 := matchX64Program_ud2 hm hj
  have hd : F[j] = Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) := by
    rw [List.getElem?_eq_getElem hjF, Option.some.injEq] at hj
    exact hj
  rw [Nat.add_assoc, haddr (j + 1) hjF, haddr j (Nat.le_of_lt hjF), codeOffset_succ _ _ hjF h2, hd,
    show directiveBytes (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive) 2 = 2
      from rfl, ← Nat.add_assoc]
  exact ofNat_add_two _

/-- **A `ud2` of an accepted ELF takes 2 bytes at its verified placement.** If `verifyX64Elf`
accepts the ELF, the `Host` that `mkX64Host` builds places code function `i` at some `k`
(`Placed`), with its directive `j` at the address of `X64ElfLayout.structuralOk_addrOf`, and each
`ud2` directive `j` of the function ends 2 bytes after it starts. -/
theorem verifyX64Elf_ud2Size {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) {i : Nat} (hi : i < spec.codeFns.length) :
    letI : Host := mkX64Host spec lay (verifyX64Elf_structuralOk hok)
    ∃ k, Placed spec.codeFns[i].2 k ∧
      (∀ j ≤ spec.codeFns[i].2.length, Host.addrOf (k + j) =
        Int64.ofNat (lay.codeAddrs.getD i 0 + codeOffset spec.codeFns[i].2 (lay.instrSizes.getD i []) j)) ∧
      ∀ j, spec.codeFns[i].2[j]? =
          some (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive) →
        Host.addrOf (k + j + 1) = Host.addrOf (k + j) + 2 := by
  letI : Host := mkX64Host spec lay (verifyX64Elf_structuralOk hok)
  obtain ⟨k, hP, haddr⟩ := X64ElfLayout.structuralOk_addrOf spec lay (verifyX64Elf_structuralOk hok) hi
  obtain ⟨slice, lk, hm⟩ := verifyX64Elf_match hok hi
  exact ⟨k, hP, haddr, fun _ hj => addrOf_ud2 haddr hm hj⟩

/-- **`verifyX64Elf_ud2Size` on the extension host.** The same, for the `Host` that `mkX64HostExt`
builds from the accepted layout and further sections `X` (`structuralOkExt`). -/
theorem verifyX64Elf_ud2SizeExt {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) (X : List (FlatSec Instr ConstExpr))
    (hX : lay.structuralOkExt spec X = true)
    {i : Nat} (hi : i < spec.codeFns.length) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ k, Placed spec.codeFns[i].2 k ∧
      (∀ j ≤ spec.codeFns[i].2.length, Host.addrOf (k + j) =
        Int64.ofNat (lay.codeAddrs.getD i 0 + codeOffset spec.codeFns[i].2 (lay.instrSizes.getD i []) j)) ∧
      ∀ j, spec.codeFns[i].2[j]? =
          some (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive) →
        Host.addrOf (k + j + 1) = Host.addrOf (k + j) + 2 := by
  letI : Host := mkX64HostExt spec lay X hX
  obtain ⟨k, hP, haddr⟩ := X64ElfLayout.structuralOkExt_addrOf spec lay X hX hi
  obtain ⟨slice, lk, hm⟩ := verifyX64Elf_match hok hi
  exact ⟨k, hP, haddr, fun _ hj => addrOf_ud2 haddr hm hj⟩

end

end NativeRustcX64.BinaryBridge
