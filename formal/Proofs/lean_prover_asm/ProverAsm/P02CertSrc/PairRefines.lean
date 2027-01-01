module

public import ProverAsm.P02CertSrc.PairSites

import ProverAsm.Heavy

/-!
# `relaxed_refines` at each place of the file

For a section with `SecCode` in the host of a checked layout (`structuralOkExt`), `SecCode.pair_site` gives each `leaq S@TLSLD(%rip), %rdi` the host's pair, the sizes 7 and 5, the
address, and the linker's 12 bytes in the file; `SecCode.relaxed_refines` is main's `ProverAsm.Runtime.TlsPair.relaxed_refines` at that place.

The premises of the last theorem that no theorem of ours gives:

- `hmov`: the machine's step at the 12 bytes is `MovFs0 tp`. Kraken has no `%fs`, so this is a reading of the bytes `66 66 66 64 48 8B 04 25 00 00 00 00` (`mov %fs:0, %rax`),
  not a proof.
- `hself`: the first word of the thread's block holds the thread pointer `tp`: a fact of the loader and the C library, for each thread.
- `htls`, `hplt`, `hpre`: the contract of `__tls_get_addr` with its block at `tp` (`TlsGetAddrSpec`: the caller has the stack aligned, and the 8 bytes below RSP, where the return address
  was, may change), the PLT stub (`SecCode` has it for the stub; `PltJmp` is main's reading of it), and what the pair asks of the state (`PairPre`).
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.P02CertSrc

@[expose] public section

/-- Labels, instructions and alignments: what matcher accepts. -/
def flatD : Kraken.Directive Instr ConstExpr → Bool
  | .label _ | .instr _ | .align _ _ => true
  | _ => false

end

public section

variable {f : File} {adr : Label → Option Nat} {bs : ByteArray} {va : Nat}

private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem go_flat (lk : Label → Option Nat) (ae : Label → Bool) : ∀ (ds : Program) (off idx : Nat) (acc res : List Nat),
    matchX64Program.go bs va lk ae off idx acc ds = .ok res → ds.all flatD = true
  | [], _, _, _, _, _ => rfl
  | d :: ds, off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · next heq => cases heq
    · next l ds' heq =>
      cases heq
      have := go_flat lk ae ds off (idx + 1) acc res h
      simpa [flatD] using this
    · next a ds' heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · have := go_flat lk ae ds _ (idx + 1) _ res h
          simpa [flatD] using this
    · next e ds' heq =>
      cases heq
      obtain ⟨⟨dec, len⟩, hdec, h⟩ := bind_ok h
      simp only at h
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · have := go_flat lk ae ds (off + len) (idx + 1) (len :: acc) res h
          simpa [flatD] using this
    · cases h

/-- **The program of a stretch that main's matcher accepts has only labels, instructions and alignments.** -/
theorem CodeAt.flat {off : Nat} {ds : Program} {ns : List Nat} (h : CodeAt bs va adr off ds ns) : ds.all flatD = true := by
  induction h with
  | main _ h => exact go_flat adr (fun _ ↦ false) _ 0 0 [] _ h
  | pair _ _ _ _ ih1 ih2 =>
    rw [List.all_append, List.all_append, ih1, ih2]
    rfl

theorem SecCode.flat {s : FlatSec Instr ConstExpr} (h : SecCode f adr s) : s.prog.all flatD = true := by
  obtain ⟨-, -, _, _, -, h1, -, -⟩ := h
  exact h1.flat

/-- The bytes before the `j`-th directive, from the layout's sizes: `secOffset` is the sum of the sizes of the instructions and alignments (`ownSizes`). -/
theorem secOffset_own : ∀ (ds : Program) (ns : List Nat) (j : Nat), ds.all flatD = true →
    ((ds.zipWith directiveBytes (instrSizeList ds ns)).take j).sum = (ownSizes (ds.take j) ((instrSizeList ds ns).take j)).sum
  | [], _, j, _ => by simp [instrSizeList, ownSizes]
  | d :: ds, ns, 0, _ => by simp [ownSizes]
  | d :: ds, ns, j + 1, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    cases d with
    | label l =>
      have e : instrSizeList (.label l :: ds) ns = 1 :: instrSizeList ds ns := by cases ns <;> rfl
      rw [e]
      simp only [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, directiveBytes, Nat.zero_add, ownSizes]
      exact secOffset_own ds ns j h.2
    | instr i =>
      cases ns with
      | nil =>
        have e : instrSizeList (.instr i :: ds) [] = 1 :: instrSizeList ds [] := rfl
        rw [e]
        simp only [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, directiveBytes, ownSizes]
        rw [secOffset_own ds [] j h.2]
        rfl
      | cons n ns =>
        have e : instrSizeList (.instr i :: ds) (n :: ns) = max 1 n :: instrSizeList ds ns := by simp [instrSizeList, sizedByLayout]
        rw [e]
        simp only [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, directiveBytes, ownSizes]
        rw [secOffset_own ds ns j h.2, Nat.max_eq_right (Nat.le_max_left 1 n)]
    | align a b =>
      cases ns with
      | nil =>
        have e : instrSizeList (.align a b :: ds) [] = 1 :: instrSizeList ds [] := rfl
        rw [e]
        simp only [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, directiveBytes, ownSizes]
        rw [secOffset_own ds [] j h.2]
        rfl
      | cons n ns =>
        have e : instrSizeList (.align a b :: ds) (n :: ns) = max 1 n :: instrSizeList ds ns := by simp [instrSizeList, sizedByLayout]
        rw [e]
        simp only [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, directiveBytes, ownSizes]
        rw [secOffset_own ds ns j h.2, Nat.max_eq_right (Nat.le_max_left 1 n)]
    | _ => cases h.1

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **At each `leaq` of a `tls_index` of a section with `SecCode`, the host has the pair**, with the sizes 7 and 5, at the address `vaddr + secOffset s j`; and the file's 12 bytes there
are the linker's. -/
theorem SecCode.pair_site {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr} (hs : s ∈ lay.rawSectionsExt spec X)
    (h : SecCode f adr s) {l : Label} (hl : l.endsWith "@TLSLD" = true) {j : Nat} (hj : s.prog[j]? = (accessPair l)[0]?) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ k, (TlsPair.pairCode l).IsInfixAt Host.prog k ∧ Host.layout.size k = 7 ∧ Host.layout.size (k + 1) = 5 ∧
      Host.addrOf k = Int64.ofNat (s.vaddr + secOffset s j) ∧
      ∀ bs, f.vaddrToSlice s.vaddr s.byteLen = some bs → (bs.extract (secOffset s j) (secOffset s j + 12)).data.toList = relaxedBytes := by
  obtain ⟨k0, hP, haddr, hsize⟩ := structuralOkExt_sizes hX hs
  obtain ⟨hn1, hz7, hz5⟩ := h.size_index hl hj
  have a0 : s.prog[j]? = some ((TlsPair.pairCode l)[0]'(by simp [TlsPair.pairCode])) := hj
  have a1 : s.prog[j + 1]? = some ((TlsPair.pairCode l)[1]'(by simp [TlsPair.pairCode])) := hn1
  have hj0 : j < s.prog.length := (List.getElem?_eq_some_iff.mp a0).1
  have hflat := h.flat
  refine ⟨k0 + j, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.isInfixAt_iff_getElem?.mpr fun i hi ↦ ?_
    have hi2 : i < 2 := by simpa [TlsPair.pairCode] using hi
    interval_cases i
    · exact hP.1.getElem?_of a0 rfl
    · exact hP.1.getElem?_of a1 (by omega)
  · rw [hsize j 7 _ hz7 a0]
    simp [directiveBytes, TlsPair.pairCode]
  · rw [Nat.add_assoc, hsize (j + 1) 5 _ hz5 a1]
    simp [directiveBytes, TlsPair.pairCode]
  · exact haddr j hj0.le
  · intro bs hbs
    obtain ⟨-, -, _, ns, -, -, -, hz⟩ := (id h : SecCode f adr s)
    have ho : (ownSizes (s.prog.take j) (s.dirSizes.take j)).sum = secOffset s j := by
      unfold secOffset
      rw [← hz]
      exact (secOffset_own s.prog ns j hflat).symm
    exact h.bytes_index hl hj hbs ho

open ProverAsm.Runtime.TlsPair ProverX64V3Clmul.Runtime ProverAsm.Statement NativeRustcX64.Sym

/-- **`relaxed_refines` at a place of the file**: at the `leaq` of a `tls_index` in a section with `SecCode`, the file's 12 bytes there are the linker's, and if the machine's step at them is
`MovFs0 tp` (the reading of the instruction, `hmov`), then what the code after the pair reaches from each state that the contract gives (`PairPost`), it reaches from the model's pair
and from the machine at the 12 bytes. -/
theorem SecCode.relaxed_refines {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr} (hs : s ∈ lay.rawSectionsExt spec X)
    (h : SecCode f adr s) {l : Label} (hl : l.endsWith "@TLSLD" = true) {j : Nat} (hj : s.prog[j]? = (accessPair l)[0]?)
    {rt : Runtime} {S : Nat} {σ : RtState} {tp : BitVec 64} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ k, Host.addrOf k = Int64.ofNat (s.vaddr + secOffset s j) ∧
      (∀ bs, f.vaddrToSlice s.vaddr s.byteLen = some bs → (bs.extract (secOffset s j) (secOffset s j + 12)).data.toList = relaxedBytes) ∧
      (TlsGetAddrSpec rt S tp → PltJmp "__tls_get_addr" → ∀ {m : MachineData}, PairPre rt S σ l m → WordAt m.dmem tp 8 tp.toNat →
        ∀ {s' : MachineState}, MovFs0 tp ⟨m, Host.addrOf k⟩ s' → ∀ {Q : MachineState → Prop},
        (∀ m', PairPost rt S σ tp m m' → Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + 2)⟩) →
        Eventually (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ ∧ Eventually (step1 Host.exe) Q s') := by
  let host : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨k, hinf, h7, h5, hadr, hby⟩ := h.pair_site hX hs hl hj
  exact ⟨k, hadr, hby, @fun htls hplt _ hpre hself _ hmov _ cont ↦ TlsPair.relaxed_refines htls hplt hinf h7 h5 hpre hself hmov cont⟩

#guard_axioms structuralOkExt_sizes
#guard_axioms SecCode.pair_site
#guard_axioms SecCode.relaxed_refines

end

end ProverAsm.Runtime.X64
