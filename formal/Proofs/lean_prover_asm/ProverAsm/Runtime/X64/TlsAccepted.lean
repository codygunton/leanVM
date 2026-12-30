module

public import ProverAsm.Runtime.X64.TlsPair
public import ProverAsm.Runtime.X64.TlsOffsets
public import Elf.X64.RelaxedTls

/-!
# What an accepted rewrite of a thread-local access means

The checker accepts the linker's `mov %fs:0, %rax` in place of the pair at the sites that the specification lists
(`X64ElfSpec.relaxedTls`).

- `accepted_refines`: on the host of an accepted file, at a listed site, the model's code after the pair reaches from the
  state after one assumed step `MovFs0` what it reaches from each state that the pair gives. The file has the move's 12
  bytes there.
- `offset_eq`, `accepted_operand`: an operand `S@DTPOFF + a` of an accepted function has the displacement that puts the
  access at the thread-local's address.

What stays a hypothesis: the move's effect (`MovFs0`), the thread pointer's own word, the place of the block
(`StaticBlock`), and that the processor enters the site at its first byte.
-/

namespace ProverAsm.Runtime.TlsPair

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.ElfWitness NativeRustc.Binary.X64 NativeRustc.Binary.Elf64
open ProverAsm.Statement

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}

/-- **Two model continuations at an accepted rewrite.** At a listed site the file has the linker's 12 bytes, and on the
host of the file, if the model's code after the pair reaches `Q` from each state that the pair gives, then the model
reaches `Q` through the pair, and the model reaches `Q` from the state after one assumed step `MovFs0`. It is not the
hardware's execution of the continuation. -/
theorem accepted_refines (hok : verifyX64Elf spec bs lay = .ok ()) (hX : lay.structuralOkExt spec X = true) {i : Nat}
    (hi : i < spec.codeFns.length) {j : Nat} (hj : (spec.codeFns[i].1, j) ∈ spec.relaxedTls) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ k ld, NativeRustcX64.Placed spec.codeFns[i].2 k ∧ (pairCode ld).IsInfixAt Host.prog (k + j) ∧
      (∃ elf slice, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
        elf.vaddrToSlice (lay.codeAddrs.getD i 0) ((lay.instrSizes.getD i []).foldl (· + ·) 0) = some slice ∧
        Host.addrOf (k + j) =
          Int64.ofNat (lay.codeAddrs.getD i 0 + x64DirOff spec.codeFns[i].2 (lay.instrSizes.getD i []) j) ∧
        ∀ n < 12, readU8 slice (x64DirOff spec.codeFns[i].2 (lay.instrSizes.getD i []) j + n) = x64RelaxedTls[n]?) ∧
      ∀ {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} {tp : BitVec 64}, TlsGetAddrSpec rt S tp →
        PltJmp "__tls_get_addr" → PairPre rt S σ ld m → WordAt m.dmem tp 8 tp.toNat → ∀ {s' : MachineState},
        MovFs0 tp ⟨m, Host.addrOf (k + j)⟩ s' → ∀ {Q : MachineState → Prop},
        (∀ m', PairPost rt S σ tp m m' → Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + j + 2)⟩) →
        Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + j)⟩ ∧ Eventually (step1 Host.exe) Q s' := by
  letI : Host := mkX64HostExt spec lay X hX
  obtain ⟨k, hP, hp, ha, hn⟩ := structuralOkExt_relaxed hok hX hi hj
  obtain ⟨elf, slice, he, hs, -, hb⟩ := verifyX64Elf_relaxed hok hi hj
  obtain ⟨ld, -, h1, h2⟩ := x64TlsPairAt_pair hp
  have hk : (pairCode ld).IsInfixAt Host.prog (k + j) := by
    refine List.isInfixAt_iff_getElem?.mpr fun n hlt ↦ ?_
    have hlt : n < 2 := hlt
    have g1 := hP.1.getElem?_of h1 rfl
    have g2 := hP.1.getElem?_of h2 rfl
    match n with
    | 0 => exact g1
    | 1 => exact g2
  refine ⟨k, ld, hP, hk, ⟨elf, slice, he, hs, ha, hb⟩, fun htls hplt hpre hself s' hmov Q cont ↦ ⟨?_, ?_⟩⟩
  · refine (pair_call htls hplt hk hpre).bind fun st ⟨hpc, h⟩ ↦ ?_
    obtain ⟨m', pc⟩ := st
    subst hpc
    exact cont m' (h.pairPost hpre.1)
  · obtain ⟨w, hw, rfl⟩ := hmov
    obtain rfl : w = _ := hw.2.symm.trans hself.2
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simpa only [hn] using cont _ (movRax_pairPost hpre.1 hpre.2.1 _)

/-- **The checker's value of `S@DTPOFF` is the offset of variant II**, for the symbol's value `v` in the file's one
`PT_TLS` segment of `memsz` bytes aligned to `al`. -/
theorem offset_eq {elf : File} {l : _root_.Label} {n : Nat} (h : x64TlsOffset elf l = some n) :
    ∃ seg ∈ elf.phdrs, seg.pType = 7 ∧ ∃ s ∈ elf.symtab, s.name = (l.dropEnd 7).toString ∧ ∃ al,
      (Int64.ofNat n).toBitVec = BitVec.ofInt 64 (tpoff s.value seg.pMemsz al) := by
  unfold x64TlsOffset at h
  split at h
  · cases h
  split at h
  · next seg i s hseg hsym =>
    have hm : (seg, i) ∈ elf.phdrs.zipIdx.filter (·.1.pType == 7) := by rw [hseg]; exact List.mem_singleton_self _
    have hs : s ∈ elf.symtab.filter (·.name == (l.dropEnd 7).toString) := by rw [hsym]; exact List.mem_singleton_self _
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
    obtain ⟨hs1, hs2⟩ := List.mem_filter.mp hs
    obtain ⟨al, -, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      refine ⟨seg, (List.mem_zipIdx' hm1).2 ▸ List.getElem_mem _, by simpa using hm2, s, hs1, by simpa using hs2,
        max 1 al.toNat, ?_⟩
      have hu : alignUp seg.pMemsz (max 1 al.toNat) = (seg.pMemsz + max 1 al.toNat - 1) / max 1 al.toNat * max 1 al.toNat := by
        unfold alignUp
        split
        · next h1 => rw [show max 1 al.toNat = 1 by omega]; simp
        · rfl
      rw [tpoff, hu, ← h]
      change BitVec.ofNat 64 _ = _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega
    · cases h
  · cases h

/-- **An operand that matches is at the thread-local's address**: the thread pointer plus the file's displacement `d` is
the block's address plus the symbol's value plus the addend `a`, where the loader puts the block. -/
theorem accepted_operand (hne : spec.relaxedTls ≠ []) {elf : File} {l : _root_.Label} (hl : l.endsWith "@DTPOFF" = true)
    (hfree : (lay.labelTable spec).find? (fun p ↦ p.1 == l) = none) {pc np : Nat} {a d : Int64}
    (h : constMatches .W64 pc np (x64Lookup spec lay elf) (x64Open spec) (.add (.label l) (.int64 a)) (.int64 d) = true) :
    ∃ seg ∈ elf.phdrs, seg.pType = 7 ∧ ∃ s ∈ elf.symtab, s.name = (l.dropEnd 7).toString ∧ ∃ al,
      ∀ tp blk : BitVec 64, StaticBlock tp blk seg.pMemsz al →
        tp + d.toBitVec = blk + BitVec.ofNat 64 s.value + a.toBitVec := by
  obtain ⟨n, hn, rfl⟩ := dtpoff_add_of_match (x64Open_dtpoff hne hl) h
  have hem : spec.relaxedTls.isEmpty = false := by
    cases hr : spec.relaxedTls with
    | nil => exact absurd hr hne
    | cons _ _ => rfl
  have hn : x64TlsOffset elf l = some n := by simpa [x64Lookup, hfree, hem] using hn
  obtain ⟨seg, hseg, ht, s, hs, hname, al, he⟩ := offset_eq hn
  refine ⟨seg, hseg, ht, s, hs, hname, al, fun tp blk hblk ↦ ?_⟩
  have := access_eq (a := 0) hblk (h := show UseOk seg.pMemsz al s.value 0 (tpoff s.value seg.pMemsz al) from (Int.add_zero _).symm)
  rw [Int64.toBitVec_add, he, ← BitVec.add_assoc, this]
  simp

end

end ProverAsm.Runtime.TlsPair
