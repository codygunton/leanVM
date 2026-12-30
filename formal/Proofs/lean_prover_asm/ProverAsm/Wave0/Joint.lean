import ProverAsm.Wave0.Join
import ProverAsm.Wave0.NoCode

/-!
# One entry memory for the hole, the slots, the `tls_index` words and the stack

`joint_memory`: from the captured memory `d` of a process and its load bias, ONE model memory that agrees with `d` moved
down by the bias at every byte but the runtime's 13 slots, and on which `LoaderTls`, `GotSlots`, `HoleUnmapped` and the
stack hold together. No byte of it is made up: a byte that the model maps, the process maps too (`joint_mapped`).

- The slots hold the bound address less the bias: that is the relocation, and the only change.
- The nine `tls_index` labels name 16 zero bytes each that the FILE has in a read-only segment (`tlsWordsCheck`). The
  process has no `tls_index`: the linker relaxed every access. That the relaxed access does what the model's pair does
  through these words is a separate matter for each site (`TlsPairCorrespondence`).

What this does not give: `Contracts`. On a host with labels alone for the C library it is false (`NoCode.lean`), so no
state meets all premises of the end statements together.
-/

namespace Wave0.Joint

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.Binary.Elf64 NativeRustc.ElfWitness
open ProverAsm.Runtime ProverAsm.Statement.X64 ProverAsm.Statement Wave0.Host Wave0.LoadBind Wave0.Instance W0P02

/-! ## The executed checks -/

/-- No section with bytes meets the hole `[2 ^ 62, 2 ^ 63)`. -/
def holeFree (secs : List (FlatSec Instr ConstExpr)) : Bool :=
  secs.all fun s => s.byteLen == 0 || decide (s.vaddr + s.byteLen ≤ 2 ^ 62) || decide (2 ^ 63 ≤ s.vaddr)

/-- The section that starts with `l` has `n` bytes and lies below the hole. -/
def sized (secs : List (FlatSec Instr ConstExpr)) (l : Label) (n : Nat) : Bool :=
  secs.any fun s => headOf s == some l && s.byteLen == n && decide (s.vaddr + n ≤ 2 ^ 62)

/-- Each `tls_index` label starts a section of 16 bytes, and each of the runtime's slot labels one of 8. -/
def placesCheck (secs : List (FlatSec Instr ConstExpr)) : Bool :=
  tlsIndexSyms.all (sized secs · 16) && runtimeSyms.all fun l => sized secs (gotLabel l) 8

/-- Each `tls_index` label is at 16 zero bytes of the file, in a readable segment that is not writable, and no
relocation touches them. -/
def tlsWordsCheck (elf : File) (secs : List (FlatSec Instr ConstExpr)) : Bool :=
  tlsIndexSyms.all fun l => (headAddr secs l).any fun a =>
    (elf.findLoadSegment a 16).any (fun p => p.pFlags &&& PF_W == 0 && p.pFlags &&& PF_R != 0) &&
      (elf.vaddrToSlice a 16).any (fun b => b.data == Array.replicate 16 0) && elf.noRelasInRange a 16

/-- Each address of a slot of the runtime is the loader's slot in the file, and its label the bound address. -/
def slotsReal (elf : File) (secs : List (FlatSec Instr ConstExpr)) (bias : Nat) (loaded : Label → Option Nat) : Bool :=
  runtimeSyms.all fun l => (slotOf elf l).any fun s => headAddr secs (gotLabel l) == some s &&
    (loaded l).any fun a => headAddr secs l == some (modelAddr bias a)

/-! ## The memory -/

variable {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

theorem sized_sec {l : Label} {n : Nat} (h : sized (lay.rawSectionsExt pinnedSpec X) l n = true) :
    ∃ s ∈ lay.rawSectionsExt pinnedSpec X, (∃ rest, s.prog = .label l :: rest) ∧ s.byteLen = n ∧ s.vaddr + n ≤ 2 ^ 62 := by
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨s, hs, headOf_eq h.1.1, h.1.2, h.2⟩

theorem slotLabels_ne : runtimeSyms.Pairwise fun l l' => gotLabel l ≠ gotLabel l' := by decide +kernel

theorem tls_ne_static : ∀ l ∈ tlsIndexSyms, ∀ t ∈ proverData.map (·.1), l ≠ t := by decide +kernel

theorem tls_ne_slot : ∀ l ∈ tlsIndexSyms, ∀ l' ∈ runtimeSyms, l ≠ gotLabel l' := by decide +kernel

/-- The runtime's slots with their words. -/
abbrev slotWords [Kraken.Labels] : List (BitVec 64 × Nat) :=
  runtimeSyms.map fun l => (gotAddr l, (Kraken.label! l).toBitVec.toNat)

/-- **One memory for the slots, the `tls_index` words, the hole and the stack.** `d` is the captured memory and `bias`
the load bias; `sp` is the model's stack pointer. -/
theorem joint_memory (hX : lay.structuralOkExt pinnedSpec X = true)
    (hp : placesCheck (lay.rawSectionsExt pinnedSpec X) = true) (d : DataMem) (bias : Nat) (σ : RtState)
    (sp : BitVec 64) (S : Nat) (hS : S ≤ sp.toNat) (hsp : sp.toNat + 8 ≤ 2 ^ 64) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    (∀ l ∈ tlsIndexSyms, WordAt d (addrOf l + 8#64 + BitVec.ofNat 64 bias) 8 0) →
    (∀ p, InHole p → (d.get? (p + BitVec.ofNat 64 bias)).isNone) →
    (∀ i < S + 8, (d.get? (sp - BitVec.ofNat 64 S + BitVec.ofNat 64 i + BitVec.ofNat 64 bias)).isSome) →
    (∀ l ∈ runtimeSyms, ∀ i < 8, ¬ σ.own (gotAddr l + BitVec.ofNat 64 i)) →
    (∀ b ∈ σ.live, GotApart b.1 b.2) →
    ∃ d' : DataMem, (∀ m : MachineData, m.dmem = d' → LoaderTls m ∧ (rspOf m = sp → StackOk m S)) ∧
      GotSlots σ d' ∧ HoleUnmapped d' ∧
      ∀ p, (∀ w ∈ slotWords, ¬ InRange w.1 8 p) → d'.get? p = d.get? (p + BitVec.ofNat 64 bias) := by
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  intro htls hhole hstack hown hlive
  simp only [placesCheck, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨hpT, hpS⟩ := hp
  -- the slots: bounds and apartness
  have hslot : ∀ l ∈ runtimeSyms, NoWrap (gotAddr l) 8 ∧ (gotAddr l).toNat + 8 ≤ 2 ^ 62 := fun l hl => by
    obtain ⟨s, hs, ⟨rest, e⟩, hn, hb⟩ := sized_sec (hpS l hl)
    obtain ⟨h1, h2⟩ := section_noWrap hX hs e
    have h1 : (gotAddr l).toNat = s.vaddr := h1
    rw [hn] at h2
    exact ⟨h2, by omega⟩
  have hap : runtimeSyms.Pairwise fun l l' => Apart (gotAddr l) 8 (gotAddr l') 8 :=
    slotLabels_ne.imp_of_mem fun {l l'} hl hl' hne => by
      obtain ⟨s, hs, ⟨_, e⟩, hn, -⟩ := sized_sec (hpS l hl)
      obtain ⟨s', hs', ⟨_, e'⟩, hn', -⟩ := sized_sec (hpS l' hl')
      have h := sections_apart hX hs hs' e e' hne
      rw [hn, hn'] at h
      exact h
  have hpw : slotWords.Pairwise fun a b => ∀ p, InRange b.1 8 p → ¬ InRange a.1 8 p := by
    rw [slotWords, List.pairwise_map]
    exact hap.imp_of_mem fun {l l'} hl hl' h p hp hp' => not_both (hslot l hl).1 (hslot l' hl').1 h hp' hp
  obtain ⟨d', hw, hd⟩ := exists_model d bias slotWords
    (fun w hw => by obtain ⟨l, -, rfl⟩ := List.mem_map.mp hw; exact (Kraken.label! l).toBitVec.isLt) hpw
  have hwS : ∀ l ∈ runtimeSyms, WordAt d' (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := fun l hl =>
    hw _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  -- a slot byte is mapped
  have hmap : ∀ p, (∃ w ∈ slotWords, InRange w.1 8 p) → (d'.get? p).isSome := fun p ⟨w, hwm, hp⟩ => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hwm
    have h := (hwS l hl).1 _ hp
    have e : gotAddr l + BitVec.ofNat 64 (p - gotAddr l).toNat = p := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rwa [e] at h
  refine ⟨d', fun m hm => ⟨⟨fun l hl => ?_, ?_⟩, fun hr => ?_⟩, ⟨fun l hl => ⟨hwS l hl, (hslot l hl).1, hown l hl⟩, hlive, hap⟩,
    fun p hp => ?_, hd⟩
  · -- the offset word
    rw [hm]
    obtain ⟨s, hs, ⟨_, e⟩, hn, hb⟩ := sized_sec (hpT l hl)
    obtain ⟨h1, h2⟩ := section_noWrap hX hs e
    refine WordAt.moveTo (htls l hl) fun i hi => ?_
    rw [hd]
    · congr 1
      ac_rfl
    · intro w hwm hin
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hwm
      obtain ⟨s', hs', ⟨_, e'⟩, hn', -⟩ := sized_sec (hpS l' hl')
      have h := sections_apart hX hs hs' e e' (tls_ne_slot l hl l' hl')
      rw [hn, hn'] at h
      rw [hn] at h2
      refine not_both h2 (hslot l' hl').1 h ?_ hin
      unfold InRange
      have e3 : (addrOf l + 8#64 + BitVec.ofNat 64 i - addrOf l).toNat = 8 + i := by bv_omega
      omega
  · -- the 16 bytes against the statics
    intro p hp hq
    obtain ⟨r, hr, hp⟩ := hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r', hr', hq⟩ := hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨s, hs, ⟨_, e⟩, hn, -⟩ := sized_sec (hpT l hl)
    obtain ⟨v, hv⟩ := relSec_of_mem (layout_lengths hX).2 (show t ∈ pinnedSpec.dataSecs by rw [spec_dataSecs]; exact ht)
    have hv := dataSecs_sub (X := X) hv
    have h := sections_apart hX hs hv e rfl (tls_ne_static l hl t.1 (List.mem_map_of_mem ht))
    have h2 := (section_noWrap hX hs e).2
    rw [hn] at h h2
    exact not_both h2 (region_of_sec hX hv).2 h hp hq
  · -- the stack
    refine ⟨by rw [hr]; exact hS, by rw [hr]; exact hsp, fun i hi => ?_⟩
    rw [hr, hm]
    by_cases h : ∃ w ∈ slotWords, InRange w.1 8 (sp - BitVec.ofNat 64 S + BitVec.ofNat 64 i)
    · exact hmap _ h
    · rw [hd _ fun w hw hin => h ⟨w, hw, hin⟩]
      exact hstack i hi
  · -- the hole
    rw [hd]
    · exact hhole p hp
    · intro w hwm hin
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hwm
      have h := inRange_bounds (hslot l hl).1 hin
      have h' := (hslot l hl).2
      unfold InHole at hp
      omega

/-- **The model maps nothing that the process does not**, if the process maps its slots. -/
theorem joint_mapped [_root_.Host] {d d' : DataMem} {bias : Nat}
    (hd : ∀ p, (∀ w ∈ slotWords, ¬ InRange w.1 8 p) → d'.get? p = d.get? (p + BitVec.ofNat 64 bias))
    (hs : ∀ p, (∃ w ∈ slotWords, InRange w.1 8 p) → (d.get? (p + BitVec.ofNat 64 bias)).isSome) (p : BitVec 64)
    (h : (d'.get? p).isSome) : (d.get? (p + BitVec.ofNat 64 bias)).isSome := by
  by_cases hw : ∃ w ∈ slotWords, InRange w.1 8 p
  · exact hs p hw
  · rwa [hd p fun w hm hin => hw ⟨w, hm, hin⟩] at h

#print axioms joint_memory
#print axioms joint_mapped

end Wave0.Joint
