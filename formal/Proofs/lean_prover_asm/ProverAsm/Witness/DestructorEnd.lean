module

public import Bridge.ProverAsm.Statement.Runtime.SetupEnds
public import Elf.X64.HostExt
public import ProverAsm.Runtime.LibcWitness.PairJob
public import ProverAsm.Runtime.X64.Cause.Library
import ProverAsm.Runtime.LibcWitness.States
import ProverAsm.Heavy

/-!
# A C library without memory for a destructor's record reaches the named end

`refusedHost` is a program beside a library with an entry for each function that the statements name. Its `__cxa_thread_atexit_impl` has one answer: the entry of `abort`, with RSP 8 bytes below the call's, as where
glibc's `calloc` has no memory for the record. Each other call does not come back.

- `refused_ends`: a call of `__cxa_thread_atexit_impl` with 8 bytes of stack ends at `DtorNoMemory`.
- `refused_spec`: so this library meets `CxaThreadAtexitSpec`, and no call of it returns.
- `refused_answers`: each answer is as `RecordAnswers` says.
- `refused_text`, `refused_live`: it has the two properties that an end theorem asks for.
- `dtorNoMemory_reached`: a call that the contract covers reaches the end, in a state with two threads (`pairRt`): the dispatcher calls, and the pool's worker is alive.
-/

public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem NativeRustcX64.BinaryBridge NativeRustc.ElfWitness ProverAsm.Runtime

/-! ## The library -/

/-- The functions of the library: the one that is refused memory, `abort`, and each other one that the statements name. -/
def refusedNames : List Label :=
  "__cxa_thread_atexit_impl" :: "abort" ::
    (runtimeSyms ++ threadSyms ++ poolLibcSyms ++ topoRequests).eraseDups.filter fun l ↦ l != "__cxa_thread_atexit_impl" && l != "abort"

/-- For each name a section with one byte of data. -/
def refusedSecs : List (FlatSec Instr ConstExpr) := refusedNames.zipIdx.map fun (l, j) ↦ x64RodataFlatSec l [0] (0x200000 + 16 * j)

/-- **What a call answers**: `__cxa_thread_atexit_impl` comes to `abort`, each other function stays at its entry. -/
@[expose] def refusedAns (s t : MachineState) : Prop :=
  (s.pc = Int64.ofNat 0x200000 ∧ t = ⟨{ s.data with regs := s.data.regs.set64 .rsp (rspOf s.data - 8#64) }, Int64.ofNat 0x200010⟩) ∨ (s.pc ≠ Int64.ofNat 0x200000 ∧ t = s)

theorem refusedAns_fs : ∀ s t, refusedAns s t → t.data.fsBase = s.data.fsBase := by
  rintro s _ (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> rfl

def refusedSpec : X64ElfSpec where
  codeFns := []
  rodataSecs := []
  gotSyms := []
  hiddenSyms := []

def refusedLay : X64ElfLayout where
  codeAddrs := []
  instrSizes := []
  rodataAddrs := []
  gotAddrs := runtimeSyms.zipIdx.map fun (l, j) ↦ (l, 0xA000 + 8 * j)

theorem refusedLay_ok : refusedLay.structuralOkExt refusedSpec ([] ++ refusedSecs) = true := by
  decide +kernel

theorem refusedSecs_ok : refusedSecs.all libSecOk = true := by
  decide +kernel

/-- **The host of this library.** That memory was refused proves nothing more here. -/
@[instance_reducible] def refusedHost : Host :=
  mkX64HostLib refusedSpec refusedLay [] refusedSecs refusedLay_ok refusedSecs_ok refusedAns refusedAns_fs True modelTp

section
attribute [local instance] refusedHost

theorem refused_sec : ∀ l ∈ refusedNames, ∃ s ∈ refusedSecs, ∃ r, s.prog = .label l :: r := by
  intro l hl
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hl
  exact ⟨_, List.mem_map.mpr ⟨(l, j), List.mem_zipIdx_iff_getElem?.mpr hj, rfl⟩, _, rfl⟩

/-- Each function has its label at its entry. -/
theorem refused_entry {l : Label} (hl : l ∈ refusedNames) : Host.library.entry (Kraken.label! l) := by
  obtain ⟨s, hs, r, hr⟩ := refused_sec l hl
  exact mkX64HostLib_entry hs hr

theorem refused_atexit : Kraken.label! "__cxa_thread_atexit_impl" = Int64.ofNat 0x200000 :=
  X64ElfLayout.structuralOkExt_label refusedLay_ok (s := x64RodataFlatSec "__cxa_thread_atexit_impl" [0] 0x200000)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(_, 0), List.mem_zipIdx_iff_getElem?.mpr rfl, rfl⟩))) rfl

theorem refused_abort : Kraken.label! "abort" = Int64.ofNat 0x200010 :=
  X64ElfLayout.structuralOkExt_label refusedLay_ok (s := x64RodataFlatSec "abort" [0] 0x200010)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(_, 1), List.mem_zipIdx_iff_getElem?.mpr rfl, rfl⟩))) rfl

/-- **The library has each function that the statements name, and `abort` does not come back.** -/
theorem refused_text : TextOk where
  entries l hl := refused_entry (by
    have h : ∀ l ∈ "abort" :: (runtimeSyms ++ threadSyms ++ poolLibcSyms ++ topoRequests), l ∈ refusedNames := by decide +kernel
    exact h l hl)
  aborts s t h ha := ha.elim (fun ha ↦ absurd ((refused_abort.symm.trans h.symm).trans ha.1) (by decide)) fun ha ↦ ha.2

/-- **Each call has an answer.** -/
theorem refused_live : Host.library.Live := fun s _ _ ↦ by
  by_cases h : s.pc = Int64.ofNat 0x200000
  · exact ⟨_, .inl ⟨h, rfl⟩⟩
  · exact ⟨s, .inr ⟨h, rfl⟩⟩

/-- **Each call ends at the named end.** -/
theorem refused_ends {m : MachineData} {S : Nat} (hs : StackOk m S) (h8 : 8 ≤ S) :
    Eventually (step1 Host.exe) (DtorNoMemory m) ⟨m, Kraken.label! "__cxa_thread_atexit_impl"⟩ := by
  refine .step _ _ (fun _ ↦ .inl ⟨refused_entry List.mem_cons_self, fun t ht ↦ ht⟩) fun t ht ↦ .done _ ?_
  have ha := ht
  rcases ht with ⟨-, rfl⟩ | ⟨h, -⟩
  · refine ⟨refused_abort.symm, ?_, trivial, ha⟩
    have := hs.1; have := hs.2.1
    show (rspOf m - 8#64).toNat < _
    bv_omega
  · exact absurd refused_atexit h

/-- **Each answer to a call of `__cxa_thread_atexit_impl` is as `RecordAnswers` says**: the end of the process at `abort`. -/
theorem refused_answers {rt : Runtime} {S : Nat} (h8 : 8 ≤ S) : Cause.RecordAnswers rt S where
  entry := refused_entry List.mem_cons_self
  ans σ m h _ _ _ t ht := by
    have hs := h.1
    rcases ht with ⟨-, rfl⟩ | ⟨h, -⟩
    · refine .inr ⟨refused_abort.symm, ?_⟩
      have := hs.1; have := hs.2.1
      show (rspOf m - 8#64).toNat < _
      bv_omega
    · exact absurd refused_atexit h

/-- **This library meets the contract.** -/
theorem refused_spec {rt : Runtime} {S : Nat} (h8 : 8 ≤ S) : CxaThreadAtexitSpec rt S :=
  fun _ _ h _ _ ↦ (refused_ends h.1 h8).mono fun _ ↦ .inr

end

/-! ## One call -/

/-- The memory with the words `W`. -/
@[expose] def words (W : List (BitVec 64 × BitVec 64)) : DataMem := W.foldr (fun x d ↦ put d x.1 x.2) ∅

theorem words_at {W : List (BitVec 64 × BitVec 64)} (h : W.Pairwise fun x y ↦ ∀ i < 8, ¬ InRange x.1 8 (y.1 + BitVec.ofNat 64 i)) :
    ∀ x ∈ W, WordAt (words W) x.1 8 x.2.toNat := by
  induction W with
  | nil => exact fun _ h ↦ nomatch h
  | cons w W ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact put_word _ _ _
    · exact (ih h2 x hx).of_agree fun i hi ↦ put_out (h1 x hx i hi)

/-- The blocks of thread-local storage of two threads: the dispatcher's and the pool's worker 1's. -/
@[expose] def pairTls (i : Nat) : BitVec 64 := if i = 0 then 0x110000#64 else if i = 1 then 0x100010#64 else 0

/-- The worker's thread record. -/
@[expose] def pairThr (i : Nat) : BitVec 64 := if i = 1 then 0x120000#64 else 0

/-- **A runtime with two threads.** Its memory is the worker's `CURRENT`, which holds the record's address plus `16`: the worker has started and has not ended. -/
@[expose] def pairRt : Runtime where
  budget := 16
  current := 0
  pre _ := True
  Inv σ d := σ.own = InRange 0x100010#64 8 ∧ σ.tls = pairTls ∧ σ.thr = pairThr ∧ WordAt d 0x100010#64 8 0x120010
  inv_frame σ d d' h he := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.of_agree fun i hi ↦ he _ (by rw [h.1]; unfold InRange; bv_omega)⟩
  inv_rec σ d h i hi hn := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [h2] at hn
    obtain rfl : i = 1 := by
      by_contra hc
      exact hn (by rw [pairTls, ite_eq_right (Nat.pos_iff_ne_zero.1 hi), ite_eq_right hc])
    have e : σ.tls 1 + 0 = 0x100010#64 := by rw [h2]; decide
    refine ⟨fun q hq ↦ by rw [h1]; rwa [e] at hq, _, by rw [e]; exact h4, fun _ ↦ by rw [h3]; decide, fun h ↦ absurd h (by decide)⟩
  inv_tls _ _ _ h h' _ _ _ := ⟨by rw [h'.2.1, h.2.1], by rw [h'.2.2.1, h.2.2.1]⟩

section
attribute [local instance] refusedHost

theorem refused_got : ∀ l ∈ runtimeSyms, gotAddr l = 0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by
  have h := (X64ElfLayout.structuralOkExt_layout (L := Host.library) (R := True) (tp := modelTp) refusedLay_ok).2.2
  have hc : ∀ l ∈ runtimeSyms, (Int64.ofNat ((refusedLay.lookupGot l).getD 0)).toBitVec = 0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by decide +kernel
  have hs : ∀ l ∈ runtimeSyms, (refusedLay.lookupGot l).isSome = true := by decide +kernel
  intro l hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs l hl)
  refine (congrArg Int64.toBitVec (h l a ha)).trans ?_
  have := hc l hl
  rwa [ha, Option.getD_some] at this

/-- The words: the worker's `CURRENT`, the stack, and the GOT slots. -/
def refusedWords : List (BitVec 64 × BitVec 64) :=
  (0x100010#64, 0x120010#64) :: (0x9008#64, 0#64) :: (0x9010#64, 0#64) :: (0x9018#64, 0#64) :: runtimeSyms.map fun l ↦ (0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l), (Kraken.label! l).toBitVec)

def refusedData : MachineData where
  regs := { rsp := 0x9018, rdx := .ofBitVec (Kraken.label! dsoHandleWordLabel).toBitVec }
  dmem := words refusedWords
  fsBase := modelTp

theorem refusedWords_apart : refusedWords.Pairwise fun x y ↦ ∀ i < 8, ¬ InRange x.1 8 (y.1 + BitVec.ofNat 64 i) := by
  have h : (refusedWords.map (·.1)).Pairwise fun x y ↦ ∀ i < 8, ¬ InRange x 8 (y + BitVec.ofNat 64 i) := by
    rw [show refusedWords.map (·.1) = [0x100010#64, 0x9008#64, 0x9010#64, 0x9018#64] ++ runtimeSyms.map fun l ↦ 0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) by
      simp [refusedWords, List.map_map, Function.comp_def]]
    unfold InRange
    decide +kernel
  exact List.pairwise_map.1 h

/-- **The end is reached, with two threads**: on one host a library with an answer for each call meets the contract, and a call that the contract covers, in a state that names a second live thread, ends at the named end. -/
theorem dtorNoMemory_reached : ∃ (_ : Host) (rt : Runtime) (σ : RtState) (m : MachineData), TextOk ∧ Host.library.Live ∧ m.fsBase = Host.tp ∧ CxaThreadAtexitSpec rt 16 ∧ Cause.RecordAnswers rt 16 ∧ RtPre rt 16 σ m ∧ CallRule m ∧
    (σ.tls 0 ≠ 0 ∧ σ.tls 1 ≠ 0 ∧ σ.tls 0 ≠ σ.tls 1) ∧ reg m .rdx = (Kraken.label! dsoHandleWordLabel).toBitVec ∧ Eventually (step1 Host.exe) (DtorNoMemory m) ⟨m, Kraken.label! "__cxa_thread_atexit_impl"⟩ := by
  have hW := words_at refusedWords_apart
  have hst : StackOk refusedData 16 := ⟨by decide, by decide, fun i hi ↦ by
    have h1 := hW (0x9008#64, 0#64) (by simp [refusedWords])
    have h2 := hW (0x9010#64, 0#64) (by simp [refusedWords])
    have h3 := hW (0x9018#64, 0#64) (by simp [refusedWords])
    show ((words refusedWords).get? (0x9018#64 - 16#64 + BitVec.ofNat 64 i)).isSome
    rcases Nat.lt_or_ge i 8 with h | h
    · simpa using h1.1 i h
    rcases Nat.lt_or_ge i 16 with h' | h'
    · rw [show 0x9018#64 - 16#64 + BitVec.ofNat 64 i = 0x9010#64 + BitVec.ofNat 64 (i - 8) by bv_omega]; exact h2.1 _ (by omega)
    · rw [show 0x9018#64 - 16#64 + BitVec.ofNat 64 i = 0x9018#64 + BitVec.ofNat 64 (i - 16) by bv_omega]; exact h3.1 _ (by omega)⟩
  have hb : ∀ l ∈ runtimeSyms, ∀ i < 8, 0xA000 ≤ (gotAddr l + BitVec.ofNat 64 i).toNat ∧ (gotAddr l + BitVec.ofNat 64 i).toNat < 0xA068 := by
    have : ∀ l ∈ runtimeSyms, ∀ i < 8, 0xA000 ≤ (0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) + BitVec.ofNat 64 i).toNat ∧
      (0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) + BitVec.ofNat 64 i).toNat < 0xA068 := by decide +kernel
    intro l hl; rw [refused_got l hl]; exact this l hl
  have h0 := hW (0x100010#64, 0x120010#64) List.mem_cons_self
  have own : ∀ p, InRange 0x100010#64 8 p → 0x100010 ≤ p.toNat := fun p hp ↦ by unfold InRange at hp; bv_omega
  refine ⟨refusedHost, pairRt, ⟨InRange 0x100010#64 8, [], pairTls, pairThr, fun _ ↦ 0⟩, refusedData, refused_text, refused_live, rfl, refused_spec (by decide), refused_answers (by decide), ⟨hst, ⟨rfl, rfl, rfl, h0⟩,
    ⟨fun _ h ↦ (nomatch h), List.Pairwise.nil, fun _ h ↦ (nomatch h)⟩, ?_, ⟨fun l hl' ↦ ⟨?_, ?_, ?_⟩, fun _ h ↦ (nomatch h), ?_⟩, ?_⟩, ⟨by decide, rfl⟩, ⟨by decide, by decide, by decide⟩, rfl, refused_ends hst (by decide)⟩
  · intro p hp ho
    have h1 := own p ho
    have h2 : (p - (0x9018#64 - BitVec.ofNat 64 16)).toNat < 16 + 8 := hp
    bv_omega
  · rw [refused_got l hl']
    exact hW (_, (Kraken.label! l).toBitVec) (by simp only [refusedWords, List.mem_cons]; exact .inr (.inr (.inr (.inr (List.mem_map.2 ⟨l, hl', rfl⟩)))))
  · have := hb l hl' 0 (by decide); unfold NoWrap; bv_omega
  · intro i hi h
    have h1 := own _ h
    have h2 := hb l hl' i hi
    omega
  · have : runtimeSyms.Pairwise fun l l' ↦ Apart (0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l)) 8 (0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l')) 8 := by
      unfold Apart; decide +kernel
    exact this.imp_of_mem fun h1 h2 h ↦ by rw [refused_got _ h1, refused_got _ h2]; exact h
  · intro l hl' i hi h
    have h1 := hb l hl' i hi
    have h2 : (gotAddr l + BitVec.ofNat 64 i - (0x9018#64 - BitVec.ofNat 64 16)).toNat < 16 + 8 := h
    bv_omega

end

#guard_axioms refused_text
#guard_axioms refused_live
#guard_axioms refused_spec
#guard_axioms dtorNoMemory_reached

end ProverAsm.Runtime.LibcWitness
