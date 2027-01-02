module

public import Bridge.ProverAsm.Statement.Runtime.SetupEnds
public import ProverAsm.Runtime.LibcWitness.PairJob
import ProverAsm.Runtime.LibcWitness.OnceCall
import ProverAsm.Runtime.AtomicLoad
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Runtime.LibcWitness.States
import ProverAsm.Heavy
import all Bridge.Elf.X64.BinaryBridge

/-!
# A C library without memory for a destructor's record reaches the named end

`refused_ends`: where `__cxa_thread_atexit_impl` asks `calloc` for one record of 32 bytes, `calloc` has no memory, and the function then calls `abort`, each call with 16 bytes of stack ends
at `DtorNoMemory`. So this library meets `CxaThreadAtexitSpec`, and no call of it returns (`refused_spec`).
-/

public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem NativeRustcX64.BinaryBridge ProverAsm.Runtime

/-- `__cxa_thread_atexit_impl` of a library whose `calloc` is refused, with no test of the answer. -/
@[expose] def refusedAtexit : List Directive :=
  .label "__cxa_thread_atexit_impl" :: ([immI .rdi 1, immI .rsi 32, callI "calloc", callI "abort"].map .instr)

/-- A `calloc` with no memory. -/
@[expose] def refusedCalloc : List Directive := .label "calloc" :: ([immI .rax 0, retI].map .instr)

section

variable [Host] {rt : Runtime} {S kA kC : Nat}

/-- Two parts of a run. -/
private theorem both {P Q : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) P s) (hP : ∀ t, P t → Eventually (step1 Host.exe) Q t) :
    Eventually (step1 Host.exe) Q s := by
  induction h with
  | done _ h => exact hP _ h
  | step _ _ h _ ih => exact .step _ _ h ih

/-- One step of a run. -/
private theorem go {P Q : MachineState → Prop} {s : MachineState} (h : step1In Host.exe (fun _ ↦ True) (fun _ ↦ True) s P)
    (hP : ∀ t, P t → Eventually (step1 Host.exe) Q t) : Eventually (step1 Host.exe) Q s := .step _ _ (stepAny h) hP

/-- **Each call ends at the named end**. -/
theorem refused_ends (hA : NativeRustcX64.Placed refusedAtexit kA) (hC : NativeRustcX64.Placed refusedCalloc kC) {m : MachineData}
    (hs : StackOk m S) (h8 : 8 ≤ S) : Eventually (step1 Host.exe) (DtorNoMemory m) ⟨m, Kraken.label! "__cxa_thread_atexit_impl"⟩ := by
  have eA : Kraken.label! "__cxa_thread_atexit_impl" = Host.addrOf (kA + 1) := (hA.label (j := 0) rfl).trans (addrOf_label (hA.1.getElem?_of (i := 0) rfl rfl)).symm
  have eC : Kraken.label! "calloc" = Host.addrOf (kC + 1) := (hC.label (j := 0) rfl).trans (addrOf_label (hC.1.getElem?_of (i := 0) rfl rfl)).symm
  let b : BitVec 64 := rspOf m - 8#64
  have hb : Mapped m.dmem b 8 := fun i hi ↦ by
    have := hs.2.2 (S - 8 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 8 + i) = b + BitVec.ofNat 64 i by
      rw [show BitVec.ofNat 64 (S - 8 + i) = BitVec.ofNat 64 S - 8#64 + BitVec.ofNat 64 i by
        rw [BitVec.ofNat_add, BitVec.ofNat_sub_ofNat_of_le S 8 (by decide) h8]]
      simp only [b]; bv_omega] at this
  have hw : NoWrap b 8 := by have := hs.1; have := hs.2.1; unfold NoWrap; simp only [b]; bv_omega
  let c : MachineData := { m with regs := ((m.regs.set64 .rdi 1#64).set64 .rsi 32#64).set64 .rsp b, dmem := put m.dmem b (Host.addrOf (kA + 3 + 1)).toBitVec }
  have hcb : Mapped c.dmem b 8 := fun i hi ↦ put_kept _ _ _ _ (hb i hi)
  have rc : retOf c = Host.addrOf (kA + 4) := (retOf_word (put_word m.dmem b (Host.addrOf (kA + 3 + 1)).toBitVec)).trans (Int64.ofBitVec_toBitVec _)
  let r : MachineData := { c with regs := (c.regs.set64 .rax 0#64).set64 .rsp (b + 8) }
  have hrb : rspOf r - 8#64 = b := by show b + 8 - 8#64 = b; bv_omega
  let z : MachineData := { r with regs := r.regs.set64 .rsp b, dmem := put r.dmem b (Host.addrOf (kA + 4 + 1)).toBitVec }
  have h1 : Eventually (step1 Host.exe) (· = ⟨c, Kraken.label! "calloc"⟩) ⟨m, Kraken.label! "__cxa_thread_atexit_impl"⟩ := by
    rw [eA]
    refine go (P := (· = _)) (movi_step (hA.1.getElem?_of (i := 1) rfl rfl) rfl) ?_
    rintro _ rfl
    refine go (P := (· = _)) (movi_step (hA.1.getElem?_of (i := 2) rfl rfl) rfl) ?_
    rintro _ rfl
    exact go (P := (· = _)) (call_at (b := b) (hA.1.getElem?_of (i := 3) rfl rfl) rfl hb hw (fun _ _ ↦ trivial) rfl) fun _ h ↦ .done _ h
  have h2 : Eventually (step1 Host.exe) (· = ⟨r, retOf c⟩) ⟨c, Kraken.label! "calloc"⟩ := by
    rw [eC]
    refine go (P := (· = _)) (movi_step (hC.1.getElem?_of (i := 1) rfl rfl) rfl) ?_
    rintro _ rfl
    exact go (P := (· = _)) (retq_step (hC.1.getElem?_of (i := 2) rfl rfl) hcb hw (fun _ _ ↦ trivial) rfl) fun _ h ↦ .done _ h
  have h3 : Eventually (step1 Host.exe) (· = ⟨z, Kraken.label! "abort"⟩) ⟨r, retOf c⟩ := by
    rw [rc]
    exact go (P := (· = _)) (call_at (b := b) (hA.1.getElem?_of (i := 4) rfl rfl) hrb hcb hw (fun _ _ ↦ trivial) rfl) fun _ h ↦ .done _ h
  refine both (eventually_reaches h1) ?_
  rintro _ ⟨rfl, r1⟩
  refine both (eventually_reaches h2) ?_
  rintro _ ⟨rfl, r2⟩
  refine (eventually_reaches h3).mono ?_
  rintro _ ⟨rfl, r3⟩
  exact ⟨rfl, by
    have := hs.1; have := hs.2.1
    show (rspOf m - 8#64).toNat < _
    bv_omega, _, _, r1, rfl, rfl, rfl, r2, rfl, rfl, rfl, r3⟩

/-- **This library meets its contract.** -/
theorem refused_spec (hA : NativeRustcX64.Placed refusedAtexit kA) (hC : NativeRustcX64.Placed refusedCalloc kC) (h8 : 8 ≤ S) :
    CxaThreadAtexitSpec rt S := fun _ _ h _ _ ↦ (refused_ends hA hC h.1 h8).mono fun _ ↦ .inr

end

/-! ## One host and one call -/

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

/-- A runtime with one fixed byte, `0` at `p`, and nothing else. -/
@[expose] def oneByte (p : BitVec 64) : Runtime where
  budget := 16
  current := 0
  pre _ := True
  Inv σ d := σ.own = (· = p) ∧ (∀ i, σ.tls i = 0) ∧ d.get? p = some 0
  inv_frame σ d d' h he := ⟨h.1, h.2.1, (he p (by rw [h.1])).trans h.2.2⟩
  inv_rec _ _ h i _ hn := absurd (h.2.1 i) hn
  inv_tls _ _ _ h _ i hn _ := absurd (h.2.1 i) hn

def refusedSpec : X64ElfSpec where
  codeFns := [("__cxa_thread_atexit_impl", refusedAtexit), ("calloc", refusedCalloc)]
  rodataSecs := []
  gotSyms := []
  hiddenSyms := []

def refusedLay : X64ElfLayout where
  codeAddrs := [0x100000, 0x200000]
  instrSizes := [[4, 4, 4, 4], [4, 4]]
  rodataAddrs := []
  gotAddrs := runtimeSyms.zipIdx.map fun (l, j) ↦ (l, 0xA000 + 8 * j)

theorem refusedLay_ok : refusedLay.structuralOk refusedSpec = true := by
  apply structuralOk_of_linear <;> decide +kernel

/-- The host of this library. -/
@[instance_reducible] def refusedHost : Host := mkX64Host refusedSpec refusedLay refusedLay_ok 0

section
attribute [local instance] refusedHost

/-- The place of `refusedAtexit` in the program. -/
def refusedAt : Nat := (refusedHost.prog.findIdx? (· = .label "__cxa_thread_atexit_impl")).getD 0

theorem refused_place : NativeRustcX64.Placed refusedAtexit refusedAt := by decide +kernel

theorem refused_calloc : ∃ k, NativeRustcX64.Placed refusedCalloc k :=
  (X64ElfLayout.structuralOk_layout refusedSpec refusedLay refusedLay_ok 0).1 1 (by decide)

theorem refused_got : ∀ l ∈ runtimeSyms, gotAddr l = 0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by
  have h := (X64ElfLayout.structuralOk_layout refusedSpec refusedLay refusedLay_ok 0).2.2
  have hc : ∀ l ∈ runtimeSyms, (Int64.ofNat ((refusedLay.lookupGot l).getD 0)).toBitVec = 0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by decide +kernel
  have hs : ∀ l ∈ runtimeSyms, (refusedLay.lookupGot l).isSome = true := by decide +kernel
  intro l hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs l hl)
  unfold gotAddr
  rw [h l a ha]
  have := hc l hl
  rwa [ha, Option.getD_some] at this

/-- The words: the library's byte, the stack, and the GOT slots. -/
def refusedWords : List (BitVec 64 × BitVec 64) :=
  (0x100010#64, 0#64) :: (0x9008#64, 0#64) :: (0x9010#64, 0#64) :: (0x9018#64, 0#64) :: runtimeSyms.map fun l ↦ (0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l), (Kraken.label! l).toBitVec)

def refusedData : MachineData where
  regs := { rsp := 0x9018, rdx := .ofBitVec (Kraken.label! dsoHandleWordLabel).toBitVec }
  dmem := words refusedWords
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem refusedWords_apart : refusedWords.Pairwise fun x y ↦ ∀ i < 8, ¬ InRange x.1 8 (y.1 + BitVec.ofNat 64 i) := by
  have h : (refusedWords.map (·.1)).Pairwise fun x y ↦ ∀ i < 8, ¬ InRange x 8 (y + BitVec.ofNat 64 i) := by
    rw [show refusedWords.map (·.1) = [0x100010#64, 0x9008#64, 0x9010#64, 0x9018#64] ++ runtimeSyms.map fun l ↦ 0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) by
      simp [refusedWords, List.map_map, Function.comp_def]]
    unfold InRange
    decide +kernel
  exact List.pairwise_map.1 h

/-- **The end is reached**: on one host a library meets its contract, and a call that the contract covers ends at the named end. -/
theorem dtorNoMemory_reached : ∃ (H : Host) (rt : Runtime) (σ : RtState) (m : MachineData), @CxaThreadAtexitSpec H rt 16 ∧ RtPre rt 16 σ m ∧ CallRule m ∧
    reg m .rdx = (Kraken.label! dsoHandleWordLabel).toBitVec ∧ Eventually (step1 Host.exe) (DtorNoMemory m) ⟨m, Kraken.label! "__cxa_thread_atexit_impl"⟩ := by
  obtain ⟨k, hk⟩ := refused_calloc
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
  have h0 : (words refusedWords).get? 0x100010#64 = some 0 := by
    show (put _ 0x100010#64 0#64).get? _ = _
    rw [put, get?_storeInt_in _ (by decide) (by decide)]; decide
  refine ⟨refusedHost, oneByte 0x100010#64, ⟨(· = 0x100010#64), [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩, refusedData, refused_spec refused_place hk (by decide), ⟨hst, ⟨rfl, fun _ ↦ rfl, h0⟩,
    ⟨fun _ h ↦ (nomatch h), List.Pairwise.nil, fun _ h ↦ (nomatch h)⟩, ?_, ⟨fun l hl' ↦ ⟨?_, ?_, ?_⟩, fun _ h ↦ (nomatch h), ?_⟩, ?_⟩, ⟨by decide, rfl⟩, rfl, refused_ends refused_place hk hst (by decide)⟩
  · rintro p hp rfl
    exact absurd hp (by unfold scratchRet InRange; decide)
  · rw [refused_got l hl']
    exact hW (_, (Kraken.label! l).toBitVec) (by simp only [refusedWords, List.mem_cons]; exact .inr (.inr (.inr (.inr (List.mem_map.2 ⟨l, hl', rfl⟩)))))
  · have := hb l hl' 0 (by decide); unfold NoWrap; bv_omega
  · intro i hi h; have h : gotAddr l + BitVec.ofNat 64 i = 0x100010#64 := h; have := hb l hl' i hi; rw [h] at this; exact absurd this.2 (by decide)
  · have : runtimeSyms.Pairwise fun l l' ↦ Apart (0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l)) 8 (0xA000#64 + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l')) 8 := by
      unfold Apart; decide +kernel
    exact this.imp_of_mem fun h1 h2 h ↦ by rw [refused_got _ h1, refused_got _ h2]; exact h
  · intro l hl' i hi h
    have h1 := hb l hl' i hi
    have h2 : (gotAddr l + BitVec.ofNat 64 i - (0x9018#64 - BitVec.ofNat 64 16)).toNat < 16 + 8 := h
    bv_omega

end

#guard_axioms refused_spec
#guard_axioms dtorNoMemory_reached

end ProverAsm.Runtime.LibcWitness
