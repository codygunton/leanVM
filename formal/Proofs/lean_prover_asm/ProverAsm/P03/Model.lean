module

public import ProverAsm.P03.End
import ProverAsm.Runtime.LibcWitness.Bcmp
import ProverAsm.Heavy

/-!
# From the process at its load base to a state of the model at base 0

The model runs the program at the file's own addresses. `ModelOf` says how the model's memory comes from the process's: a byte is the same, and a pointer
has the base taken from it. It is a premise, and no theorem says that the model's run from such a state is the process's run.

- `loaded_model`: with it, `P03C` gives the premises on the image that the end theorems of a first call take: `BytesLoaded`, `BytesFirst`, `BlockAt`, the
  slots and the thread pointer.
- `gotSlots_of_loaded`, `errnoSlot_of_loaded`, `hole_of_loaded`, `scratch_of_loaded`: what the route through `__tls_get_addr` takes of the image, for the
  calling thread at the entry.
-/

set_option linter.concreteInstances false

namespace ProverAsm.P03

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

@[expose] public section

/-- **The model's memory `dm` for the process's memory `dp`**: on what the program can not write, on the ranges `S` of the statics and `T` of
the thread's block at `blk`, at the slots `G` (the file's addresses), and at the thread pointer `fs`. -/
structure ModelOf (f : File) (S T : List (Nat × Nat)) (G : List (BitVec 64)) (base blk fs : BitVec 64) (dp dm : DataMem) : Prop where
  bytes : ∀ a n, (∃ p ∈ f.loadSegments, p.pVaddr ≤ a ∧ a + n ≤ p.pVaddr + p.pFilesz ∧
      (p.pFlags &&& PF_W = 0 ∨ f.inRelro a n = true)) ∨ within S a n = true → f.noRelasInRange a n = true →
    ∀ i < n, dm.get? (BitVec.ofNat 64 (a + i)) = dp.get? (base + BitVec.ofNat 64 (a + i))
  word : ∀ r ∈ f.relas, r.rType = R_X86_64_RELATIVE → ∀ w : BitVec 64,
    ProverAsm.Runtime.WordAt dp (base + BitVec.ofNat 64 r.offset) 8 w.toNat →
      ProverAsm.Runtime.WordAt dm (BitVec.ofNat 64 r.offset) 8 (w - base).toNat
  thread : ∀ v n, within T v n = true → ∀ i < n,
    dm.get? (blk - base + BitVec.ofNat 64 (v + i)) = dp.get? (blk + BitVec.ofNat 64 (v + i))
  slot : ∀ a ∈ G, ∀ w : BitVec 64, ProverAsm.Runtime.WordAt dp (base + a) 8 w.toNat →
    ProverAsm.Runtime.WordAt dm a 8 (if w = 0 then 0 else (w - base).toNat)
  self : ProverAsm.Runtime.WordAt dp fs 8 fs.toNat → ProverAsm.Runtime.WordAt dm (fs - base) 8 (fs - base).toNat

end

public section

variable {f : File} {S T : List (Nat × Nat)} {G : List (BitVec 64)} {base blk tp : BitVec 64} {dp dm : DataMem}

private theorem add_sub (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem fileLoaded_of_at (h : FileLoadedAt f base dp) (M : ModelOf f S T G base blk tp dp dm) : FileLoaded f dm where
  bytes p hp hR o n ho hw hr hl i hi b hb := by
    have h1 := h.bytes p hp hR o n ho hw hr hl i hi b hb
    have h2 := M.bytes (p.pVaddr + o) n (.inl ⟨p, hp, by omega, by omega, hw⟩) hr i hi
    rw [Nat.add_assoc] at h2
    exact h2.trans h1
  word ht r hr hty hs hro h1 hl := by
    have := M.word r hr hty _ (h.word ht r hr hty hs hro h1 hl)
    rwa [add_sub] at this

private theorem dataBytes_facts {a n : Nat} {bs : List UInt8} (h : dataBytes f a n = some bs) :
    bs.length = n ∧ f.noRelasInRange a n = true := by
  refine ⟨dataBytes_length h, ?_⟩
  unfold dataBytes at h
  split at h
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      exact hc.1.2
    · cases h
  · cases h

private theorem tlsBytesOf_len {v n : Nat} {bs : List UInt8} (h : tlsBytesOf f v n = some bs) : bs.length = n := by
  unfold tlsBytesOf at h
  split at h
  · split at h
    · obtain rfl := Option.some.inj h
      exact firstBytes_length _ _ _
    · cases h
  · cases h

theorem firstLoaded_of_at (h : FirstLoadedAt f S T base blk dp) (M : ModelOf f S T G base blk tp dp dm) :
    FirstLoaded f S T (blk - base) dm where
  data a n bs hS hd i hi := by
    obtain ⟨hn, hr⟩ := dataBytes_facts hd
    have h1 := h.data a n bs hS hd i hi
    have h2 := M.bytes a n (.inr hS) hr i (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h2
    exact h2.trans h1
  word ht r hr hty hs hro h1 hl := by
    have := M.word r hr hty _ (h.word ht r hr hty hs hro h1 hl)
    rwa [add_sub] at this
  thread v n bs hT hd i hi := by
    have hn := tlsBytesOf_len hd
    have h1 := h.thread v n bs hT hd i hi
    have h2 := M.thread v n hT i (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at h2
    exact h2.trans h1

/-- The thread's block, above the loaded file in the process, is above the file in the model. -/
theorem blockAt_of_at {size top : Nat} (h1 : base.toNat + top ≤ blk.toNat) (h2 : blk.toNat + size < 2 ^ 64) :
    BlockAt (blk - base) size top := by
  have e : (blk - base).toNat = blk.toNat - base.toNat := by
    rw [BitVec.toNat_sub]
    have := base.isLt
    omega
  exact ⟨by rw [e]; omega, by rw [e]; omega⟩

/-- A slot in the model: `0`, or the function's address with `base` taken from it. -/
theorem slot_of_at (M : ModelOf f S T G base blk tp dp dm) {a : BitVec 64} (ha : a ∈ G) {v : Nat}
    (h : ProverAsm.Runtime.WordAt dp (base + a) 8 v) :
    v < 2 ^ 64 ∧ ProverAsm.Runtime.WordAt dm a 8 (if v = 0 then 0 else (BitVec.ofNat 64 v - base).toNat) := by
  have hv : v < 2 ^ 64 := h.2 ▸ ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  have e : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨hv, ?_⟩
  have := M.slot a ha (BitVec.ofNat 64 v) (by rw [e]; exact h)
  by_cases h0 : v = 0
  · subst h0
    simpa using this
  · rw [ite_eq_right h0]
    rwa [ite_eq_right fun c ↦ h0 (by rw [← e, c]; rfl)] at this


section
variable {e : Entry} {fs : List FnAt} {ts : List TabAt} {X lib : List (FlatSec Instr ConstExpr)}
  {hX : (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ lib) = true} {run : EntryRun} {site k size top : Nat} {m : MachineData}

private theorem block_ge (h : P03C e f fs ts X lib hX run site k size top) :
    (BitVec.ofNat 64 run.image.base).toNat = run.image.base ∧ (run.fsBase - BitVec.ofNat 64 k).toNat = run.fsBase.toNat - k := by
  have b := h.base.2.1
  have a := h.above
  have := run.fsBase.isLt
  refine ⟨by rw [BitVec.toNat_ofNat]; omega, ?_⟩
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **PREMISE on the model's library: its names are at the bound functions**, with the base taken from their addresses. -/
def LibAt [Host] (run : EntryRun) : Prop :=
  ∀ l ∈ loaderNames, (run.bound l).getD 0 ≠ 0 → addrOf l = BitVec.ofNat 64 ((run.bound l).getD 0) - BitVec.ofNat 64 run.image.base

/-- A slot in the model: it holds the function, or `0` for a weak name. -/
theorem slot_model {Lb Rf t0} (h : P03C e f fs ts X lib hX run site k size top) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf t0
    LibAt run → ModelOf f S T (loaderNames.map gotAddr) (BitVec.ofNat 64 run.image.base) blk tp run.initial.state.data.dmem m.dmem →
      ∀ l ∈ loaderNames, (l ∈ proveImageAll.weak ∧ SlotMissing m l) ∨ (SlotBound m l ∧ addrOf l ≠ 0) := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf t0
  intro N M l hl
  obtain ⟨hv, hw⟩ := slot_of_at M (List.mem_map.mpr ⟨l, hl, rfl⟩) ((h.slots Lb Rf t0).1 l (List.mem_append_left _ hl)).2.1
  obtain ⟨c1, c2⟩ := (h.slots Lb Rf t0).2 l hl
  by_cases h0 : (run.bound l).getD 0 = 0
  · rw [ite_eq_left h0] at hw
    exact .inl ⟨c2 h0, hw⟩
  · rw [ite_eq_right h0, ← N l hl h0] at hw
    refine .inr ⟨hw, fun e0 ↦ c1 ?_⟩
    have := N l hl h0
    rw [e0] at this
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_sub, (block_ge h).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
    have hb := h.base.2.1
    change 0 = _ at this
    omega

private theorem got_loader : ∀ l ∈ proveImageAll.got, l ∈ loaderNames := by decide +kernel
private theorem weak_loader : ∀ l ∈ proveImageAll.weak, l ∈ loaderNames := by decide +kernel
private theorem got_not_weak : ∀ l ∈ proveImageAll.got, l ∉ proveImageAll.weak := by decide +kernel
private theorem runtime_loader : ∀ l ∈ runtimeSyms, l ∈ loaderNames ∧ l ∉ proveImageAll.weak := by decide +kernel
private theorem errno_loader : "__errno_location" ∈ loaderNames := by decide +kernel

/-- **The premises of a first call on the image**, from the text of P.03 and the two premises on the model. `tb` is the thread pointer in the model, `blk`
the start of the thread's block. `off`, that no object is the runtime's, in a live block or the call's, is a fact of the model's state alone. -/
theorem loaded_model {bs : ByteArray} {Lb Rf t0} (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) (h : P03C e f fs ts X lib hX run site k size top) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf t0
    let tb := run.fsBase - BitVec.ofNat 64 run.image.base
    let blk := run.fsBase - BitVec.ofNat 64 k - BitVec.ofNat 64 run.image.base
    LibAt run → ModelOf f (staticsAt (layoutAddr (specOf fs ts) (layOf fs ts) X) proveImageAll)
        (cellsIn (layoutAddr (specOf fs ts) (layOf fs ts) X) k proveImageAll) (loaderNames.map gotAddr) (BitVec.ofNat 64 run.image.base)
        (run.fsBase - BitVec.ofNat 64 k) run.fsBase run.initial.state.data.dmem m.dmem →
      BytesLoaded bs m.dmem ∧ BytesFirst (specOf fs ts) (layOf fs ts) X bs k blk m.dmem ∧ BlockAt blk size top ∧ tb = blk + BitVec.ofNat 64 k ∧ tb ≠ 0 ∧
      ProverAsm.Runtime.WordAt m.dmem tb 8 tb.toNat ∧
      ∀ {σ : RtState} {n unit cap : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64},
        (∀ r ∈ proveImageAll.fixed ++ proveImageAll.writable ++ execOnly.readOnly ++ proveImageAll.cells tb, ∀ q, InRange r.1 r.2 q →
          OffRun σ n unit R buf cap m q) → ProcessLeft proveImageAll execOnly σ tb n unit R buf cap m := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf t0
  intro _ _ N M
  obtain ⟨q1, q2⟩ := block_ge h
  obtain ⟨a0, a1, a2⟩ := h.above
  have key := slot_model h N M
  refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_, blockAt_of_at (by rw [q1]; exact a1) a2, ?_, fun e0 ↦ ?_, M.self (h.thread Lb Rf t0).2.1, fun ho ↦ ⟨fun l hl ↦ ?_, fun l hl ↦ ?_, ?_, ho⟩⟩
  · obtain rfl : f = g := Except.ok.inj (hf.symm.trans hg)
    exact fileLoaded_of_at h.loaded M
  · obtain rfl : f = g := Except.ok.inj (hf.symm.trans hg)
    exact firstLoaded_of_at h.first.1 M
  · change run.fsBase - BitVec.ofNat 64 run.image.base =
      run.fsBase - BitVec.ofNat 64 k - BitVec.ofNat 64 run.image.base + BitVec.ofNat 64 k
    rw [BitVec.sub_sub, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.sub_sub, BitVec.sub_add_cancel]
  · have := congrArg BitVec.toNat e0
    change (run.fsBase - BitVec.ofNat 64 run.image.base).toNat = 0 at this
    rw [BitVec.toNat_sub, q1] at this
    have h1 := run.fsBase.isLt
    have hs := ((h.slots Lb Rf t0).1 _ (List.mem_append_left _ errno_loader)).2.2
    omega
  · exact (key l (got_loader l hl)).elim (fun c ↦ absurd c.1 (got_not_weak l hl)) (·.1)
  · exact (key l (weak_loader l hl)).elim (fun c ↦ .inr c.2) fun c ↦ .inl c.1
  · exact (key _ (runtime_loader "__cxa_thread_atexit_impl" (by decide)).1).elim
      (fun c ↦ absurd c.1 (runtime_loader "__cxa_thread_atexit_impl" (by decide)).2) (·.2)

/-! ## What the route through `__tls_get_addr` takes, for the calling thread at the entry -/

/-- **The runtime's slots**, but that the runtime does not own them and that two are apart. -/
theorem gotSlots_of_loaded {Lb Rf t0} (h : P03C e f fs ts X lib hX run site k size top) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf t0
    ∀ {σ : RtState}, LibAt run →
      ModelOf f S T (loaderNames.map gotAddr) (BitVec.ofNat 64 run.image.base) blk tp run.initial.state.data.dmem m.dmem →
      (∀ l ∈ runtimeSyms, ∀ i < 8, ¬ σ.own (gotAddr l + BitVec.ofNat 64 i)) → (∀ b ∈ σ.live, GotApart b.1 b.2) →
      runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) → GotSlots σ m.dmem := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf t0
  intro σ N M ho hl hp
  refine ⟨fun l hl ↦ ⟨?_, ?_, ho l hl⟩, hl, hp⟩
  · exact (slot_model h N M l (runtime_loader l hl).1).elim (fun c ↦ absurd c.1 (runtime_loader l hl).2) (·.1)
  · have := ((h.slots Lb Rf t0).1 l (List.mem_append_left _ (runtime_loader l hl).1)).2.2
    have := h.base.2.1
    unfold NoWrap
    omega

/-- **The slot of `__errno_location`**, at the entry's stack: `S'` bytes of it are above the image. -/
theorem errnoSlot_of_loaded {Lb Rf t0} (h : P03C e f fs ts X lib hX run site k size top) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf t0
    ∀ {S' : Nat}, LibAt run →
      ModelOf f S T (loaderNames.map gotAddr) (BitVec.ofNat 64 run.image.base) blk tp run.initial.state.data.dmem m.dmem →
      top + S' ≤ (rspOf m).toNat → (rspOf m).toNat + 8 ≤ 2 ^ 64 → OnceErrnoSlot S' m := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf t0
  intro S' N M h1 h2
  have ht := ((h.slots Lb Rf t0).1 _ (List.mem_append_left _ errno_loader)).2.2
  have hb := h.base.2.1
  refine ⟨(slot_model h N M _ errno_loader).elim (fun c ↦ c.2.1) fun c ↦ c.1.1, by unfold NoWrap; omega, fun i hi hc ↦ ?_⟩
  have e : (gotAddr "__errno_location" + BitVec.ofNat 64 i).toNat = (gotAddr "__errno_location").toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold scratchRet InRange at hc
  rw [BitVec.toNat_sub, e, BitVec.toNat_sub, BitVec.toNat_ofNat] at hc
  have := (rspOf m).isLt
  omega

/-- **The hole is not mapped**, if the model's memory has only addresses that the process has mapped. -/
theorem hole_of_loaded (h : P03C e f fs ts X lib hX run site k size top)
    (hm : ∀ q, (m.dmem.get? q).isSome → ∃ v ∈ run.initial.maps, v.contains (q + BitVec.ofNat 64 run.image.base).toNat) : HoleUnmapped m.dmem := by
  intro q hq
  cases c : m.dmem.get? q with
  | none => rfl
  | some b =>
    exfalso
    obtain ⟨v, hv, h1, h2⟩ := hm q (by rw [c]; rfl)
    obtain ⟨b1, b2⟩ := h.hole
    have := b2 v hv
    unfold InHole at hq
    rw [BitVec.toNat_add, (block_ge h).1] at h1 h2
    omega

/-- **The calling thread's `SCRATCH` is empty.** `hk`: the file's first values are those that a first call asks. -/
theorem scratch_of_loaded {Lb Rf t0} (h : P03C e f fs ts X lib hX run site k size top)
    (hk : ProverAsm.Runtime.X64.firstOk f (layoutAddr (specOf fs ts) (layOf fs ts) X) k proveImageAll = true) {off : Nat}
    (ho : layoutAddr (specOf fs ts) (layOf fs ts) X scratchDtpoffLabel = some off) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf t0
    ModelOf f (staticsAt (layoutAddr (specOf fs ts) (layOf fs ts) X) proveImageAll)
        (cellsIn (layoutAddr (specOf fs ts) (layOf fs ts) X) k proveImageAll) (loaderNames.map gotAddr) (BitVec.ofNat 64 run.image.base)
        (run.fsBase - BitVec.ofNat 64 k) run.fsBase run.initial.state.data.dmem m.dmem →
      NoWrap (scratchCell (run.fsBase - BitVec.ofNat 64 run.image.base) off) scratchCellBytes →
      ScratchAt m.dmem (scratchCell (run.fsBase - BitVec.ofNat 64 run.image.base) off) scratchEmpty := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf t0
  intro M hw
  have hadr := own_host (Lb := Lb) (Rf := Rf) (tp := t0) hX
  refine scratch_of_file (firstLoaded_of_at h.first.1 M) ?_ hadr hk (addr_ofNat hadr ho).symm hw
  rw [BitVec.sub_sub, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.sub_sub, BitVec.sub_add_cancel]

end

end

#guard_axioms loaded_model
#guard_axioms gotSlots_of_loaded
#guard_axioms errnoSlot_of_loaded
#guard_axioms hole_of_loaded
#guard_axioms scratch_of_loaded

end ProverAsm.P03
