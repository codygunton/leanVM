module

public import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
public import ProverAsm.Contract.Whir.PcsOpen
public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Witness.ImageProveFits
import ProverAsm.Runtime.OpenSat
import ProverAsm.Bus.X64.Products.Slots.Words
import ProverAsm.Keccak.X64.HashMany.TlOut
import ProverX64V3Clmul.Whir.FoldLsbFn.Head
import ProverAsm.Heavy

/-!
# A state for WHIR's functions with a pool of two threads (x86-64)

**`at_two`**: on the host of all pinned functions, with a pool of two threads that is set up, each choice of arguments in the free memory from `0x20000000` to `0x28000000` meets what the contracts of
WHIR's functions ask of the runtime, of the pool and of the places (`At`): the function reads and writes the arguments, and reads some objects of the program's image, each from its label.

The memory is the one of `Runtime/Witness/Joint/FillTwo.lean`. The registers are free but RSP. `bytes_exist`: each mapped `24 n` bytes are `n` elements, so an example state may take its elements from
the memory as it is.
-/

namespace ProverX64V3Clmul.Whir.Example

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE own2)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL own_sub)
open ProverAsm.Witness.ColdFill
open ProverAsm.Witness.EntryLoaded (nat_ofNat)

set_option Elab.async false

@[expose] public section

/-- The state: two threads' memory, the registers as chosen but RSP. -/
noncomputable def state [Kraken.Labels] [End] (G C : Label → Nat) (r : Reg64s) : MachineData := { mT G C with regs := { r with rsp := 0x40000008 } }

/-- An object of the program's image, or a part of it from its label on. -/
def Const [Kraken.Labels] (r : BitVec 64 × Nat) : Prop := ∃ l ∈ fixedLabels proveImageAll, r.1 = addrOf l ∧ r.2 ≤ 0x4000

/-- **What the contracts ask of the runtime, the pool and the places**, for a call at `m` that gets `rs` and reads `ro`. -/
structure At [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m : MachineData) (rs ro : List (BitVec 64 × Nat)) : Prop where
  rt : RtPre rt S σ m
  rule : CallRule m
  ready : PoolReady σ T pool wp cell sc m.dmem
  index : ProverAsm.Statement.TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel)
  inTask : WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0
  apart : RegionsRo σ m S rs ro
  scratches : ScratchPre T sc (rs ++ ro)
  panic : PanicFree S (rs ++ ro ++ sc.regions T) m
  rodata : RodataSafe σ pool wp T m.dmem (ro ++ [(TranscriptTier.panicCountAddr, 8)])
  shared : SharedApart σ S pool wp T cell sc (rs ++ ro) m ro
  stack : ∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p

end

public section

/-! ## Elements from bytes -/

/-- Each mapped 24 bytes are an element. -/
theorem elem_exists {d : DataMem} {a : BitVec 64} (h : Mapped d a 24) : ∃ x : E, BytesAt d a x.toBytes := by
  let w : Nat → UInt64 := fun o ↦ UInt64.ofBitVec (BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 (8 * o)) 8))
  have key : ∀ o < 3, BytesAt d (a + BitVec.ofNat 64 (8 * o)) (LeanVM.Protocol.KeccakHash.wordBytes (w o)) := fun o ho t ht ↦ by
    have ht : t < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using ht
    have := NativeRustcX64.Sym.get?_of_word (a := a + BitVec.ofNat 64 (8 * o)) (fun j hj ↦ by rw [ProverAsm.Runtime.add_ofNat_add]; exact h _ (by omega)) ht
    rw [this, ← List.getElem?_eq_getElem ht, ProverAsm.Bus.X64.Products.wordBytes_getElem? _ ht, LibcWitness.byteOf_eq]
    rfl
  refine ⟨E.ofLimbs (K.ofLane (w 0)) (K.ofLane (w 1)) (K.ofLane (w 2)), ?_⟩
  have h0 := key 0 (by decide)
  rw [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero a] at h0
  have e : ∀ x y z : UInt64, (E.ofLimbs (K.ofLane x) (K.ofLane y) (K.ofLane z)).toBytes =
      LeanVM.Protocol.KeccakHash.wordBytes x ++ LeanVM.Protocol.KeccakHash.wordBytes y ++ LeanVM.Protocol.KeccakHash.wordBytes z := fun _ _ _ ↦ rfl
  rw [e]
  exact NativeRustcX64.TreeFold.bytesAt_append (NativeRustcX64.TreeFold.bytesAt_append h0 (key 1 (by decide))) (key 2 (by decide))

/-- **Each mapped `24 n` bytes are `n` elements.** -/
theorem bytes_exist {d : DataMem} : ∀ (n : Nat) {a : BitVec 64}, Mapped d a (24 * n) → ∃ xs : List E, xs.length = n ∧ BytesAt d a (xs.flatMap E.toBytes)
  | 0, _, _ => ⟨[], rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, a, h => by
    obtain ⟨x, hx⟩ := elem_exists (a := a) fun i hi ↦ h i (by omega)
    obtain ⟨xs, hl, hs⟩ := bytes_exist n (a := a + BitVec.ofNat 64 24) fun i hi ↦ by rw [ProverAsm.Runtime.add_ofNat_add]; exact h _ (by omega)
    refine ⟨x :: xs, by rw [List.length_cons, hl], ?_⟩
    rw [List.flatMap_cons]
    exact NativeRustcX64.TreeFold.bytesAt_append hx hs

/-! ## The places -/

section
variable [Host] [End] {G C : Label → Nat} {B S : Nat} {q : BitVec 64} {r : Reg64s}

/-- A constant is in the image's windows, off the statics. -/
theorem const_at (hF : HostFacts G C) {c : BitVec 64 × Nat} (hc : Const c) : (0x1000000 ≤ c.1.toNat ∧ c.1.toNat + c.2 ≤ 0x5000000) ∧ ∀ s ∈ proveImageAll.statics, ∀ q, InRange c.1 c.2 q → ¬ InRange (addrOf s.1) s.2 q := by
  obtain ⟨l, hl, e, hn⟩ := hc
  have hw := windows hF
  have hl' := fixed_labels hl
  have hx : proveLabels.idxOf l < proveLabels.length := List.idxOf_lt_length_of_mem hl'
  have hf := hF.few
  have ea := hw.addr l hl'
  have ha : idxAddr proveLabels l = 0x1000000 + 0x4000 * proveLabels.idxOf l := rfl
  have et : c.1.toNat = idxAddr proveLabels l := by rw [e, ea, BitVec.toNat_ofNat]; omega
  refine ⟨⟨by omega, by omega⟩, fun s hs q hq hq' ↦ ?_⟩
  have hs' := static_labels hs
  have hy : proveLabels.idxOf s.1 < proveLabels.length := List.idxOf_lt_length_of_mem hs'
  have hne : l ≠ s.1 := fun h ↦ prove_fits.off s hs (h ▸ hl)
  have hA := hw.apart l hl' s.1 hs' hne
  have hz := prove_fits.statics s hs
  have eb := hw.addr s.1 hs'
  have hb : idxAddr proveLabels s.1 = 0x1000000 + 0x4000 * proveLabels.idxOf s.1 := rfl
  have et' : (addrOf s.1).toNat = idxAddr proveLabels s.1 := by rw [eb, BitVec.toNat_ofNat]; omega
  have h1 := (NativeRustcX64.Sym.inRange_iff (a := c.1) (n := c.2) (by omega)).1 hq
  have h2 := (NativeRustcX64.Sym.inRange_iff (a := addrOf s.1) (n := s.2) (by omega)).1 hq'
  simp only at hA hz
  omega

/-- A byte of the arguments, by address. -/
private theorem arg_low {a : BitVec 64 × Nat} (ha : 0x20000000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x28000000) (h : InRange a.1 a.2 q) : 0x20000000 ≤ q.toNat ∧ q.toNat < 0x28000000 := by
  have := (NativeRustcX64.Sym.inRange_iff (a := a.1) (n := a.2) (by omega)).1 h
  omega

/-- **The places hold together.** `IN_TASK` of the dispatcher is the last of the regions that the call gets. -/
theorem at_of (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x1000000) {rs ro : List (BitVec 64 × Nat)}
    (hrs : ∀ a ∈ rs, 0x20000000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x28000000) (hpw : rs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (hro : ∀ c ∈ ro, Const c) :
    At (wrt B) S σL 2 pE wE cellW (scW C) (state G C r) (rs ++ [(tbE 0 + addrOf inTaskDtpoffLabel, 1)]) ro := by
  have etb : tbE 0 = tbP := ProverAsm.Witness.WarmProve.tb_eq.symm
  rw [etb]
  obtain ⟨t1, t2, t3⟩ := taskC (G := G) (C := C) hF
  have tn : (tbP + addrOf inTaskDtpoffLabel).toNat = 0x30000000 + C inTaskDtpoffLabel := by rw [t1, nat_ofNat (by omega)]
  have own : ∀ {q}, σL.own q → 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := fun h ↦ (own2 (own_sub h)).1
  have stk : ∀ {q}, scratchRet (state G C r) S q → 0x3F000008 ≤ q.toNat ∧ q.toNat < 0x40000010 := fun h ↦ stackT (G := G) (C := C) hS h
  have hsp : rspOf (state G C r) = 0x40000008#64 := rfl
  have rts := rtPreT (B := B) (S := S) hF hS
  -- a region of the arguments, `IN_TASK` and a constant
  have place : ∀ c ∈ (rs ++ [(tbP + addrOf inTaskDtpoffLabel, 1)]) ++ ro, (c ∈ rs ∧ 0x20000000 ≤ c.1.toNat ∧ c.1.toNat + c.2 ≤ 0x28000000) ∨ c = (tbP + addrOf inTaskDtpoffLabel, 1) ∨
      (c ∈ ro ∧ 0x1000000 ≤ c.1.toNat ∧ c.1.toNat + c.2 ≤ 0x5000000) := fun c hc ↦ by
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact .inl ⟨hc, hrs c hc⟩
      · exact .inr (.inl (List.mem_singleton.1 hc))
    · exact .inr (.inr ⟨hc, (const_at hF (hro c hc)).1⟩)
  have low : ∀ c ∈ (rs ++ [(tbP + addrOf inTaskDtpoffLabel, 1)]) ++ ro, 0x1000000 ≤ c.1.toNat ∧ c.1.toNat + c.2 ≤ 0x300000A0 ∧ (c.1.toNat + c.2 ≤ 0x5000000 ∨ 0x20000000 ≤ c.1.toNat) := fun c hc ↦ by
    rcases place c hc with h | rfl | h
    · omega
    · simp only; omega
    · omega
  have rng : ∀ {c : BitVec 64 × Nat} {q}, c ∈ (rs ++ [(tbP + addrOf inTaskDtpoffLabel, 1)]) ++ ro → InRange c.1 c.2 q → c.1.toNat ≤ q.toNat ∧ q.toNat < c.1.toNat + c.2 := fun hc hq ↦ by
    have := low _ hc
    exact (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
  have one : ∀ c ∈ (rs ++ [(tbP + addrOf inTaskDtpoffLabel, 1)]) ++ ro, OffStack (state G C r) S c.1 c.2 ∧ (∀ i < c.2, ¬ σL.own (off c.1 i)) ∧ GotApart c.1 c.2 := fun c hc ↦ by
    have hl := low c hc
    refine ⟨⟨by unfold NoWrap; omega, ?_⟩, fun i hi ho ↦ ?_, ProverAsm.Witness.WarmProve.got_off hF fun q hq ↦ by have := rng hc hq; omega⟩
    · unfold Apart
      have e : (rspOf (state G C r) - BitVec.ofNat 64 S).toNat = 0x40000008 - S := by rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; show (2 ^ 64 - S % 2 ^ 64 + 0x40000008) % 2 ^ 64 = _; omega
      rw [e]; omega
    · have := rng hc (ProverAsm.Runtime.inRange_add hi)
      have := own ho
      omega
  -- where the pool, its threads and the scratches are
  have work : ∀ {q}, (DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q) ∨ InRegions ((scW C).regions 2) q → ∀ c ∈ (rs ++ [(tbP + addrOf inTaskDtpoffLabel, 1)]) ++ ro, ¬ InRange c.1 c.2 q := fun hw c hc hq ↦ by
    have hb := rng hc hq
    rcases place c hc with h | rfl | h
    · rcases hw with hw | hw
      · have := work_low hF hT hw; omega
      · have := regs_low hT hw; omega
    · obtain ⟨h1, h2⟩ := task_off hF hT hq
      exact hw.elim h1 h2
    · rcases hw with hw | hw
      · rcases work_at hF hw with h' | ⟨i, hi, h'⟩ | ⟨s, hs, -, h'⟩
        · omega
        · have := word_at hT hi h'; omega
        · exact (const_at hF (hro c h.1)).2 s hs _ hq h'
      · have := regs_low hT hw; omega
  have pst : ∀ {q}, InRange (addrOf globalPanicCountLabel) 8 q → DispatchReads pE wE 2 cellW (dT G C) q := fun h ↦ .inr (.inr (.inr (.inr h)))
  have psl : ((globalPanicCountLabel, 8) : Label × Nat) ∈ proveImageAll.statics := ProverAsm.Witness.WarmProve.dispatch_statics _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have pal : ∀ {q}, InRange (addrOf globalPanicCountLabel) 8 q → 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := fun h ↦ static_low hF psl h
  have pmem : ∀ {q}, PoolMem pE wE 2 (dT G C) q → DispatchReads pE wE 2 cellW (dT G C) q := fun h ↦ .inl h
  have hsh := sharedT (S := S) hF hT hS
  unfold SharedApart at hsh
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsh
  have tls : (addrOf inTaskTlsIndexLabel, 16) ∈ proveImageAll.fixed := tls_fixed inTask_tls
  have tl := (link_ok hF).noWrap _ (List.mem_append_left _ tls)
  exact {
    rt := rts
    rule := ⟨by rw [hsp]; decide, rfl⟩
    ready := poolT hF hT
    index := ⟨fun i hi ↦ dT_some (by
        have := (fixed_off hF tls (ProverAsm.Runtime.inRange_add hi)).1
        omega), tl, (entryT (B := 0) (S := 0) hF hT (by decide)).tlsWord⟩
    inTask := by
      show WordAt (dT G C) (tbE 0 + _) 1 0
      rw [etb]; exact (entryT (B := 0) (S := 0) hF hT (by decide)).inTask
    apart := by
      refine ⟨⟨fun c hc ↦ one c (List.mem_append_left _ hc), List.pairwise_append.2 ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩⟩, fun c hc ↦ one c (List.mem_append_right _ hc), fun c hc a ha ↦ ?_⟩
      · have := hrs a ha
        rw [List.mem_singleton.1 hb]
        unfold Apart; simp only; omega
      · have h1 := (const_at hF (hro c hc)).1
        unfold Apart
        rcases List.mem_append.1 ha with ha | ha
        · have := hrs a ha; omega
        · rw [List.mem_singleton.1 ha]; simp only; omega
    scratches := fun q hq ⟨c, hc, h⟩ ↦ work (.inr hq) c hc h
    panic := by
      have e : TranscriptTier.panicCountAddr = addrOf globalPanicCountLabel := rfl
      obtain ⟨A, ea, h1, h2⟩ : ∃ A, addrOf globalPanicCountLabel = BitVec.ofNat 64 A ∧ 0x1000000 ≤ A ∧ A + 8 ≤ 0x5000000 := by
        obtain ⟨h1, h2, h3, -⟩ := ProverAsm.Witness.WarmProve.static_at hF psl
        exact ⟨_, h1, by omega, by simp only at h3; omega⟩
      have hn : (addrOf globalPanicCountLabel).toNat = A := by rw [ea, nat_ofNat (by omega)]
      refine ⟨⟨by unfold NoWrap; rw [e, hn]; omega, ?_⟩, fun q ⟨x, hx, hq⟩ ⟨c, hc, h⟩ ↦ ?_⟩
      · unfold Apart
        have e' : (rspOf (state G C r) - BitVec.ofNat 64 S).toNat = 0x40000008 - S := by rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; show (2 ^ 64 - S % 2 ^ 64 + 0x40000008) % 2 ^ 64 = _; omega
        rw [e', e, hn]; omega
      · rw [List.mem_singleton.1 hx] at hq
        rcases List.mem_append.1 hc with hc | hc
        · exact work (.inl (.inl (pst hq))) c hc h
        · have := regs_low hT ⟨c, hc, h⟩
          have := pal hq
          omega
    rodata := fun c hc ↦ by
      have hb : ∀ {q}, InRange c.1 c.2 q → 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 ∧ ¬ PoolMem pE wE 2 (dT G C) q := fun hq ↦ by
        rcases List.mem_append.1 hc with hc | hc
        · have hm := List.mem_append_right (rs ++ [(tbP + addrOf inTaskDtpoffLabel, 1)]) hc
          have h1 := (const_at hF (hro c hc)).1
          have h2 := rng hm hq
          exact ⟨by omega, by omega, fun hp ↦ work (.inl (.inl (pmem hp))) c hm hq⟩
        · rw [List.mem_singleton.1 hc] at hq
          have h1 := pal hq
          exact ⟨h1.1, h1.2, fun hp ↦ s1 _ hp (.inr (.inr (.inr hq)))⟩
      refine ⟨fun i hi ↦ dT_some ?_, fun i hi ↦ ⟨fun ho ↦ ?_, (hb (ProverAsm.Runtime.inRange_add hi)).2.2⟩⟩
      · have := hb (ProverAsm.Runtime.inRange_add hi); omega
      · have := hb (ProverAsm.Runtime.inRange_add hi)
        have := own ho
        omega
    shared := by
      refine ⟨s1, s2, s3, fun q hq ↦ ?_, fun h2 q hq ↦ ?_, s6⟩
      · obtain ⟨a1, a2, a3, a4⟩ := s4 q hq
        refine ⟨a1, a2, a3, fun ⟨c, hc, h⟩ ↦ ?_⟩
        rcases List.mem_append.1 hc with hc | hc
        · exact a4 ⟨c, List.mem_append_left _ hc, h⟩
        · exact work (.inl hq) c hc h
      · obtain ⟨a1, a2, a3, a4, -⟩ := s5 h2 q hq
        refine ⟨a1, a2, a3, a4, fun c hc h ↦ ?_⟩
        obtain ⟨x, hx, hx'⟩ := ProverAsm.Witness.WarmProve.ro_fixed hq
        have := (fixed_off hF hx hx').1
        have hb := rng hc h
        rcases place c hc with h | rfl | h
        · omega
        · simp only at hb; omega
        · exact h.1
    stack := fun q hq hs ↦ by
      have := regs_low hT hq
      have := stk hs
      omega }

end

end

end ProverX64V3Clmul.Whir.Example
