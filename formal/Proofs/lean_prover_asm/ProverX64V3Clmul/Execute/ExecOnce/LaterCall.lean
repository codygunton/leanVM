module

public import ProverX64V3Clmul.Execute.ExecOnce.RetainedObjects
public import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Heavy

/-!
# A later call of `leanvm_prover_prove` is legal (x86-64)

`prove_published` has three premises on the state at Prove's entry: `LegalCall`, `ExecOnlyAt`, and that the memory `M` of an earlier call is off the executor's read-only objects. Here they are
for a call after an earlier one, with nothing asked of the call before but its state:

- `KeptState`: what an earlier call must leave, and the caller must keep, for the memory `M`;
- **`LegalCall.later`**, **`KeptState.execOnlyAt`**, `KeptState.mem_off`: the three premises, from `KeptState`, the earlier call's own premises (for the linked file's facts only), and the
  caller's part of the new call;
- `RetainedAt.keys_off`: the clause `keys` at the build's end and after the trace's drop.

**Open**: `KeptState` at Prove's return, from 2658 on; and `EntryHyp` of a later call from the caller's part alone, which `entryHyp_first` gives for a first call only.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)
open ProverX64V3Clmul.Shim.StartK (keysCell)

@[expose] public section

/-- **The state that a later call finds**, with the runtime at `σ`, the kept memory `M` and `TABLE`'s blocks `t`:

- `ready`, `safe`, `map`: the ready state with `M`, which is the program's own data memory. The pool is set up or not;
- `image`, `hole`: the image and the dispatcher's thread-locals are mapped and off the runtime and the heap; the hole is unmapped. `ReadyAt` gives these five;
- `file`, `loader`, `execFile`: the image's bytes and the executor's, as the loader left them;
- `table`, `tableApart`: `bounded_dlog`'s `TABLE`, built or not, and none of its bytes is in `M`;
- `keys`: no byte of `KEYS` is in `M`;
- `objects`: the executor's read-only objects are in neither `M` nor the heap, and the heap cannot get them. -/
structure KeptState [Host] (σ : RtState) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (m : MachineData) : Prop where
  ready : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) off M m.dmem
  safe : MemSafe proveImageAll σ M
  map : ∀ p, M p → (m.dmem.get? p).isSome
  image : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb, Mapped m.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped m.dmem
  file : FileAt proveImageAll m.dmem
  loader : LoaderAt proveImageAll off m
  execFile : FileAt execOnly m.dmem
  table : DlogTableAt σ m.dmem t
  tableApart : ∀ p, M p → ¬ TableMem t p
  keys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p
  objects : (∀ q, M q → ¬ InRegions execOnly.readOnly q) ∧ ∀ q, SrcByte σ m q → ¬ InRegions execOnly.readOnly q

/-- **The bytes that the objects of a call must be off**: the kept memory, the image with the dispatcher's thread-locals, and the live heap blocks. -/
def KeptByte [Host] (σ : RtState) (tb : BitVec 64) (M : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  M q ∨ InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q ∨ ∃ b ∈ σ.live, InRange b.1 b.2 q

end

public section

section
variable [Host] {b b' : ProverX64V3Clmul.Shim.Ctx} {x x' : ProverAsm.Statement.Input} {R R' M M' : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {t t' : Option GPowHdr}

/-- **A later call is legal.** `I`: the earlier call, for the facts of the linked file. `h`: the state at the new entry `b'`. `hyp`, `hobj`, `hin`, `hlive`: the new call's own part, its
objects off the kept bytes, its input data memory, and its stack off the heap. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.LegalCall.later (I : LegalCall b x R tb cell off M t) (h : KeptState b'.σ₀ tb off M' t' b'.m0)
    (hyp : ProverX64V3Clmul.Shim.EntryHyp b' x' R') (hobj : ∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q → ¬ KeptByte b'.σ₀ tb M' q)
    (hin : ∀ p, R' p → (b'.m0.dmem.get? p).isSome) (hlive : StackOffLive b'.σ₀ (b'.base - BitVec.ofNat 64 b'.S) (b'.S + ProverX64V3Clmul.Shim.frameSize + 8)) :
    LegalCall b' x' R' tb cell off M' t' := by
  obtain rfl := I.cellEq
  have off_ : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb, Mapped b'.m0.dmem r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → OffRun b'.σ₀ (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q := fun r hm ↦
    ⟨(h.image r hm).1, fun q hq ↦ ⟨((h.image r hm).2 q hq).1, ((h.image r hm).2 q hq).2, fun hc ↦ hobj q hc (.inr (.inl ⟨r, hm, hq⟩))⟩⟩
  have stat : ∀ q, InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q → KeptByte b'.σ₀ tb M' q := fun q ⟨r, hm, hq⟩ ↦
    .inr (.inl ⟨r, by simp only [List.mem_append] at hm ⊢; tauto, hq⟩)
  exact {
    hyp := hyp
    image := ⟨I.image.link, h.file, h.loader, {
      held := fun r hm ↦ off_ r (List.mem_append_left _ hm)
      cells := fun r hm ↦ off_ r (List.mem_append_right _ hm)
      cellsNoWrap := I.image.held.cellsNoWrap
      cellsGot := I.image.held.cellsGot
      cellsOff := I.image.held.cellsOff
      cellsApart := I.image.held.cellsApart }⟩
    hole := h.hole
    ready := { h.ready with table := h.table, tableApart := h.tableApart }
    safe := h.safe
    mapped := h.map
    cellEq := rfl
    inputHole := fun p hp ↦ hole_isSome h.hole (hin p hp)
    apart := fun q hq hc ↦ hobj q hc (by
      rcases hq with ((hq | hq) | hq) | ⟨c, hc, -, hq⟩
      · exact .inl hq
      · exact stat q (stat_image hq)
      · exact (table_facts (tb := tb) h.table hq).elim (stat q) fun hq ↦ .inr (.inr hq)
      · exact .inr (.inr ⟨c, hc, hq⟩))
    keys := h.keys
    inputMapped := hin
    live := hlive }

/-- **The executor's read-only objects at the later entry.** `hx`: they were there at the earlier one. `hobj`: the new call's objects are off them. -/
theorem KeptState.execOnlyAt {n unit n' unit' cap cap' : Nat} {σ σ' : RtState} {buf buf' : BitVec 64} {m m' : MachineData} (h : KeptState σ' tb off M' t' m')
    (hx : ExecOnlyAt σ tb n unit R buf cap m) (hobj : ∀ q, CallByte n' unit' R' buf' cap' m' q → ¬ InRegions execOnly.readOnly q) : ExecOnlyAt σ' tb n' unit' R' buf' cap' m' where
  file := h.execFile
  align := hx.align
  noWrap := hx.noWrap
  got := hx.got
  held r hr := by
    have hs : ∀ q, InRange r.1 r.2 q → ¬ SrcByte σ' m' q := fun q hq hs ↦ h.objects.2 q hs ⟨r, hr, hq⟩
    refine ⟨fun i hi ↦ ?_, fun q hq ↦ ⟨fun ho ↦ hs q hq (.inl ho), fun c hc hin ↦ hs q hq (.inr (.inr ⟨c, hc, hin⟩)), fun hc ↦ hobj q hc ⟨r, hr, hq⟩⟩⟩
    by_contra hn
    exact hs _ (inRange_offset hi) (.inr (.inl (by simpa using hn)))
  off := hx.off
  gotOff := hx.gotOff
  tlsOff := hx.tlsOff

/-- **The premise `hMx` of `prove_published`** at the later call. -/
theorem KeptState.mem_off {σ : RtState} {m : MachineData} (h : KeptState σ tb off M t m) : ∀ q, M q → ¬ InRegions execOnly.readOnly q := h.objects.1

end

/-- **No byte of `KEYS` is in the memory that is kept** at the build's end and after the drop. `hpl`: the pool's places there, as
`PacketAt` has them. `hI`: the image at some earlier state, for the places of the dispatcher's thread-locals. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.RetainedAt.keys_off [Kraken.Labels] {M R : BitVec 64 → Prop} {σ σ1 σ' : RtState} {m m1 m' : MachineData} {tb pool wp buf : BitVec 64}
    {off n unit cap T : Nat} {sc : Scratches} (h : RetainedAt σ1 M m1 σ' tb off T pool wp sc m') (hI : CallImage proveImageAll σ tb off n unit R buf cap m) (htb : sc.tbs 0 = tb)
    (hoff : sc.off = off) (hP : PoolReady σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc m'.dmem)
    (hpl : 2 ≤ T → PoolPlaces σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc m'.dmem) :
    ∀ q, WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem q → ¬ InRange (keysCell tb) 24 q := by
  have live : ∀ {q}, (∃ b ∈ σ'.live, InRange b.1 b.2 q) → ¬ InRange (keysCell tb) 24 q := fun ⟨b, hb, hq⟩ hk ↦
    ((h.ready.image (keysCell tb, 24) (List.mem_append_right _ (List.mem_map.2 ⟨_, ready_listed.2.2.2.2.2.1, rfl⟩))).2 _ hk).2 b hb hq
  have own : ∀ {q}, OwnThread tb (tb + addrOf workerIdDtpoffLabel) off q → ¬ InRange (keysCell tb) 24 q := fun hq hk ↦
    own_off_written hI hI.loader.scratch hq ⟨(keysCell tb, 24), by simp [ProverX64V3Clmul.Shim.StartK.startWrites, ProverX64V3Clmul.Shim.StartK.keysRegions], hk⟩
  have tls : ∀ {i q}, i < T → TlsByte sc i q → ¬ InRange (keysCell tb) 24 q := fun {i q} hi hq ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · unfold TlsByte ThreadWord at hq
      rw [htb, hoff] at hq
      exact own (hq.imp_right fun hq ↦ .inl (hq.resolve_right fun h ↦ absurd h.1 (Nat.lt_irrefl 0)))
    · exact fun hk ↦ (hpl (by omega)).words i h0 hi q hq (.inl ⟨(tb + addrOf keysDtpoffLabel, 24), by simp [topoStatics, htb], hk⟩)
  rintro q ((hq | ⟨r, hr, hq⟩ | ⟨i, hi, hq⟩ | ⟨h2, ⟨i, h0, hi, hq | hq⟩ | ⟨i, h0, hi, hq⟩⟩) | hq | ⟨c, hc, hq⟩)
  · exact live (poolMem_live (cold := none) hP hq)
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact tls hi (.inl hq)
    · obtain rfl := List.mem_singleton.mp hr
      exact live ⟨_, line_live (cold := none) hP hi hq, hq⟩
  · exact tls hi (.inr hq)
  · exact live ⟨_, ((hP.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1, hq⟩
  · exact tls hi (.inr (.inr ⟨h0, hq⟩))
  · exact tls hi (.inr (.inl hq))
  · rw [htb, hoff] at hq
    exact own hq
  · exact live ⟨c, gPow_live h.ready.ready.tables hc, hq⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverAsm.Contract.Prove.EntryImage.LegalCall.later
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.execOnlyAt
#guard_axioms ProverAsm.Contract.Prove.EntryImage.RetainedAt.keys_off
