module

public import ProverX64V3Clmul.Trace.Append.Links
public import ProverX64V3Clmul.Trace.Append.Contract
public import ProverAsm.Runtime.Holed
public import ProverAsm.Heavy

/-!
# `RowSet::append` leaves the hole alone (x86-64)

`appendSpec_of_holed`: `RowSet::append`'s contract with the hole left alone (`RowSetAppendSpec`) from its run
(`RowSetAppendRun`) at every runtime `rt.holed H`, the runtime that also owns the bytes `H` of the hole and keeps them
unmapped (`ProverAsm/Runtime/Holed.lean`). For an entry `m`, `H` is what of the hole is unmapped in `m`: the
precondition at `rt` is one at `rt.holed H` (`AppendPre.holed`), and the postcondition there says that `H` is still
unmapped, and at `rt` all that it said (`RowSetAppendPost.unholed`).
So no part of the run has to speak of the hole; only
the dispatches, whose contract is for `rt` itself, are run at `rt` and lifted, by the pool's own `HoleKept`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Statement.Commit.X64

public section

section
variable [Kraken.Labels] {H : BitVec 64 → Prop} {rt : Runtime} {S T : Nat} {σ : RtState}
  {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {p wp cell vt : BitVec 64}
  {sc : Scratches} {rs : List (BitVec 64 × Nat)}

theorem TlsScratch.holed {d : DataMem} (h : TlsScratch σ T tbs off lines d) (hH : ∀ q, H q → d.get? q = none) :
    TlsScratch (σ.holed H) T tbs off lines d := fun i hi ↦
  have t := h i hi
  ⟨t.1, t.2.1, t.2.2.1, fun q hq ↦
    ⟨RtState.holed_not_own hH (t.2.2.2.1 q hq).1 (BarFix.mapped t.1.2.2.2.2.2.2.2.2.1 hq), (t.2.2.2.1 q hq).2⟩,
    t.2.2.2.2.1, fun q hq ↦
    have w := t.2.2.2.2.2.1 q hq
    ⟨w.1, RtState.holed_not_own hH w.2.1 w.1, w.2.2⟩, t.2.2.2.2.2.2⟩

theorem TlsScratch.unholed {d : DataMem} (h : TlsScratch (σ.holed H) T tbs off lines d) :
    TlsScratch σ T tbs off lines d := fun i hi ↦
  have t := h i hi
  ⟨t.1, t.2.1, t.2.2.1, fun q hq ↦ ⟨fun ho ↦ (t.2.2.2.1 q hq).1 (.inl ho), (t.2.2.2.1 q hq).2⟩, t.2.2.2.2.1,
    fun q hq ↦ have w := t.2.2.2.2.2.1 q hq; ⟨w.1, fun ho ↦ w.2.1 (.inl ho), w.2.2⟩, t.2.2.2.2.2.2⟩

theorem PoolPre.holed {it : BitVec 64} {d : DataMem} (h : PoolPre p wp T it cell σ d)
    (hH : ∀ q, H q → d.get? q = none) : PoolPre p wp T it cell (σ.holed H) d :=
  { h with own := fun q hq ↦ RtState.holed_not_own hH (h.own q hq) (h.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq) }

/-- With two threads, the pool's bytes and its threads' are mapped at the entry of a call that dispatches. -/
theorem EntryOk.mapped {m : MachineData} (h2 : 2 ≤ T) (E : EntryOk rt S σ T p wp cell sc rs vt m) {q : BitVec 64}
    (hq : DispatchReads p wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) : (m.dmem.get? q).isSome := by
  obtain ⟨⟨_, _, ht0, ht8, ht16, -⟩, hpp, hcw, htls, -, -, hlv, hstat, hnp⟩ := E.ready.1
  rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, ⟨-, -, ho, hq⟩ | hq⟩ | ⟨-, hq⟩
  · exact (hpp h2).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq
  · have h : InRange (addrOf topologyLabel) 8 q ∨ InRange (addrOf topologyLabel + 8#64) 8 q ∨
        InRange (addrOf topologyLabel + 16#64) 4 q := by
      unfold InRange topoBytes at *
      bv_omega
    rcases h with h | h | h
    · exact BarFix.mapped ht0.1 h
    · exact BarFix.mapped ht8.1 h
    · exact BarFix.mapped ht16.1 h
  · exact BarFix.mapped hstat hq
  · exact BarFix.mapped hcw.1 hq
  · exact BarFix.mapped hnp.1 hq
  · exact BarFix.mapped (E.rt.2.2.1.2.2 _ ((hlv h2).2.2.1 i hi ho).1).1 hq
  · exact ((htls i hi).2.2.2.2.2.1 q (.inl hq)).1
  · exact (E.shared.2.2.2.2.2 h2).1 q (.inl hq)

theorem EntryOk.holed {m : MachineData} (h2 : 2 ≤ T) (E : EntryOk rt S σ T p wp cell sc rs vt m)
    (hH : ∀ q, H q → m.dmem.get? q = none) : EntryOk (rt.holed H) S (σ.holed H) T p wp cell sc rs vt m := by
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩, r⟩ := E.ready
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := E.shared
  exact
    { rt := E.rt.holed hH
      ready := ⟨⟨r1, fun h ↦ (r2 h).holed hH, r3, r4.holed hH, r5, r6, r7, r8, r9⟩, r⟩
      shared := ⟨s1, s2, s3, fun q hq ↦
        have h := s4 q hq
        ⟨h.1, RtState.holed_not_own hH h.2.1 (E.mapped h2 hq), h.2.2⟩, fun h q hq ↦
        have h' := s5 h q hq
        ⟨h'.1, RtState.holed_not_own hH h'.2.1 ((s6 h).1 q (.inr hq)), h'.2.2⟩, s6⟩
      scr := E.scr
      given := E.given
      ro := E.ro
      vt := fun q hq ↦
        have h := E.vt q hq
        ⟨h.1, RtState.holed_not_own hH h.2.1 h.1, h.2.2⟩ }

end

/-- `__tls_get_addr`'s contract at `rt.holed H`. -/
theorem TlsGetAddrSpec.holed [Host] {rt : Runtime} {H : BitVec 64 → Prop} {S : Nat} {tb : BitVec 64}
    (hI : ∀ q, H q → InHole q) (h : TlsGetAddrSpec rt S tb) : TlsGetAddrSpec (rt.holed H) S tb := by
  rintro σ m ⟨hp, hrest⟩
  obtain ⟨hH, σ0, rfl, hp0⟩ := hp.unholed
  exact (h σ0 m ⟨hp0, hrest⟩).mono fun st ⟨hpc, hsp, ⟨σ', hq, hl, hax, hk⟩, hdf⟩ ↦
    ⟨hpc, hsp, ⟨σ'.holed H, hq.holed hH (hk.unmapped hI hH), hl, hax, hk⟩, hdf⟩

end

end ProverAsm.Runtime

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m m' : MachineData} {H : BitVec 64 → Prop}

/-- The run's ghosts, the runtime's state with `H` among what it owns. -/
abbrev AGhost.holed (A : AGhost) (H : BitVec 64 → Prop) : AGhost := { A with σ0 := A.σ0.holed H }

/-- **The precondition at `rt.holed H`**, `H` unmapped at the entry. -/
theorem AppendPre.holed (hpre : AppendPre rt S Sw Sd A m) (hH : ∀ q, H q → m.dmem.get? q = none) :
    AppendPre (rt.holed H) S Sw Sd (A.holed H) m :=
  { hpre with
    pro := { hpre.pro with
      pre := hpre.pro.pre.holed hH
      keep := fun q hq ↦ ⟨(hpre.pro.keep q hq).1,
        RtState.holed_not_own hH (hpre.pro.keep q hq).2 ((hpre.thyp .xor).keepMapped q hq)⟩ }
    pub := fun tb ↦
      have h := hpre.pub tb
      { h with
        pub := { h.pub with
          itOwn := RtState.holed_not_own hH h.pub.itOwn (by rw [hpre.it0]; rfl) }
        pool := fun h2 ↦
          have ⟨p, wp, hp, hk, hv⟩ := h.pool h2
          ⟨p, wp, hp.holed hH, hk, hv⟩ }
    entry := fun h2 tb ↦ (hpre.entry h2 tb).holed h2 hH }

omit [Kraken.Labels] in
/-- What the runtime may own after `n` tables is the same at `rt.holed H`: `H` was unmapped. -/
theorem AGhost.FreshN.unholed (hH : ∀ q, H q → m.dmem.get? q = none) {n : Nat} {q : BitVec 64}
    (h : (A.holed H).FreshN n m q) : A.FreshN n m q := by
  rcases h with ((h | h) | h | h) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl (by rw [hH q h]; rfl)))
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · exact .inr h

theorem AOff.unholed {σ : RtState} {d : DataMem} (hH : ∀ q, H q → d.get? q = none) {q : BitVec 64}
    (h : AOff S (A.holed H) m (σ.holed H) d q) : AOff S A m σ d q :=
  ⟨fun ho ↦ h.own (.inl ho), h.mapped, h.low, h.it, h.pool, fun h2 l hl ↦ h.lines h2 l (hl.holed hH)⟩

theorem Appended.unholed {σ : RtState} {d : DataMem} {n : Nat} (hH : ∀ q, H q → m.dmem.get? q = none)
    (hH' : ∀ q, H q → d.get? q = none) (h : Appended S n (A.holed H) m (σ.holed H) d) : Appended S n A m σ d := by
  obtain ⟨hc, cp, ht, hap⟩ := h
  refine ⟨hc, cp, fun t hn ↦ ?_, hap⟩
  obtain ⟨hs, hr, hl⟩ := ht t hn
  exact ⟨⟨hs.hdr, hs.live, hs.chunks, hs.sep, hs.hdrN, fun q hq ↦ (hs.src q hq).imp_right (·.unholed hH),
    fun q hq ↦ (hs.off q hq).unholed hH', hs.later⟩, hr, hl⟩

/-- **The postcondition at `rt.holed H`** is one at `rt`, and `H` is still unmapped. -/
theorem RowSetAppendPost.unholed (hH : ∀ q, H q → m.dmem.get? q = none)
    (h : RowSetAppendPost (rt.holed H) S (A.holed H) m m') :
    RowSetAppendPost rt S A m m' ∧ ∀ q, H q → m'.dmem.get? q = none := by
  obtain ⟨hsv, hdf, σ', lines', hrt, hown, hts, hlive, hnew, happ, hpool, hln⟩ := h
  obtain ⟨hH', σ1, rfl, hrt1⟩ := RtPost.unholed hrt hH
  refine ⟨⟨SavedRel.of hrt.regs ((savedRel_kept hsv).mono_rt fun q hq ↦ hq.unholed hH), hdf, σ1, lines', hrt1,
    fun q hq ↦ (hown q (.inl hq)).unholed hH, fun h2 ↦ (hts h2).unholed, hlive,
    fun b hb hn q hq ↦ (hnew b hb hn q hq).unholed hH, happ.unholed hH hH', hpool,
    fun h2 i hi q hq ↦ (hln h2 i hi q hq).unholed hH⟩, hH'⟩

end

/-- **`RowSet::append`'s contract from its runs at `rt.holed H`**, for bytes `H` of the hole. -/
theorem appendSpec_of_holed [Host] {rt : Runtime} {S Sw Sd : Nat} {tbk cell : BitVec 64} {off : Nat}
    (h : ∀ H, (∀ q, H q → InHole q) → RowSetAppendRun (rt.holed H) S Sw Sd tbk cell off) :
    RowSetAppendSpec rt S Sw Sd tbk cell off := by
  intro A ht hc ho m hpre
  let H : BitVec 64 → Prop := fun q ↦ InHole q ∧ m.dmem.get? q = none
  have hH : ∀ q, H q → m.dmem.get? q = none := fun _ hq ↦ hq.2
  refine (h H (fun _ hq ↦ hq.1) (A.holed H) ht hc ho m (hpre.holed hH)).mono fun st hst ↦
    hst.imp_left fun ⟨hpc, hsp, hpost⟩ ↦ ?_
  obtain ⟨hp, hH'⟩ := hpost.unholed hH
  exact ⟨hpc, hsp, hp, fun q hq hn ↦ by rw [hH' q ⟨hq, Option.isNone_iff_eq_none.mp hn⟩]; rfl⟩

end

#guard_axioms appendSpec_of_holed

end ProverX64V3Clmul.Trace.Append
