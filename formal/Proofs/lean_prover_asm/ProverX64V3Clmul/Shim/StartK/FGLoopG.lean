module

public import ProverX64V3Clmul.Shim.StartK.FGPushD
public import ProverX64V3Clmul.Shim.StartK.FGPushW
public import ProverX64V3Clmul.Shim.StartK.FGLoopF
import ProverAsm.Heavy

/-!
# `start`'s phase G: its loops, and phases F and G's walk

Phase G from `vwOp` to `tail`, `errMap` or `errWit`:
- `entry_loop`: a stream's value counts, `entry5` → `vwE` → `ext` → `pushE` → `entry5`, its measure
  `8 n` less RBP (ghosts `87`, `92`); out at a failure (to `errWit`) or the stream's `push_mut` (at
  `pushW5`), the stream record's pointer (ghost `84`) kept;
- `streams_loop`: the stream records, `streams` → `name5` → `so` → `vwS` → `sVec` → the entries'
  loop → `pushW5` → `streams`, its measure the records left (ghost `84`); out at `tail` or a failure;
- `phaseG`: from `vwOp`;
- `fgWalk`: **phases F and G** (`FGWalk`), from `group`, with their callees' contracts.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim
open ProverAsm.Model.Execute (RHint Op)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

section
variable [Host] {c : SC}

/-! ## A stream's value counts -/

/-- **A stream's value counts**, from `entry5` with the record's pointer (ghost `84`) `y`: to
`errWit` on a failure, or `pushW5` with ghost `84` still `y`. -/
theorem entry_loop (h : SHyp c) (hp : Placed code c.k)
    (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.f192VecSym 8 24 c.rt c.S)
    (hext : ExtendLimbsSpec c.rt c.S)
    (hpushC : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel 24 c.rt c.S)
    (hpushE : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel 48 c.rt c.S)
    (hdrop : F192VecVecDropSpecH c.rt c.S) (hfree : FreeSpec c.rt c.S)
    {Q : MachineState → Prop} {y : BitVec 64}
    (kWit : ∀ g s, AtS c errWit (PErrWit c) g s → Eventually (step1 Host.exe) Q s)
    (kPush : ∀ g s, AtS c pushW5 (PPushW5 c) g s → g 84 = y → Eventually (step1 Host.exe) Q s)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c entry5 (PEntry5 c) g s) (hy : g 84 = y) :
    Eventually (step1 Host.exe) Q s := by
  refine NativeRustcX64.Sym.loop
    (fun n s ↦ ∃ g, AtS c entry5 (PEntry5 c) g s ∧ g 84 = y ∧ 8 * (g 87).toNat - (g 92).toNat = n)
    (fun n s hI ↦ ?_) ⟨g, hA, hy, rfl⟩
  obtain ⟨g, hA, hy, rfl⟩ := hI
  obtain ⟨_o, _n, _p, _b, _w, _k, _ke, _kv, _j, _es, _hk, _hidx, _hle, hj, _hes, _hl, _hwk, h87,
    h92, -, -, -, -, -, -, -, -, -, -, -, -, hcap, -, -⟩ := hA.p
  have kWit' : ∀ g' s', AtS c errWit (PErrWit c) g' s' → Eventually (step1 Host.exe)
      (fun s'' ↦ Q s'' ∨ ∃ n' < 8 * (g 87).toNat - (g 92).toNat, ∃ g, AtS c entry5 (PEntry5 c) g s'' ∧
        g 84 = y ∧ 8 * (g 87).toNat - (g 92).toNat = n') s' :=
    fun g' s' h' ↦ (kWit g' s' h').mono fun _ hq ↦ .inl hq
  have kDrop := dropS_step h hp hdrop hfree kWit'
  refine At2.walk hp hA wEntry5 ⟨trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ kDrop _ s1 (entry5_dropS h hA hm hc.1 hpc),
      fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine (entry5_vwE h hvw hA hm hc.1 hpc).bind fun s2 h2 ↦ ?_
  have k1 : ∀ j, j = 84 ∨ j = 87 ∨ j = 92 →
      gC σEntry51_vwE [] vwM (entry5.envAt c.k g s.data) s2.data j = g j := by
    rintro j (rfl | rfl | rfl) <;> exact gC_keep rfl rfl rfl
  refine At2.walk hp h2 wVwE ⟨trivial, rfl, trivial⟩
    ⟨fun s3 ⟨hm, hc, hpc⟩ ↦ kDrop _ s3 (vwE_dropS h h2 hm hc.1 hpc),
      fun s3 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine (vwE_ext h hext h2 hm hc.1 hpc).bind fun s4 h4 ↦ ?_
  have k2 : ∀ j, j = 84 ∨ j = 87 ∨ j = 92 → gC σVwE1_ext [] extM
      (vwE.envAt c.k (gC σEntry51_vwE [] vwM (entry5.envAt c.k g s.data) s2.data) s2.data)
      s4.data j = g j := by
    intro j hj
    rw [gC_keep rfl (by rcases hj with rfl | rfl | rfl <;> rfl)
      (by rcases hj with rfl | rfl | rfl <;> rfl)]
    exact k1 j hj
  refine At2.walk hp h4 wExt ⟨rfl, trivial⟩ ⟨fun s5 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (ext_pushE h hpushC h4 hm hpc).bind fun s6 h6 ↦ ?_
  set g3 := gC σExt0_pushE [] pushEM (ext.envAt c.k (gC σVwE1_ext [] extM
      (vwE.envAt c.k (gC σEntry51_vwE [] vwM (entry5.envAt c.k g s.data) s2.data) s2.data)
      s4.data) s4.data) s6.data with hg3
  have k3 : ∀ j, j = 84 ∨ j = 87 ∨ j = 92 → g3 j = g j := by
    intro j hj
    rw [hg3, gC_keep rfl (by rcases hj with rfl | rfl | rfl <;> rfl)
      (by rcases hj with rfl | rfl | rfl <;> rfl)]
    exact k2 j hj
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0, hrsi0⟩ := ckPushE1_pushW5
  refine At2.walk hp h6 wPushE ⟨trivial, rfl, trivial⟩
    ⟨fun s7 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨_, ?_, _, pushE_entry5 h h6 hm hc.1 hpc, ?_, rfl⟩),
      fun s7 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- RBP past the entry.
    rw [gOf_keep (j := 87) rfl, gOf_some rfl]
    show 8 * (g3 87).toNat - (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g3 92)).toNat < _
    rw [k3 87 (by decide), k3 92 (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h92, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [gOf_keep rfl]; exact (k3 84 (by decide)).trans hy
  · refine (done_pushW5 h hpushE rfl rfl (by decide) (by decide) (by decide) h6
      (fun r _ _ h6' hr ↦ absurd (regions_lt hr) (by show ¬ r < 6; omega))
      (pushE_done h6 hc.1) hm hpc rfl hok hlim (by decide +kernel) hcv hrsp0 hrdi0 hrsi0
      cpPushE1).bind fun s8 h8 ↦ (kPush _ s8 h8 ?_).mono fun _ hq ↦ .inl hq
    rw [gC_keep rfl rfl rfl]
    exact (k3 84 (by decide)).trans hy

/-! ## The stream records -/

/-- **The stream records**: from `streams`, to `tail` or `errWit`. -/
theorem streams_loop (h : SHyp c) (hp : Placed code c.k) (hso : StringOfSpec c.rt c.S)
    (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.f192VecSym 8 24 c.rt c.S)
    (hext : ExtendLimbsSpec c.rt c.S)
    (hpushC : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel 24 c.rt c.S)
    (hpushE : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel 48 c.rt c.S)
    (hdrop : F192VecVecDropSpecH c.rt c.S) (hfree : FreeSpec c.rt c.S) {Q : MachineState → Prop}
    (kWit : ∀ g s, AtS c errWit (PErrWit c) g s → Eventually (step1 Host.exe) Q s)
    (kTail : ∀ g s, AtS c tail (PTail c) g s → Eventually (step1 Host.exe) Q s)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c streams (PStreams c) g s) :
    Eventually (step1 Host.exe) Q s := by
  obtain ⟨_o, _n, _p, _b, _w, k0, _ke, _kv, _hl, _hwk, hk0, h840, -, -, -⟩ := hA.p
  refine NativeRustcX64.Sym.loop
    (fun n s ↦ ∃ g k, AtS c streams (PStreams c) g s ∧ g 84 = BitVec.ofNat 64 (c.pS + 16 * k) ∧
      k < c.A.streams.length ∧ c.A.streams.length - k = n)
    (fun n s hI ↦ ?_) ⟨g, k0, hA, h840, hk0, rfl⟩
  obtain ⟨g, k, hA, h84, hk, rfl⟩ := hI
  have hend := (srec_word h hk (t := 0) (by decide)).2.2
  have hpS := pS_pos h (by omega)
  have kWit' : ∀ g' s', AtS c errWit (PErrWit c) g' s' → Eventually (step1 Host.exe)
      (fun s'' ↦ Q s'' ∨ ∃ n' < c.A.streams.length - k, ∃ g k, AtS c streams (PStreams c) g s'' ∧
        g 84 = BitVec.ofNat 64 (c.pS + 16 * k) ∧ k < c.A.streams.length ∧
        c.A.streams.length - k = n') s' :=
    fun g' s' h' ↦ (kWit g' s' h').mono fun _ hq ↦ .inl hq
  -- `pushW5`, the record's pointer kept: back at `streams` at the next record, or `tail`.
  have kPush : ∀ g' s', AtS c pushW5 (PPushW5 c) g' s' → g' 84 = g 84 → Eventually (step1 Host.exe)
      (fun s'' ↦ Q s'' ∨ ∃ n' < c.A.streams.length - k, ∃ g k, AtS c streams (PStreams c) g s'' ∧
        g 84 = BitVec.ofNat 64 (c.pS + 16 * k) ∧ k < c.A.streams.length ∧
        c.A.streams.length - k = n') s' := fun g' s' h' e84 ↦ by
    refine At2.walk hp h' wPushW5 ⟨trivial, trivial, trivial⟩
      ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_,
        fun s1 ⟨hm, hc, hpc⟩ ↦ (kTail _ s1 (pushW5_tail h h' hm hc.1 hpc)).mono fun _ hq ↦ .inl hq,
        trivial⟩
    have hS := pushW5_streams h h' hm hc.1 hpc
    obtain ⟨_o, _n, _p, _b, _w, k', _ke, _kv, _hl, _hwk, hk', h84', -, -, -⟩ := hS.p
    have e : gOf σPushW50_streams (pushW5.envAt c.k g' s'.data) 84 =
        BitVec.ofNat 64 (c.pS + 16 * (k + 1)) := by
      rw [gOf_some rfl]
      exact pushW5_84 (e84.trans h84)
    rw [e] at h84'
    have hkk : k' = k + 1 := by
      by_cases hle : c.pS + 16 * k' ≤ c.pS + 16 * (k + 1)
      · have := ofNat_inj_le hle (by omega) (by omega) h84'.symm
        omega
      · have := ofNat_inj_le (a := c.pS + 16 * (k + 1)) (b := c.pS + 16 * k') (by omega)
          (by have := (srec_word h hk' (t := 0) (by decide)).2.2; omega) (by omega) h84'
        omega
    exact .done _ (.inr ⟨_, (by omega : c.A.streams.length - k' < c.A.streams.length - k), _, k',
      hS, by rw [e]; rw [hkk], hk', rfl⟩)
  refine At2.walk hp hA wStreams ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ kWit' _ s1 (streams_errWit h hA hm hc.1 hpc),
      fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hN := streams_name5 h hA hm hc.1 hpc
  set g1 := gOf σStreams1_name5 (streams.envAt c.k g s.data) with hg1
  have k1 : g1 84 = g 84 := gOf_keep rfl
  refine At2.walk hp hN wName5 ⟨rfl, trivial⟩ ⟨fun s2 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (name5_so h hso hN hm hpc).bind fun s3 h3 ↦ ?_
  set g2 := gC σName50_so [] soM (name5.envAt c.k g1 s1.data) s3.data with hg2
  have k2 : g2 84 = g 84 := by rw [hg2, gC_keep rfl rfl rfl]; exact k1
  have kFree := freeName_step h hp hfree kWit'
  refine At2.walk hp h3 wSo ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun s4 ⟨hm, hc, hpc⟩ ↦ kWit' _ s4 (so_errWit h h3 hm hc.1 hpc),
      fun s4 ⟨hm, hc, hpc⟩ ↦ kFree _ s4 (so_freeName h h3 hm hc.1 hc.2.1 hc.2.2.1 hpc),
      fun s4 ⟨hm, hc, hpc⟩ ↦ kWit' _ s4 (so_errWit0 h h3 hm hc.1 hc.2.1 hc.2.2.1 hpc),
      fun s4 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine (so_vwS h hvw h3 hm hc.1 hc.2.1 hpc).bind fun s5 h5 ↦ ?_
  set g3 := gC σSo2_vwS [] vwM (so.envAt c.k g2 s3.data) s5.data with hg3
  have k3 : g3 84 = g 84 := by rw [hg3, gC_keep rfl rfl rfl]; exact k2
  refine At2.walk hp h5 wVwS ⟨trivial, trivial, trivial⟩
    ⟨fun s6 ⟨hm, hc, hpc⟩ ↦ err639_step h hp hfree kWit' _ s6 (vwS_err639 h h5 hm hc.1 hpc),
      fun s6 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h6 := vwS_sVec h h5 hm hc.1 hpc
  set g4 := gOf σVwS1_sVec (vwS.envAt c.k g3 s5.data) with hg4
  have k4 : g4 84 = g 84 := by rw [hg4, gOf_keep rfl]; exact k3
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0, hrsi0⟩ := ckSVec0_pushW5
  refine At2.walk hp h6 wSVec ⟨rfl, trivial, trivial⟩
    ⟨fun s7 ⟨hm, hc, hpc⟩ ↦ ?_, fun s7 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · refine (done_pushW5 h hpushE rfl rfl (by decide) (by decide) (by decide) h6
      (fun r _ _ h6' hr ↦ absurd (regions_lt hr) (by show ¬ r < 6; omega))
      (sVec_done h6 hc.1) hm hpc rfl hok hlim (by decide +kernel) hcv hrsp0 hrdi0 hrsi0
      cpSVec0).bind fun s8 h8 ↦ kPush _ s8 h8 ?_
    rw [gC_keep rfl rfl rfl]
    exact k4
  · exact entry_loop h hp hvw hext hpushC hpushE hdrop hfree kWit' (y := g 84) kPush
      (sVec_entry5 h h6 hm hc.1 hpc) (by rw [gOf_keep rfl]; exact k4)

/-! ## Phase G -/

/-- **Phase G**: from `vwOp`, to `tail`, `errMap` or `errWit`. -/
theorem phaseG (h : SHyp c) (hp : Placed code c.k) (hso : StringOfSpec c.rt c.S)
    (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.f192VecSym 8 24 c.rt c.S)
    (hext : ExtendLimbsSpec c.rt c.S)
    (hpushC : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel 24 c.rt c.S)
    (hpushE : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel 48 c.rt c.S)
    (hdrop : F192VecVecDropSpecH c.rt c.S) (hfree : FreeSpec c.rt c.S) {Q : MachineState → Prop}
    (kTail : ∀ g s, AtS c tail (PTail c) g s → Eventually (step1 Host.exe) Q s)
    (kMap : ∀ g s, AtS c errMap (PErrMap c) g s → Eventually (step1 Host.exe) Q s)
    (kWit : ∀ g s, AtS c errWit (PErrWit c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c vwOp (PVwOp c) g s → Eventually (step1 Host.exe) Q s := fun _ _ hA ↦
  At2.walk hp hA wVwOp ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ kMap _ s1 (vwOp_errMap h hA hm hc.1 hpc),
      fun s1 ⟨hm, hc, hpc⟩ ↦ kTail _ s1 (vwOp_tail h hA hm hc.1 hc.2.1 hpc),
      fun _ ⟨hm, hc, hpc⟩ ↦ streams_loop h hp hso hvw hext hpushC hpushE hdrop hfree kWit kTail
        (vwOp_streams h hA hm hc.1 hc.2.1 hpc),
      trivial⟩

/-- **Phases F and G's walk** (`FGWalk`), given their callees' contracts. -/
theorem fgWalk (h : SHyp c) (hp : Placed code c.k) (hdec : DecodeHintSpec c.rt c.S)
    (hpushR : PushMutSpecH ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 40 c.rt c.S)
    (hins : HintsInsertSpec c.H c.rt c.S) (hdropR : RHintVecDropSpec c.rt c.S)
    (hdropO : OptRHintVecDropSpec c.rt c.S)
    (hvwR : Callees.VecWith.VwSpecAl Callees.VecWith.rhintSym 8 40 c.rt c.S)
    (hvwO : Callees.VecWith.VwSpecAl Callees.VecWith.opSym 8 48 c.rt c.S)
    (hso : StringOfSpec c.rt c.S)
    (hvwF : Callees.VecWith.VwSpecAl Callees.VecWith.f192VecSym 8 24 c.rt c.S)
    (hext : ExtendLimbsSpec c.rt c.S)
    (hpushC : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel 24 c.rt c.S)
    (hpushE : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel 48 c.rt c.S)
    (hdropS : F192VecVecDropSpecH c.rt c.S) (hfree : FreeSpec c.rt c.S) : FGWalk c :=
  fun _ kTail kMap kWit ↦ phaseF h hp hdec hpushR hins hdropR hdropO hvwR hvwO kMap
    (phaseG h hp hso hvwF hext hpushC hpushE hdropS hfree kTail kMap kWit)

end

end

#guard_axioms fgWalk

end ProverX64V3Clmul.Shim.StartK
